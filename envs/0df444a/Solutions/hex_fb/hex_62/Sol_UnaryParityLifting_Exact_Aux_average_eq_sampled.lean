-- Prove2me | solution 1 for UnaryParityLifting.Exact.Aux.average_eq_sampled
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:12:18.961339+00:00
-- url     : https://prove2.me/submissions/fef04fcd-fcae-411f-b301-82c1f45db968

import Mathlib
import Definitions.hex_d0.hex_d2.Def_UnaryParityLifting_Exact_partialAssignments

open UnaryParityLifting.Exact

namespace AVGAux

theorem sum_prod_blocks {m N : ℕ} (f : Fin N → (Fin m → Bool) → ℝ) :
    ∑ X : Fin N × Fin m → Bool, ∏ i, f i (fun j => X (i, j)) = ∏ i, ∑ x, f i x := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin N) (Fin m) Bool) _ _ (fun X => rfl)

theorem indicator_blockFiber {m N : ℕ} (g : (Fin m → Bool) → Bool) (z : Fin N → Bool)
    (X : Fin N × Fin m → Bool) :
    (if X ∈ blockFiber g z then (1:ℝ) else 0) =
      ∏ i, (if g (fun j => X (i, j)) = z i then (1:ℝ) else 0) := by
  simp only [blockFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h i => by rw [← h]; rfl, fun h => funext fun i => h i⟩

theorem card_blockFiber {m N : ℕ} (g : (Fin m → Bool) → Bool) (z : Fin N → Bool) :
    ((blockFiber g z).card : ℝ) = ∏ i, ((gadgetFiber g (z i)).card : ℝ) := by
  have h1 : ((blockFiber g z).card : ℝ) = ∑ X, (if X ∈ blockFiber g z then (1:ℝ) else 0) := by
    rw [Finset.sum_boole]; simp
  rw [h1]
  simp_rw [indicator_blockFiber]
  rw [sum_prod_blocks (fun i x => if g x = z i then (1:ℝ) else 0)]
  congr 1; funext i
  rw [Finset.sum_boole]; simp [gadgetFiber]

theorem gadgetFiber_nonempty {m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Function.Surjective g)
    (b : Bool) : 0 < (gadgetFiber g b).card := by
  obtain ⟨x, hx⟩ := hg b
  exact Finset.card_pos.2 ⟨x, by simp [gadgetFiber, hx]⟩

theorem card_blockFiber_pos {m N : ℕ} (g : (Fin m → Bool) → Bool) (hg : Function.Surjective g)
    (z : Fin N → Bool) : (0:ℝ) < (blockFiber g z).card := by
  rw [card_blockFiber]
  exact Finset.prod_pos fun i _ => by exact_mod_cast gadgetFiber_nonempty g hg (z i)

end AVGAux

theorem solution {m N : ℕ} (g : (Fin m → Bool) → Bool) (hg : Function.Surjective g)
    (μ : PairLaw m) (hμ : ∀ b x, completionLaw μ b x = fiberProbability g b x)
    (f : (Fin N × Fin m → Bool) → ℝ) (z : Fin N → Bool) :
    average g f z = ∑ σ : Fin N → SamplerPair m, (∏ i, (μ.probability (σ i) : ℝ)) *
      ∑ X : Fin N × Fin m → Bool,
        (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) * f X := by
  classical
  have hpos := AVGAux.card_blockFiber_pos g hg z
  -- right-hand side
  have hR : ∑ σ : Fin N → SamplerPair m, (∏ i, (μ.probability (σ i) : ℝ)) *
      ∑ X : Fin N × Fin m → Bool,
        (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) * f X =
      ∑ X : Fin N × Fin m → Bool, f X * ∏ i, fiberProbability g (z i) (fun j => X (i, j)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X _
    simp_rw [← hμ]
    unfold completionLaw
    rw [Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.prod_mul_distrib]
    ring
  rw [hR]
  have hprod : ∀ X : Fin N × Fin m → Bool, ∏ i, fiberProbability g (z i) (fun j => X (i, j)) =
      (if X ∈ blockFiber g z then (1:ℝ) else 0) * ((blockFiber g z).card : ℝ)⁻¹ := by
    intro X
    rw [AVGAux.indicator_blockFiber, AVGAux.card_blockFiber, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold fiberProbability
    split_ifs <;> simp
  simp_rw [hprod]
  unfold average
  rw [div_eq_mul_inv, Finset.sum_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun X => X ∈ blockFiber g z)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun X => X ∉ blockFiber g z))
    (fun X hX => by simp only [Finset.mem_filter] at hX; simp [hX.2]), add_zero]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun X hX => by simp [hX]
