-- Prove2me | solution 1 for LipStableCA.lemma_2_8_part_1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:57:26.042231+00:00
-- url     : https://prove2.me/submissions/24d17abf-3a97-4333-80f8-2f66f7f6236f

import Definitions.hex_cc.hex_d8.Def_LipStableCA_emd
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace LipStableCA

/-- **Lemma 2.8, part 1.** Afshinmehr, Koutsoupias, *Lipschitz Stable Combinatorial Auctions*, STOC 2027 submission (manuscript sha256 c5e4c53f…), p.8. **Formalization Note.** real mass functions (`IsLaw`): `A` is finite; same objects. -/
theorem _root_.solution {n m : ℕ} (μ ν : Alloc n m → ℝ) (hμ : IsLaw μ) (hν : IsLaw ν) :
    (∀ f : Alloc n m → ℝ, (∀ S T, |f S - f T| ≤ l1Dist S T) →
      |∑ S, μ S * f S - ∑ T, ν T * f T| ≤ emd μ ν) ∧
    ∑ i, ∑ j, |marginal μ i j - marginal ν i j| ≤ emd μ ν  := by
  classical
  -- a coupling exists: the product
  have prodc : LipStableCA.IsCoupling μ ν (fun p => μ p.1 * ν p.2) := by
    refine ⟨fun p => mul_nonneg (hμ.1 _) (hν.1 _), fun S => ?_, fun T => ?_⟩
    · dsimp only; rw [← Finset.mul_sum, hν.2, mul_one]
    · dsimp only; rw [← Finset.sum_mul, hμ.2, one_mul]
  have ne : {c | ∃ γ, LipStableCA.IsCoupling μ ν γ ∧ c = LipStableCA.couplingCost γ}.Nonempty :=
    ⟨_, _, prodc, rfl⟩
  have lip : ∀ f : LipStableCA.Alloc n m → ℝ, (∀ S T, |f S - f T| ≤ LipStableCA.l1Dist S T) →
      |∑ S, μ S * f S - ∑ T, ν T * f T| ≤ LipStableCA.emd μ ν := by
    intro f hf
    refine le_csInf ne ?_
    rintro c ⟨γ, hγ, rfl⟩
    have a : ∑ S, μ S * f S = ∑ p : LipStableCA.Alloc n m × LipStableCA.Alloc n m, γ p * f p.1 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun S _ => by rw [← hγ.2.1 S, Finset.sum_mul])
    have b : ∑ T, ν T * f T = ∑ p : LipStableCA.Alloc n m × LipStableCA.Alloc n m, γ p * f p.2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun T _ => by rw [← hγ.2.2 T, Finset.sum_mul])
    rw [a, b, ← Finset.sum_sub_distrib]
    unfold LipStableCA.couplingCost
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
    rw [← mul_sub, abs_mul, abs_of_nonneg (hγ.1 p)]
    exact mul_le_mul_of_nonneg_left (hf _ _) (hγ.1 p)
  refine ⟨lip, ?_⟩
  -- apply it to the signed incidence functional
  set s : Fin n → Fin m → ℝ := fun i j => if LipStableCA.marginal ν i j ≤ LipStableCA.marginal μ i j then 1 else -1 with hs
  set f : LipStableCA.Alloc n m → ℝ := fun T => ∑ i, ∑ j, s i j * LipStableCA.incidence T i j with hf
  have flip : ∀ S T, |f S - f T| ≤ LipStableCA.l1Dist S T := by
    intro S T
    have e : f S - f T = ∑ i, ∑ j, s i j * (LipStableCA.incidence S i j - LipStableCA.incidence T i j) := by
      simp only [hf, mul_sub, Finset.sum_sub_distrib]
    rw [e]
    unfold LipStableCA.l1Dist
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [abs_mul]
    have : |s i j| = 1 := by
      simp only [hs]; split_ifs <;> simp
    rw [this, one_mul]
  have ev : ∀ P : LipStableCA.Alloc n m → ℝ, ∑ S, P S * f S = ∑ i, ∑ j, s i j * LipStableCA.marginal P i j := by
    intro P
    simp only [hf, LipStableCA.marginal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun S _ => by ring))
  have h := (le_abs_self _).trans (lip f flip)
  rw [ev, ev, ← Finset.sum_sub_distrib] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← mul_sub]
  simp only [hs]
  split_ifs with c
  · rw [one_mul, abs_of_nonneg (sub_nonneg.2 c)]
  · rw [neg_one_mul, abs_of_neg (sub_neg.2 (not_le.1 c))]


end LipStableCA

