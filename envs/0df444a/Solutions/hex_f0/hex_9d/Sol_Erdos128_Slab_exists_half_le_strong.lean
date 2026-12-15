-- Prove2me | solution 1 for Erdos128.Slab.exists_half_le_strong
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:51:38.058512+00:00
-- url     : https://prove2.me/submissions/81a99ebc-179c-4ded-aa0d-abc2c0d07c5d

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab
import Theorems.hex_44.hex_25.Thm_Erdos128_Slab_exists_half_avg

section
namespace Erdos128.Slab

open Finset

noncomputable section

instance (S : Finset (Fin 5)) : Decidable (Indep S) := by unfold Indep; infer_instance

theorem cyc_count : ∀ k : Fin 5, 2 ≤ (univ.filter fun i : Fin 5 => k = i ∨ k = i + 2).card := by
  decide

theorem ne_add_two : ∀ i : Fin 5, i ≠ i + 2 := by decide

theorem sum_five (f : Fin 5 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := Fin.sum_univ_five f

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable (c : Fin 5 → V)

variable {G c}

omit [Fintype V] [DecidableRel G.Adj] in
theorem not_triangle (hG : G.CliqueFree 3) {a b d : V} (hab : G.Adj a b) (had : G.Adj a d)
    (hbd : G.Adj b d) : False :=
  hG {a, b, d} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, had, hbd⟩)

omit [Fintype V] in
theorem nbrs_indep (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (v : V) : Indep (nbrs G c v) := by
  rintro j ⟨h1, h2⟩
  simp only [nbrs, mem_filter, mem_univ, true_and] at h1 h2
  exact not_triangle hG h1 h2 ((hC.adj j (j + 1)).mpr (Or.inl rfl))

end

end Erdos128.Slab
end

section
namespace Erdos128.Slab

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

/-- Jensen for the concave `(1/2 - P)P`, together with `∑ P ≥ 2 + e`. -/
theorem avg_bound (P : Fin 5 → ℝ) (e : ℝ) (he : 0 ≤ e) (hs : 2 + e ≤ ∑ i, P i) :
    (∑ i, (1 / 2 - P i) * P i) / 10 ≤ 1 / 50 - 3 / 100 * e - e ^ 2 / 50 := by
  rw [sum_five] at hs ⊢
  nlinarith [sq_nonneg (P 0 - P 1), sq_nonneg (P 0 - P 2), sq_nonneg (P 0 - P 3),
    sq_nonneg (P 0 - P 4), sq_nonneg (P 1 - P 2), sq_nonneg (P 1 - P 3), sq_nonneg (P 1 - P 4),
    sq_nonneg (P 2 - P 3), sq_nonneg (P 2 - P 4), sq_nonneg (P 3 - P 4),
    mul_nonneg (sub_nonneg.mpr hs)
      (show (0 : ℝ) ≤ P 0 + P 1 + P 2 + P 3 + P 4 + 2 + e - 5 / 2 by linarith)]

omit [DecidableEq V] in
/-- **Averaging lemma.** For feasible folds with `∑ᵢ P_i ≥ 2 + e`, some half has edge weight at
most `1/50 - 3e/100 - e²/50 + Bbar`. -/
theorem exists_half_avg_le {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (π : Fin 5 → V → Fin 5)
    (hF : Feasible π x) (e : ℝ) (he : 0 ≤ e) (hs : 2 + e ≤ ∑ i, pairW (π i) x i) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ 1 / 50 - 3 / 100 * e - e ^ 2 / 50 + Bbar G π x := by
  obtain ⟨y, hy, hys, hyw⟩ := exists_half_avg (G := G) hx0 π hF
  exact ⟨y, hy, hys, hyw.trans (by linarith [avg_bound (fun i => pairW (π i) x i) e he hs])⟩

theorem pos2_count : ∀ S : Finset (Fin 5), Indep S → ∀ s : Bool,
    (if S.card = 0 then 5 else if S.card = 1 then 3 else 2) ≤
      (univ.filter fun i => pos2 S i s = i ∨ pos2 S i s = i + 2).card := by decide

theorem lfold_count (hG : G.CliqueFree 3) {c : Fin 5 → V} (hC : IsInducedC5 G c) (σ : V → Bool)
    (v : V) :
    ((2 + if v ∈ U G c then (if (nbrs G c v).card = 0 then 3 else 1) else 0 : ℕ) : ℝ) ≤
      ((univ.filter fun i => lfold G c σ i v = i ∨ lfold G c σ i v = i + 2).card : ℝ) := by
  norm_cast
  by_cases hv : v ∈ cyc c
  · obtain ⟨k, -, rfl⟩ := mem_image.mp hv
    have hU : c k ∉ U G c := by simp [U, hv]
    have hl : ∀ i, lfold G c σ i (c k) = k := fun i => by
      simp [lfold, cyc, Function.leftInverse_invFun hC.inj k]
    simp only [hU, if_false, add_zero, hl]
    exact cyc_count k
  · have hl : ∀ i, lfold G c σ i v = pos2 (nbrs G c v) i (σ v) := fun i => by simp [lfold, hv]
    simp only [hl]
    have hU : v ∈ U G c ↔ (nbrs G c v).card ≤ 1 := by simp [U, hv]
    have := pos2_count _ (nbrs_indep hG hC v) (σ v)
    by_cases h0 : (nbrs G c v).card = 0
    · simpa [hU.mpr (by omega), h0] using this
    by_cases h1 : (nbrs G c v).card = 1
    · simpa [hU.mpr (by omega), h1] using this
    · simpa [mt hU.mp (by omega), h0, h1] using this

theorem sum_pairW_ge (hG : G.CliqueFree 3) {c : Fin 5 → V} (hC : IsInducedC5 G c)
    (σ : V → Bool) {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1) :
    2 + epsStar G c x ≤ ∑ i, pairW (lfold G c σ i) x i := by
  have hQ : ∀ i, pairW (lfold G c σ i) x i =
      ∑ v, if lfold G c σ i v = i ∨ lfold G c σ i v = i + 2 then x v else 0 := by
    intro i
    unfold pairW mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : lfold G c σ i v = i
    · rw [if_pos (Or.inl h1), if_pos h1, if_neg (by rw [h1]; exact ne_add_two i), add_zero]
    · by_cases h2 : lfold G c σ i v = i + 2 <;> simp [h1, h2]
  simp only [hQ]
  rw [sum_comm]
  have hpt : ∀ v, x v * ((2 + if v ∈ U G c then (if (nbrs G c v).card = 0 then 3 else 1)
      else 0 : ℕ) : ℝ) ≤
      ∑ i, if lfold G c σ i v = i ∨ lfold G c σ i v = i + 2 then x v else 0 := by
    intro v
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (lfold_count hG hC σ v) (hx0 v)
  refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => hpt v)
  have : ∀ v, x v * ((2 + if v ∈ U G c then (if (nbrs G c v).card = 0 then 3 else 1)
      else 0 : ℕ) : ℝ) =
      2 * x v + (if v ∈ U G c then (if (nbrs G c v).card = 0 then 3 else 1) * x v else 0) := by
    intro v; split_ifs <;> push_cast <;> ring
  simp only [this, sum_add_distrib, ← mul_sum, hx1, epsStar, sum_ite_mem, univ_inter]
  ring

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
theorem solution (hG : G.CliqueFree 3) {c : Fin 5 → V} (hC : IsInducedC5 G c)
    (σ : V → Bool) (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (hF : Feasible (lfold G c σ) x) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ 1 / 50 - 3 / 100 * epsStar G c x - epsStar G c x ^ 2 / 50 +
        Bbar G (lfold G c σ) x := by
  have he : 0 ≤ epsStar G c x :=
    sum_nonneg fun v _ => mul_nonneg (by split_ifs <;> norm_num) (hx0 v)
  exact exists_half_avg_le hx0 _ hF _ he (sum_pairW_ge hG hC σ hx0 hx1)
