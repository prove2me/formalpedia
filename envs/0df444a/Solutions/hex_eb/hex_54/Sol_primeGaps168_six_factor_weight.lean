-- Prove2me | solution 1 for primeGaps168_six_factor_weight
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:14:26.630203+00:00
-- url     : https://prove2.me/submissions/988edd4b-593f-402f-ba65-7e5306966ce4

import Mathlib
open Finset
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem solution (g : Finset (Fin 6) → ℝ)
    (hg : ∀ D,
      (if D.card = 0 then 1 else if D.card = 1 then -1 else
        if D.card = 2 then 0.49 else if D.card = 3 then -3.204 else 0) ≤ g D ∧
      g D ≤ (if D.card = 0 ∨ D.card = 2 then 1 else if D.card = 1 then -0.05 else 0)) :
  let hit (U V Z : Finset (Fin 6)) : ℕ :=
    if 0 < U.card ∧ 0 < V.card ∧ 0 < Z.card ∧
      (U.card < 3 ∨ U.card = 3 ∧ 5 ∉ U) ∧
      (V.card < 3 ∨ V.card = 3 ∧ 5 ∉ V) ∧
      (Z.card < 3 ∨ Z.card = 3 ∧ 5 ∉ Z) ∧
      ((U.card ≤ 1 ∧ 5 ∉ U) ∨ (V.card ≤ 1 ∧ 5 ∉ V) ∨ (Z.card ≤ 1 ∧ 5 ∉ Z))
    then 1 else 0
  |(∑ D ∈ univ.powerset, g D) + (∑ U ∈ (univ : Finset (Fin 6)).powerset,
    ∑ V ∈ (univ \ U).powerset, (hit U V ((univ \ U) \ V) : ℝ)) * (1.213/6)| ≤ 40 := by
  dsimp only
  let hit (U V Z : Finset (Fin 6)) : ℕ :=
    if 0 < U.card ∧ 0 < V.card ∧ 0 < Z.card ∧
      (U.card < 3 ∨ U.card = 3 ∧ 5 ∉ U) ∧
      (V.card < 3 ∨ V.card = 3 ∧ 5 ∉ V) ∧
      (Z.card < 3 ∨ Z.card = 3 ∧ 5 ∉ Z) ∧
      ((U.card ≤ 1 ∧ 5 ∉ U) ∨ (V.card ≤ 1 ∧ 5 ∉ V) ∨ (Z.card ≤ 1 ∧ 5 ∉ Z))
    then 1 else 0
  have count : ∑ U ∈ (univ : Finset (Fin 6)).powerset,
      ∑ V ∈ (univ \ U).powerset, hit U V ((univ \ U) \ V) = 120 := by
    unfold hit
    decide +kernel
  change |(∑ D ∈ univ.powerset, g D) + (∑ U ∈ (univ : Finset (Fin 6)).powerset,
    ∑ V ∈ (univ \ U).powerset, (hit U V ((univ \ U) \ V) : ℝ)) * (1.213/6)| ≤ 40
  simp_rw [← Nat.cast_sum,count]
  let lo6 (d : ℕ) : ℝ := if d = 0 then 1 else if d = 1 then -1 else
    if d = 2 then 0.49 else if d = 3 then -3.204 else 0
  let hi6 (d : ℕ) : ℝ := if d = 0 ∨ d = 2 then 1 else if d = 1 then -0.05 else 0
  have hl := sum_le_sum (s := (univ : Finset (Fin 6)).powerset) (fun D _ => (hg D).1)
  have hu := sum_le_sum (s := (univ : Finset (Fin 6)).powerset) (fun D _ => (hg D).2)
  have lo : ∑ D ∈ (univ : Finset (Fin 6)).powerset, lo6 D.card = -61.73 := by
    rw [sum_powerset_apply_card lo6,card_univ,Fintype.card_fin]
    norm_num [lo6,sum_range_succ,Nat.choose,nsmul_eq_mul]
  have hi : ∑ D ∈ (univ : Finset (Fin 6)).powerset, hi6 D.card = 15.7 := by
    rw [sum_powerset_apply_card hi6,card_univ,Fintype.card_fin]
    norm_num [hi6,sum_range_succ,Nat.choose,nsmul_eq_mul]
  rw [lo] at hl
  rw [hi] at hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩
