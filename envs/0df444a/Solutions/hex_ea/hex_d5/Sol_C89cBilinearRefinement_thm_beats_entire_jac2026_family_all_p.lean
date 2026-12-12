-- Prove2me | solution 1 for C89cBilinearRefinement.thm_beats_entire_jac2026_family_all_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:34:10.909403+00:00
-- url     : https://prove2.me/submissions/a47346be-235f-4d93-b8c7-785ae7772350

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG
import Theorems.hex_97.hex_0b.Thm_C89cBilinearRefinement_bernstein7_nonneg

open C89cBilinearRefinement

theorem solution (r d : Int) (hr : 0 ≤ r) (hrd : r ≤ d) (hd : 0 < d) :
    C89c_new_num * (2 ^ 34 * d ^ 9) < f0_hom r d * C89c_new_den := by
  let D : Int := 1266243888736368738432
  let b0 : Int := 5735153511346504530895
  let b1 : Int := 39888429705593196434695
  let b2 : Int := 119326359730168258947435
  let b3 : Int := 198934826767424328734579
  let b4 : Int := 199553835167655995551181
  let b5 : Int := 120414800466475733527509
  let b6 : Int := 40463556703644220908601
  let b7 : Int := 5840467714248126995569
  let L0 : Int := 1688579800411200009791
  let L1 : Int := 9608857943562168052770
  let u : Int := d - r
  have h_bern : 0 ≤ b0 * u ^ 7 + b1 * r * u ^ 6 + b2 * r ^ 2 * u ^ 5 + b3 * r ^ 3 * u ^ 4 +
                    b4 * r ^ 4 * u ^ 3 + b5 * r ^ 5 * u ^ 2 + b6 * r ^ 6 * u + b7 * r ^ 7 :=
    bernstein7_nonneg r d hr hrd b0 b1 b2 b3 b4 b5 b6 b7
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h_sq : 0 ≤ (258 * r - 185 * d) ^ 2 := by
    have : (258 * r - 185 * d) ^ 2 = (258 * r - 185 * d) * (258 * r - 185 * d) := by grind
    rw [this]
    cases Int.le_total 0 (258 * r - 185 * d) with
    | inl h => exact Int.mul_nonneg h h
    | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have h_term1 : 0 ≤ (258 * r - 185 * d) ^ 2 *
      (b0 * u ^ 7 + b1 * r * u ^ 6 + b2 * r ^ 2 * u ^ 5 + b3 * r ^ 3 * u ^ 4 +
       b4 * r ^ 4 * u ^ 3 + b5 * r ^ 5 * u ^ 2 + b6 * r ^ 6 * u + b7 * r ^ 7) :=
    Int.mul_nonneg h_sq h_bern
  have h_dpos : ∀ k : Nat, 0 < d ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Int.pow_succ]; exact Int.mul_pos ih hd
  have h_d9 : 0 < d ^ 9 := h_dpos 9
  have h_d8 : 0 < d ^ 8 := h_dpos 8
  have hu : 0 ≤ u := Int.sub_nonneg.mpr hrd
  have h_L0 : 0 < L0 * d ^ 9 := Int.mul_pos (by decide) h_d9
  have h_L1 : 0 ≤ L1 * u * d ^ 8 := Int.mul_nonneg (Int.mul_nonneg (by decide) hu) (Int.le_of_lt h_d8)
  have h_id : D * (f0_hom r d - 776675 * d ^ 9) =
      (258 * r - 185 * d) ^ 2 *
        (b0 * u ^ 7 + b1 * r * u ^ 6 + b2 * r ^ 2 * u ^ 5 + b3 * r ^ 3 * u ^ 4 +
         b4 * r ^ 4 * u ^ 3 + b5 * r ^ 5 * u ^ 2 + b6 * r ^ 6 * u + b7 * r ^ 7) +
      L0 * d ^ 9 + L1 * u * d ^ 8 := by
    unfold f0_hom
    grind
  have h_Dpos : 0 < D := by decide
  have h_gt : 776675 * d ^ 9 < f0_hom r d := by
    have h_prod : 0 < D * (f0_hom r d - 776675 * d ^ 9) := by omega
    have h_diff : 0 < f0_hom r d - 776675 * d ^ 9 := by
      if h : 0 < f0_hom r d - 776675 * d ^ 9 then
        exact h
      else
        have hle : f0_hom r d - 776675 * d ^ 9 ≤ 0 := by omega
        have : D * (f0_hom r d - 776675 * d ^ 9) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt h_Dpos) hle
        omega
    omega
  have h_new : C89c_new_num * 2 ^ 34 < 776675 * C89c_new_den := by decide
  have h_step1 : C89c_new_num * 2 ^ 34 * d ^ 9 < 776675 * C89c_new_den * d ^ 9 :=
    Int.mul_lt_mul_of_pos_right h_new h_d9
  have h_den_pos : 0 < C89c_new_den := by decide
  have h_step2 : 776675 * d ^ 9 * C89c_new_den < f0_hom r d * C89c_new_den :=
    Int.mul_lt_mul_of_pos_right h_gt h_den_pos
  have h_eq1 : C89c_new_num * (2 ^ 34 * d ^ 9) = C89c_new_num * 2 ^ 34 * d ^ 9 := by grind
  have h_eq2 : 776675 * C89c_new_den * d ^ 9 = 776675 * d ^ 9 * C89c_new_den := by grind
  omega
