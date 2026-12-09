-- Prove2me | solution 1 for CanonicalStiefelLieSync.su3_steiner_deltoid_cone_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:23:34.497479+00:00
-- url     : https://prove2.me/submissions/7f9e42eb-f804-4c67-84cd-9dd731007497

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_59.hex_1e.Thm_CanonicalStiefelLieSync_expr4_eq_of_norm
import Theorems.hex_ad.hex_7a.Thm_CanonicalStiefelLieSync_int_sq_nonneg

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (C S M : Int)
    (hM : 0 < M) (hlo : 0 ≤ 2 * C + 3 * M) (hC : C < 3 * M)
    (hDelta : 0 ≤ 27 * ((M * M) * (M * M)) - 18 * ((M * M) * (C * C + S * S)) -
                  ((C * C + S * S) * (C * C + S * S)) +
                  8 * (M * (C * (C * C - 3 * (S * S))))) :
    3 * (S * S) ≤ (3 * M - C) * (3 * M - C) ∧
    6 * (M * (3 * M - C)) + 5 * ((3 * M - C) * (3 * M - C)) - 3 * (S * S) ≥
    6 * (M * (3 * M - C)) + 4 * ((3 * M - C) * (3 * M - C)) ∧
    0 < 6 * (M * (3 * M - C)) + 5 * ((3 * M - C) * (3 * M - C)) - 3 * (S * S) := by
  have hident := expr4_eq_of_norm deltoid_lhs deltoid_rhs rfl C (S * S) M 0
  dsimp only [deltoid_lhs, deltoid_rhs, eC, eAdd, eSub, eMul, eSq, Expr4.eval] at hident
  let t : Int := 3 * (S * S) - (3 * M - C) * (3 * M - C)
  have ht_le : t ≤ 0 := by
    cases Decidable.em (t ≤ 0) with
    | inl hle => exact hle
    | inr hnot =>
      have hpos : 0 < t := by omega
      have hsq1 : 0 ≤ ((3 * M - C) * (3 * M - C)) * ((2 * C + 3 * M) * (2 * C + 3 * M)) :=
        Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
      have hC6 : 0 ≤ C + 6 * M := by omega
      have hbc : 0 ≤ (2 * C + 3 * M) * (C + 6 * M) := Int.mul_nonneg hlo hC6
      have htbc : 0 ≤ t * ((2 * C + 3 * M) * (C + 6 * M)) := Int.mul_nonneg (by omega) hbc
      have htsq : 0 < t * t := Int.mul_pos hpos hpos
      have h9D : 0 ≤ 9 * (27 * ((M * M) * (M * M)) - 18 * ((M * M) * (C * C + S * S)) -
                  ((C * C + S * S) * (C * C + S * S)) +
                  8 * (M * (C * (C * C - 3 * (S * S))))) := by omega
      dsimp only [t] at htbc htsq
      omega
  have hdel : 0 < 3 * M - C := by omega
  have hMdel : 0 < M * (3 * M - C) := Int.mul_pos hM hdel
  have hsq : 0 < (3 * M - C) * (3 * M - C) := Int.mul_pos hdel hdel
  exact ⟨by omega, by omega, by omega⟩
