-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm08_Bn_QSodd_matrix_shifted_pd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:08:35.091218+00:00
-- url     : https://prove2.me/submissions/63f573aa-e080-4d94-9ef4-3b06f16d1415

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let M : Mat2 := ⟨6 * n - 7, -2 * n, -2 * n, 6 * n - 9⟩
    M.tr = 4 * (3 * n - 4) ∧
    M.det = (32 * m + 96) * m + 63 ∧
    0 < M.tr ∧ 0 < M.det := by
  intro m M
  simp only [m, M, Mat2.tr, Mat2.det]
  refine ⟨by ring, by ring, by omega, by nlinarith⟩
