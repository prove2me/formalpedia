-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm21_wf4_14d_scalars_and_coherence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:23:37.499453+00:00
-- url     : https://prove2.me/submissions/8ce13d53-0ee0-408b-aa68-ff961435ccf4

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_a2.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_nonneg

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (al be : Int) (hal : 0 ≤ al) (hbe : 0 ≤ be) :
    0 < 12 * (al * be) + 20 * al + 19 ∧
    0 < 3 * (4 * (al * be) + 8 * al + 9) ∧
    (6 + 9 * be - 3 * al < 0 ↔ 2 + 3 * be < al) := by
  have hab : 0 ≤ al * be := int_mul_nonneg hal hbe
  omega
