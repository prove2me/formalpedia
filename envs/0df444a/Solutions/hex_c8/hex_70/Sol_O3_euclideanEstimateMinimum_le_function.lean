-- Prove2me | solution 1 for O3.euclideanEstimateMinimum_le_function
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:03.337804+00:00
-- url     : https://prove2.me/submissions/9bb096b8-a891-4c85-89c4-7f513bda6384

import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Definitions.hex_85.hex_a1.Def_O3_Stage8EuclideanMinimizer
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
import Theorems.hex_3c.hex_1a.Thm_O3_euclideanEstimateFunction_strongLower

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ}
    (P : AdmissibleInstance d 2) {M : ℝ} (hM : 0 < M)
    (k : ℕ) (x : Vec d) :
    euclideanEstimateMinimum P M k ≤ euclideanEstimateFunction P M k x := by
  have h := euclideanEstimateFunction_strongLower P hM k x
  have hterm : 0 ≤ M / 2 *
      (lpNorm 2 (x - euclideanEstimateMinimizer P M k)) ^ (2 : ℕ) :=
    mul_nonneg (div_nonneg hM.le (by norm_num)) (sq_nonneg _)
  linarith
end O3
