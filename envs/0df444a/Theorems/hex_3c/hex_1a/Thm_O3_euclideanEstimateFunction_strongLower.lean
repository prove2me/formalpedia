-- Prove2me | Theorems.hex_3c.hex_1a.Thm_O3_euclideanEstimateFunction_strongLower
-- name    : O3.euclideanEstimateFunction_strongLower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:26.892885+00:00
-- url     : https://prove2.me/theorems/3c1ae285-99d2-417e-bb0c-086d06cc5b60
-- title:
--   O3: euclidean Estimate Function strong Lower
-- statement:
--   The O3 construction uses the euclidean Estimate Function strong Lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanPhase.lean#L136-L148
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanPhase.lean#L136-L148

import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Definitions.hex_85.hex_a1.Def_O3_Stage8EuclideanMinimizer
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
set_option autoImplicit true
open O3

theorem O3.euclideanEstimateFunction_strongLower {d : ℕ}
    (P : AdmissibleInstance d 2) {M : ℝ} (hM : 0 < M)
    (k : ℕ) (x : Vec d) :
    euclideanEstimateFunction P M k x ≥
      euclideanEstimateMinimum P M k + M / 2 *
        (lpNorm 2 (x - euclideanEstimateMinimizer P M k)) ^ (2 : ℕ) := by sorry
