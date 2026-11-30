-- Prove2me | Theorems.hex_43.hex_d3.Thm_V7_Stage5AboveTwoLowerS5F_physicalOracle_convex
-- name    : V7.Stage5AboveTwoLowerS5F.physicalOracle_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:34:14.007066+00:00
-- url     : https://prove2.me/theorems/43d39dc2-6289-4676-97ea-52abb6333be2
-- title:
--   Stage5 Above Two Lower S5 F: physical Oracle convex
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the physical Oracle convex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalAnalytic.lean#L51-L78
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalAnalytic.lean#L51-L78

import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
import Mathlib.Data.Real.Pointwise
import Definitions.hex_a0.hex_63.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalAnalytic
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open scoped Pointwise

theorem V7.Stage5AboveTwoLowerS5F.physicalOracle_convex {d : ℕ} (x0 : Point d) {L R rT : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hrT : 0 < rT)
    (bar : PairOracle d) (hconv : O3.IsConvexObjective bar.value) :
    O3.IsConvexObjective (physicalOracle x0 L R rT bar).value := by sorry
