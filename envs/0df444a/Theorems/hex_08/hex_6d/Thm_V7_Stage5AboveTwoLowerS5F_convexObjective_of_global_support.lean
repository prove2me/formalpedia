-- Prove2me | Theorems.hex_08.hex_6d.Thm_V7_Stage5AboveTwoLowerS5F_convexObjective_of_global_support
-- name    : V7.Stage5AboveTwoLowerS5F.convexObjective_of_global_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:36:00.403604+00:00
-- url     : https://prove2.me/theorems/086d5557-198c-5cf0-98a6-24883517d601
-- title:
--   Stage5 Above Two Lower S5 F: convex Objective of global support
-- statement:
--   A global supporting field implies convexity; this local wheel avoids any
--   packaged convex-envelope dependency.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/ObjectiveData.lean#L62-L96
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/ObjectiveData.lean#L62-L96

import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope

theorem V7.Stage5AboveTwoLowerS5F.convexObjective_of_global_support (f : Point d → ℝ) (g : Point d → Point d)
    (hsupport : ∀ x y, f x + pairing (g x) (y - x) ≤ f y) :
    O3.IsConvexObjective f := by sorry
