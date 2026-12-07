-- Prove2me | solution 2 for GlobalTheory.HeckeFamilyMatrices.mat_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:11:25.884858+00:00
-- url     : https://prove2.me/submissions/c3a2996b-7d83-498f-bf86-5f2e13bd8ddd

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_d0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OldformTraceToGammaOneEqHeckeUlLevelRaising
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
theorem solution (γ : SL(2, ℤ)) : 0 < (mat γ).det := by 
  first | positivity | simp
