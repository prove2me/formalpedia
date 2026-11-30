-- Prove2me | Theorems.hex_13.hex_fc.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairSelectedOracle_coordinateGradient
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.repairSelectedOracle_coordinateGradient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:38:49.724064+00:00
-- url     : https://prove2.me/theorems/13fcbf45-1df5-4176-b8d6-8191daa06af4
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: repair Selected Oracle coordinate Gradient
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the repair Selected Oracle coordinate Gradient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelAssembly.lean#L156-L166
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelAssembly.lean#L156-L166

import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.repairSelectedOracle_coordinateGradient {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hlip : IsOneLipschitz p ell) :
    O3.IsCoordinateGradient (repairSelectedOracle p d chi ell).value
      (repairSelectedOracle p d chi ell).gradient := by sorry
