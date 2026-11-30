-- Prove2me | Theorems.hex_21.hex_d2.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairSelectedGradient_support
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.repairSelectedGradient_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:36:31.898124+00:00
-- url     : https://prove2.me/theorems/21d2761e-e6b1-5ece-a3ed-a64d8b8e739b
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: repair Selected Gradient support
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the repair Selected Gradient support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelAssembly.lean#L79-L95
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelAssembly.lean#L79-L95

import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.repairSelectedGradient_support {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hlip : IsOneLipschitz p ell) (x y : Point d) :
    localSmoothingValue (repairKernelBase p d) chi ell x +
        O3.pairing
          (selectedEnvelopeGradient (repairKernelBase p d) chi ell x) (y - x) ≤
      localSmoothingValue (repairKernelBase p d) chi ell y := by sorry
