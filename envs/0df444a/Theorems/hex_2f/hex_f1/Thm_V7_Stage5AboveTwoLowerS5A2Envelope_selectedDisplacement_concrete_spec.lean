-- Prove2me | Theorems.hex_2f.hex_f1.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_selectedDisplacement_concrete_spec
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.selectedDisplacement_concrete_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:36:08.292886+00:00
-- url     : https://prove2.me/theorems/2ff14291-052f-5ddd-b44e-7034ab17f722
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: selected Displacement concrete spec
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the selected Displacement concrete spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelAssembly.lean#L52-L64
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelAssembly.lean#L52-L64

import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.selectedDisplacement_concrete_spec {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (hlip : IsOneLipschitz p ell) (x : Point d) :
    IsInfimalMinimizer (repairKernelBase p d) chi ell x
        (selectedDisplacement (repairKernelBase p d) chi ell x) ∧
      lpNorm p (selectedDisplacement (repairKernelBase p d) chi ell x) ≤
        chi - chi / 4 := by sorry
