-- Prove2me | Theorems.hex_23.hex_d4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_shiftedLpNorm_convex_oneLipschitz
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.shiftedLpNorm_convex_oneLipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:06:39.751853+00:00
-- url     : https://prove2.me/theorems/23d4d317-f541-42f5-9462-acfe26e9a4ba
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: shifted Lp Norm convex one Lipschitz
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the shifted Lp Norm convex one Lipschitz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L113-L136
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L113-L136

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.shiftedLpNorm_convex_oneLipschitz {p c : ℝ} (hp : 1 ≤ p) :
    O3.IsConvexObjective (fun x : Point d => lpNorm p x - c) ∧
      IsOneLipschitz p (fun x : Point d => lpNorm p x - c) := by sorry
