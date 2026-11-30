-- Prove2me | Theorems.hex_24.hex_88.Thm_GlobalTheory_EisM_norm_petersson_self_eq
-- name    : GlobalTheory.EisM.norm_petersson_self_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:53:43.776243+00:00
-- url     : https://prove2.me/theorems/24885e9c-14e1-5e9f-ac65-5ef147127c64
-- title:
--   Eis M: norm petersson self eq
-- statement:
--   The Eis M construction uses the norm petersson self eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormCoeffSeqExpDecayAtEveryCusp.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFormCoeffSeqExpDecayAtEveryCusp.lean#L14-L18

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_fb.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFormGamma1OfIsCuspFormCoeffSeqStatement
import Definitions.hex_ee.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormCoeffSeqExpDecayAtEveryCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM
open Matrix.SpecialLinearGroup
open scoped Pointwise

theorem GlobalTheory.EisM.norm_petersson_self_eq (k : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    ‖UpperHalfPlane.petersson (k : ℤ) f f z‖ = ‖f z‖ ^ 2 * z.im ^ k := by sorry
