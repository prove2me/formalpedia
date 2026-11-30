-- Prove2me | Theorems.hex_40.hex_bb.Thm_GlobalTheory_T_etaleSheafExtendScalars_zmod_kernel_locally_multiple
-- name    : GlobalTheory.T.etaleSheafExtendScalars_zmod_kernel_locally_multiple
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:39:22.092064+00:00
-- url     : https://prove2.me/theorems/40bb306b-2abe-47e5-bd87-ef2ce0435c71
-- title:
--   T: etale Sheaf Extend Scalars zmod kernel locally multiple
-- statement:
--   The T construction uses the etale Sheaf Extend Scalars zmod kernel locally multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafExtendScalarsZmodKernelLocallyMultipleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSheafExtendScalarsZmodKernelLocallyMultipleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fe.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafExtendScalarsZmodKernelLocallyMultiple
import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_fc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafExtendScalarsZmodKernelLocallyMultipleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etaleSheafExtendScalars_zmod_kernel_locally_multiple : ∀ (Q q : ℕ) [NeZero Q] (hq : q ∣ Q) (M : Shv (ZMod Q)) (U : Scheme.{0}) (x : Sec M U), extSh.sec (ZMod.castHom hq (ZMod q)) M U x = 0 → Loc U fun V g => ∃ y : Sec M V, Sec.res g x = q • y := by sorry
