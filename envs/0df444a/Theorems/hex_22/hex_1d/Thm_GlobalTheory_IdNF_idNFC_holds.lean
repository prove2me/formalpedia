-- Prove2me | Theorems.hex_22.hex_1d.Thm_GlobalTheory_IdNF_idNFC_holds
-- name    : GlobalTheory.IdNF.idNFC_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:41:13.401266+00:00
-- url     : https://prove2.me/theorems/221d7c46-68ce-5311-9bea-2b59e70e1e6b
-- title:
--   Id NF: id NFC holds
-- statement:
--   The Id NF construction uses the id NFC holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFrameSelfNormalFormExistsProof.lean#L326-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFrameSelfNormalFormExistsProof.lean#L326-L355

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_51.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameSelfNormalFormExistsProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.IdNF
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.IdNF.idNFC_holds : GlobalTheory.TypeAsm.IdNFC := by sorry
