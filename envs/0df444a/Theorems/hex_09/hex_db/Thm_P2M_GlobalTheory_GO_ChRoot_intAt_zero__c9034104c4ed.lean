-- Prove2me | Theorems.hex_09.hex_db.Thm_P2M_GlobalTheory_GO_ChRoot_intAt_zero__c9034104c4ed
-- name    : P2M_GlobalTheory_GO_ChRoot_intAt_zero__c9034104c4ed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:13:26.163418+00:00
-- url     : https://prove2.me/theorems/09dba9a6-fe25-56f9-9584-565b49b1b8aa
-- title:
--   P2 M Global Theory GO Ch Root int At zero  c9034104c4ed: P2 M Global Theory GO Ch Root int At zero  c9034104c4ed
-- statement:
--   The P2 M Global Theory GO Ch Root int At zero  c9034104c4ed construction uses the P2 M Global Theory GO Ch Root int At zero  c9034104c4ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtNatCast.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtNatCast.lean#L14-L14

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.ChRoot
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}

theorem P2M_GlobalTheory_GO_ChRoot_intAt_zero__c9034104c4ed : IntAt P (0 : E) := by sorry

alias «GlobalTheory».«GO».«ChRoot».«intAt_zero'» := P2M_GlobalTheory_GO_ChRoot_intAt_zero__c9034104c4ed
