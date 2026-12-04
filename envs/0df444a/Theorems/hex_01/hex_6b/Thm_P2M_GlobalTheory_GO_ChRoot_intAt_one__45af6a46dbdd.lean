-- Prove2me | Theorems.hex_01.hex_6b.Thm_P2M_GlobalTheory_GO_ChRoot_intAt_one__45af6a46dbdd
-- name    : P2M_GlobalTheory_GO_ChRoot_intAt_one__45af6a46dbdd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:13:24.671925+00:00
-- url     : https://prove2.me/theorems/016b7824-f088-5456-9fe4-0e7418b3a33f
-- title:
--   P2 M Global Theory GO Ch Root int At one  45af6a46dbdd: P2 M Global Theory GO Ch Root int At one  45af6a46dbdd
-- statement:
--   The P2 M Global Theory GO Ch Root int At one  45af6a46dbdd construction uses the P2 M Global Theory GO Ch Root int At one  45af6a46dbdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtNatCast.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtNatCast.lean#L16-L16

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

theorem P2M_GlobalTheory_GO_ChRoot_intAt_one__45af6a46dbdd : IntAt P (1 : E) := by sorry

alias «GlobalTheory».«GO».«ChRoot».«intAt_one'» := P2M_GlobalTheory_GO_ChRoot_intAt_one__45af6a46dbdd
