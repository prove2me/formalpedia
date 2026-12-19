-- Prove2me | Theorems.hex_0f.hex_64.Thm_GlobalTheory_T_twisted_conj_tuple_at
-- name    : GlobalTheory.T.twisted_conj_tuple_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:04:29.601375+00:00
-- url     : https://prove2.me/theorems/0f64946d-dab5-5406-827f-3dc709122266
-- title:
--   T: twisted conj tuple at
-- statement:
--   The T construction uses the twisted conj tuple at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjTupleAtStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjTupleAtStatement.lean#L8-L9

import Mathlib
import Definitions.hex_45.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjTupleAt
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_a0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfRoot
import Definitions.hex_91.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjTupleAtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twisted_conj_tuple_at : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.RayClassFieldSt → GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.CasselmanWallach → TwAdm → TwChr → GlobalTheory.BigOn.Exp.TwConj.TupAt := by sorry
