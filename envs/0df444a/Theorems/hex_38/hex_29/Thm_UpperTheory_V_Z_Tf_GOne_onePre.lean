-- Prove2me | Theorems.hex_38.hex_29.Thm_UpperTheory_V_Z_Tf_GOne_onePre
-- name    : UpperTheory.V.Z.Tf.GOne.onePre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:42:08.643747+00:00
-- url     : https://prove2.me/theorems/3829c076-c690-54a4-b6a6-1d2532b3df24
-- title:
--   GOne: one Pre
-- statement:
--   The GOne construction uses the one Pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL1SpectralBounds/OnePre.lean#L57-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL1SpectralBounds/OnePre.lean#L57-L69

import Definitions.hex_80.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_CuspOrTwoAlt
import Definitions.hex_82.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_FormsFiniteGL
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_c5.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL1SpectralBounds_OnePre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F UpperTheory.V.Z.Tf.GOne

theorem UpperTheory.V.Z.Tf.GOne.onePre :
    OnePre := by sorry
