-- Prove2me | Theorems.hex_29.hex_ff.Thm_GlobalTheory_AtPBd_mulMap_inclK
-- name    : GlobalTheory.AtPBd.mulMap_inclK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:08:44.701666+00:00
-- url     : https://prove2.me/theorems/29fff710-8536-5348-af5f-96604c280c11
-- title:
--   At PBd: mul Map incl K
-- statement:
--   The At PBd construction uses the mul Map incl K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitNormBounds.lean#L159-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitNormBounds.lean#L159-L162

import Mathlib
import Definitions.hex_c2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SigmaSplitSymmInl
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_c7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConj
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitNormBounds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AtPBd
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p) (r : ℕ)

theorem GlobalTheory.AtPBd.mulMap_inclK (w : Fin G.m) (a : G.Fw w) :
    GlobalTheory.LKRes.Model.mulMap p (G.Fw w) r (inclK p (G.Fw w) r a) = algebraMap (G.Fw w) (PadicAlgCl p) a := by sorry
