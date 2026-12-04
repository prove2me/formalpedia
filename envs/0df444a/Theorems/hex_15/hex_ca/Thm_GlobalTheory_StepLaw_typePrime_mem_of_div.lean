-- Prove2me | Theorems.hex_15.hex_ca.Thm_GlobalTheory_StepLaw_typePrime_mem_of_div
-- name    : GlobalTheory.StepLaw.typePrime_mem_of_div
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:01:37.842182+00:00
-- url     : https://prove2.me/theorems/15caa196-7ba2-5267-8755-657fedcb35fc
-- title:
--   Step Law: type Prime mem of div
-- statement:
--   The Step Law construction uses the type Prime mem of div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StepSplittingCharactersTameLevelResidue.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StepSplittingCharactersTameLevelResidue.lean#L52-L58

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_c9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceOverTypePrimeDividesOrConjugateStatement
import Definitions.hex_6c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProductStatement
import Definitions.hex_eb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepSplittingCharactersTameLevelResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.StepLaw
variable {D : D7}

theorem GlobalTheory.StepLaw.typePrime_mem_of_div {P : Formalism.L2.Host.PiBar D.host} {k : Fin 2} {PP : Pl D.host.E} (h : P.Div k PP) :
    ((D.host.g k : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal := by sorry
