-- Prove2me | Theorems.hex_2e.hex_76.Thm_GlobalTheory_algebraMap_padicInt_qbar_continuous
-- name    : GlobalTheory.algebraMap_padicInt_qbar_continuous
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:04:25.983387+00:00
-- url     : https://prove2.me/theorems/2e768fc5-5cd0-5410-bbfb-fb58b00f7dbb
-- title:
--   Global Theory: algebra Map padic Int qbar continuous
-- statement:
--   The Global Theory construction uses the algebra Map padic Int qbar continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraMapPadicIntQbarContinuous.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraMapPadicIntQbarContinuous.lean#L8-L11

import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapPadicIntQbarContinuous
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.algebraMap_padicInt_qbar_continuous (l : ℕ) [Fact l.Prime] :
    Continuous (algebraMap ℤ_[l] (Qbar l)) := by sorry
