-- Prove2me | Theorems.hex_23.hex_e9.Thm_Ad3P_CuspidalityAtInfinity_isAut
-- name    : Ad3P.CuspidalityAtInfinity.isAut
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:32:58.090257+00:00
-- url     : https://prove2.me/theorems/23e9ee8e-f6a9-51e6-99c0-c851a8ac2a12
-- title:
--   Cuspidality At Infinity: is Aut
-- statement:
--   The Cuspidality At Infinity construction uses the is Aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L489-L512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L489-L512

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_01.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspSSDB
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_8d.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphZero
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_PsiLoc
import Definitions.hex_04.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolRep
import Definitions.hex_98.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QdetMemAdjSub
import Definitions.hex_03.hex_4f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_FinsumOfIntegral
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_98.hex_35.Thm_GlobalTheory_LocTriv_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Af Matrix
open Ad3P Ad3P.CuspidalityAtInfinity
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
variable {V : Submodule ℂ (Ad3.G3 → ℂ)} (hV : Ad3.WhA V)

theorem Ad3P.CuspidalityAtInfinity.isAut (U : V →ₗ[ℂ] archSmooth ℚ 3)
    (hU1 : ∀ W : V, IsLeftInvariant (U W : Ad3.G3 → ℂ) ∧ HasModerateGrowth (U W : Ad3.G3 → ℂ) ∧
      IsCuspidal (U W : Ad3.G3 → ℂ) ∧ FourierWhittaker.whittaker (U W : Ad3.G3 → ℂ) = W)
    (hU2 : ∀ (W : V) h g, (U ⟨fun x => W.1 (x * h), hV.stable _ W.2 h⟩ : Ad3.G3 → ℂ) g = (U W : Ad3.G3 → ℂ) (g * h))
    (W : V) (hK : IsKFinite W.1) (hZ : IsZFinite (U W)) : IsAutomorphicForm (U W : Ad3.G3 → ℂ) := by sorry
