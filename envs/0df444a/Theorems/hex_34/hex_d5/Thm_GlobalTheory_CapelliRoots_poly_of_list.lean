-- Prove2me | Theorems.hex_34.hex_d5.Thm_GlobalTheory_CapelliRoots_poly_of_list
-- name    : GlobalTheory.CapelliRoots.poly_of_list
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:57:33.691876+00:00
-- url     : https://prove2.me/theorems/34d5ef0f-8dbb-51db-a62d-91aacc6fea62
-- title:
--   Capelli Roots: poly of list
-- statement:
--   The Capelli Roots construction uses the poly of list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightFunctionalCharacter.lean#L47-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightFunctionalCharacter.lean#L47-L65

import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightFunctionalCharacter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CapelliRoots

theorem GlobalTheory.CapelliRoots.poly_of_list {V : Type} [AddCommGroup V] [Module ℂ V] :
    ∀ (L : List (ℂ → Module.End ℂ V)),
      (∀ f ∈ L, ∃ (c : ℂ) (D : Module.End ℂ V), ∀ u, f u = algebraMap ℂ _ (c * u) + D) →
      ∀ (ℓ : V →ₗ[ℂ] ℂ) (w : V), ∃ P : Polynomial ℂ, ∀ u, ℓ ((L.map (fun f => f u)).prod w) = P.eval u := by sorry
