-- Prove2me | solution 2 for GlobalTheory.T.qdet_apply_eq_prod_of_gelfVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:25:36.464977+00:00
-- url     : https://prove2.me/submissions/2ddfc065-75e7-4845-870e-b9c41684d861

import Mathlib
import Definitions.hex_9f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CapelliOfGelfand
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_d8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CapelliOfGelfandStatement
import Theorems.hex_54.hex_00.Thm_GlobalTheory_CapelliNewton_capelli_of_gelfand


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) (E : Fin n → Fin n → Module.End ℂ V) (χ : Fin n → ℂ), GlRel E → (∀ (k : ℕ) (v : V), etr E (k + 1) v = gelfVal χ (k + 1) • v) → ∀ (Y : ℂ) (v : V), qdet E (Y + ((n : ℂ) - 1) / 2) v = (∏ s, (Y + χ s)) • v := by
  first | exact @GlobalTheory.CapelliNewton.capelli_of_gelfand | exact GlobalTheory.CapelliNewton.capelli_of_gelfand | (intros; apply GlobalTheory.CapelliNewton.capelli_of_gelfand <;> assumption)
end _root_.GlobalTheory.T
