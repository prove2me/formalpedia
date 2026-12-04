-- Prove2me | solution 1 for GlobalTheory.T.induced_k_finite_restriction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:05:55.310482+00:00
-- url     : https://prove2.me/submissions/d8222009-b21f-4b17-8fec-83a712d23e95

import Mathlib
import Definitions.hex_ca.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedKFiniteRestriction
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_7c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedKFiniteRestrictionStatement
import Theorems.hex_ba.hex_e1.Thm_GlobalTheory_DualInd_dualFn_values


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
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (I : Datum ε) (φ : UJ ε → I.V), φ ∈ I.fns → IsKFinFun φ → (∃ f' ∈ I.dualFns, IsKFinFun f' ∧ ∀ k ∈ KG ε, f' k = φ k) ∧ IsKFinIn I.M I.σ (φ 1) ∧ (φ ≠ 0 → ∃ k ∈ KG ε, φ k ≠ 0) := by
  first | exact @GlobalTheory.DualInd.dualFn_values | exact GlobalTheory.DualInd.dualFn_values | (intros; apply GlobalTheory.DualInd.dualFn_values <;> assumption)
end _root_.GlobalTheory.T
