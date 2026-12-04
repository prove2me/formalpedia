-- Prove2me | solution 1 for GlobalTheory.CapelliRoots.Tm_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:34:53.354378+00:00
-- url     : https://prove2.me/submissions/8c03934e-5060-4bee-9b5f-85d4e2a32a36

import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightFunctionalCharacter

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
open Formalism.REAL
namespace GlobalTheory.CapelliRoots
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (E : Fin n → Fin n → Module.End ℂ V)
    (hE : Formalism.REAL.GlRel E) (p c d : Fin n) (hc : c ≠ p) (hd : d ≠ p) (x y : ℂ) :
    Commute (Formalism.REAL.Tm E y p p) (Formalism.REAL.Tm E x c d) := by
  have h := hE p p c d
  rw [if_neg (Ne.symm hc), if_neg hd, sub_zero, sub_eq_zero] at h
  unfold Formalism.REAL.Tm
  rw [if_pos rfl]
  refine Commute.add_left (Algebra.commute_algebraMap_left _ _) (Commute.add_right ?_ h)
  split_ifs
  · exact Algebra.commute_algebraMap_right _ _
  · exact Commute.zero_right _
end GlobalTheory.CapelliRoots
