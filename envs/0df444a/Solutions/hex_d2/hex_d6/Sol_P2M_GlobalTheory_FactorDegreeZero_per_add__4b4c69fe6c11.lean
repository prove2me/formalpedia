-- Prove2me | solution 1 for P2M_GlobalTheory_FactorDegreeZero_per_add__4b4c69fe6c11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:39:57.146118+00:00
-- url     : https://prove2.me/submissions/32714bb3-52f1-4f87-9738-a937a32ca20f

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingHolomorphicExpLogConvexStatement
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierExponentialHolomorphicLocalStatement
import Definitions.hex_59.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocalStatement
import Definitions.hex_db.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicCocycleTranslationCoboundaryStatement
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FactorDegreeZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FactorDegreeZero
theorem _root_.solution (t : Matrix (Fin g) (Fin g) ℂ) (x y : Fl g) :
    per t (x + y) = per t x + per t y := by
  ext i
  simp only [per, Pi.add_apply, Complex.ofReal_add, Matrix.vecMul, dotProduct, add_mul,
    Finset.sum_add_distrib]
  ring
end GlobalTheory.FactorDegreeZero
