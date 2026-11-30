-- Prove2me | solution 1 for GlobalTheory.SepReal.BoostHilbertSchmidtTrace.hsn_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:11:57.964012+00:00
-- url     : https://prove2.me/submissions/d3422038-4c57-455a-b9d2-c3668f10835e

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPositiveBlockColumnEqStatement
import Definitions.hex_a0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIndefiniteUnitaryBoostHilbertSchmidtStatement
import Definitions.hex_2d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoostDecompositionNormBoundOfEmbeddingLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.BoostHilbertSchmidtTrace
namespace GlobalTheory.SepReal.BoostHilbertSchmidtTrace
theorem _root_.solution {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : hsn M ^ 2 = ∑ a, ∑ b, ‖M a b‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
end GlobalTheory.SepReal.BoostHilbertSchmidtTrace
