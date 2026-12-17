-- Prove2me | solution 1 for GlobalTheory.HodgeLocGeo.Pointwise.log_prod_rpow_neg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:26:56.910311+00:00
-- url     : https://prove2.me/submissions/aa460733-6ace-4787-a673-3094e27b02ea

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_da.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSqInverseTransposeRevStatement
import Definitions.hex_85.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSqStatement
import Definitions.hex_63.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotientStatement
import Definitions.hex_62.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramDeterminantBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
noncomputable section
open GlobalTheory GlobalTheory.HodgeLocGeo GlobalTheory.HodgeLocGeo.Pointwise
theorem _root_.solution {κ : Type} [Fintype κ] (x l : κ → ℝ) (hx : ∀ i, 0 < x i) :
    Real.log (∏ i, x i ^ (-l i)) = -∑ i, l i * Real.log (x i) := by
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hx i) _).ne'), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Real.log_rpow (hx i)]; ring
