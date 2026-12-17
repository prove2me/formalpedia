-- Prove2me | solution 2 for GlobalTheory.HodgeLocGeo.Pointwise.log_prod_rpow_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:37:17.53485+00:00
-- url     : https://prove2.me/submissions/1ad74291-ae6e-4f28-8839-5d256c7f9361

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_da.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSqInverseTransposeRevStatement
import Definitions.hex_85.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSqStatement
import Definitions.hex_63.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotientStatement
import Definitions.hex_62.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramDeterminantBounds
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
namespace GlobalTheory.HodgeLocGeo.Pointwise
theorem _root_.solution {κ : Type} [Fintype κ] (x l : κ → ℝ) (hx : ∀ i, 0 < x i) :
    Real.log (∏ i, x i ^ (-l i)) = -∑ i, l i * Real.log (x i) := by
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hx i) _).ne'), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_rpow (hx i)]; ring
end GlobalTheory.HodgeLocGeo.Pointwise
