-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.evX_Qp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:52:06.79183+00:00
-- url     : https://prove2.me/submissions/f8c79d56-0003-447a-874f-a7d7cf8541ac

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_60.hex_e2.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
variable (ε : Fin m → Bool)
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution (i j : Fin n) (x : Fin m → Fin n → ℂ) :
    evX (Qp ε i j) x = star (fun b => x b i) ⬝ᵥ (Matrix.diagonal (sgn ε) *ᵥ fun b => x b j) := by
  simp only [Qp, Qb, evX_eq, map_sub, map_sum, map_mul, eval_X, pt, if_true, Bool.false_eq_true, if_false,
    Finset.sum_filter, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases h : ε a <;> simp [sgn, h, pt]
end PositivityTheory.Rg.Sw.FFTSteps.CA
