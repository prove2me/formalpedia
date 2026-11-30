-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.continuous_gK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:55:06.813631+00:00
-- url     : https://prove2.me/submissions/7d5bd73f-1f56-4dc5-bb0c-809cda566662

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg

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
theorem _root_.solution : Continuous (gK ε) := by
  have h : gK ε = fun k : Formalism.REAL.KG ε => ((((k : Formalism.REAL.UJ ε) : (Matrix (Fin m) (Fin m) ℂ)ˣ))⁻¹ : (Matrix (Fin m) (Fin m) ℂ)ˣ).val := by
    funext k; rfl
  rw [h]
  exact Units.continuous_coe_inv.comp (continuous_subtype_val.comp continuous_subtype_val)
end PositivityTheory.Rg.Sw.FFTSteps.CA
