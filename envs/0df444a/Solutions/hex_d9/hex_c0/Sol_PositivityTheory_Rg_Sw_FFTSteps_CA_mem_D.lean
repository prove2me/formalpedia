-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.mem_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:59:37.874451+00:00
-- url     : https://prove2.me/submissions/e102d7ac-c0a7-4142-b98d-a21680a617d5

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
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution {d : ℕ} {t : (Fin m × Fin n × Bool) →₀ ℕ} (h : ∀ v, t v ≤ d) : t ∈ D m n d := by
  refine Finset.mem_image.2 ⟨fun v => ⟨t v, Nat.lt_succ_of_le (h v)⟩, Finset.mem_univ _, ?_⟩
  ext v; simp
end PositivityTheory.Rg.Sw.FFTSteps.CA
