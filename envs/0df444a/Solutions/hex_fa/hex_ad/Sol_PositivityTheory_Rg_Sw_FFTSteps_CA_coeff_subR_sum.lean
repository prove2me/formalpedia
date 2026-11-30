-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.coeff_subR_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:17:45.436489+00:00
-- url     : https://prove2.me/submissions/1ec27c4f-1530-48f5-a2db-4db115e045d9

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_90.hex_03.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_mono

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
theorem _root_.solution (v : Matrix (Fin m) (Fin m) ℂ) (S : Finset ((Fin m × Fin n × Bool) →₀ ℕ))
    (a : ((Fin m × Fin n × Bool) →₀ ℕ) → ℂ) (t : (Fin m × Fin n × Bool) →₀ ℕ) :
    coeff t (subR v (∑ s ∈ S, monomial s (a s) : PX m n)) = ∑ s ∈ S, a s * coeff t (subR v (monomial s 1 : PX m n)) := by
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [subR_mono, coeff_C_mul]
end PositivityTheory.Rg.Sw.FFTSteps.CA
