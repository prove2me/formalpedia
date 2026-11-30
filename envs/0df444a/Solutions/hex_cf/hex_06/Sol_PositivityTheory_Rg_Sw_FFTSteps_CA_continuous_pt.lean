-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.continuous_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:55:10.230604+00:00
-- url     : https://prove2.me/submissions/70ab6e82-34a8-47f4-89c3-e99c8df2a9b0

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA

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
theorem _root_.solution (k : Fin m × Fin n × Bool) : Continuous fun x : Fin m → Fin n → ℂ => pt x k := by
  rcases k with ⟨a, i, _ | _⟩
  · simp only [pt, Bool.false_eq_true, if_false]; fun_prop
  · simp only [pt, if_true]; fun_prop
end PositivityTheory.Rg.Sw.FFTSteps.CA
