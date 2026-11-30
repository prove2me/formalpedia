-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.norm_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:59:40.074137+00:00
-- url     : https://prove2.me/submissions/6e32b853-ac8e-405e-b31e-858a3e049de0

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
theorem _root_.solution (x : Fin m → Fin n → ℂ) (a : Fin m) (i : Fin n) : ‖x a i‖ ^ 2 ≤ sq x := by
  unfold sq
  calc ‖x a i‖ ^ 2 ≤ ∑ i', ‖x a i'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ‖x a i'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    _ ≤ ∑ a', ∑ i', ‖x a' i'‖ ^ 2 :=
        Finset.single_le_sum (f := fun a' => ∑ i', ‖x a' i'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a)
end PositivityTheory.Rg.Sw.FFTSteps.CA
