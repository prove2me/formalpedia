-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.sq_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:33:43.070217+00:00
-- url     : https://prove2.me/submissions/f218cb67-1f2a-4d3e-9b95-64883d82dd25

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_b4.hex_30.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_sum_sq_mulVec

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
theorem _root_.solution (u : Matrix (Fin m) (Fin m) ℂ) (hu : uᴴ * u = 1) (x : Fin m → Fin n → ℂ) : sq (act u x) = sq x := by
  unfold sq
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a i => ‖x a i‖ ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_sq_mulVec u hu (fun b => x b i)
end PositivityTheory.Rg.Sw.FFTSteps.CA
