-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.wienerHopfBoundaryProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:13:45.493009+00:00
-- url     : https://prove2.me/submissions/301103ce-9072-4707-b550-0db45380f6aa

import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
open Filter
open scoped Topology
set_option autoImplicit false

/-- The normalised interior factor product extends to the zero-rate boundary. -/
theorem solution (f g : Real → Complex) (c psi : Complex)
    (hf : ContinuousWithinAt f (Set.Ioi 0) 0)
    (hg : ContinuousWithinAt g (Set.Ioi 0) 0)
    (h : ∀ r : Real, 0 < r → f r * g r = c * ((r : Complex) + psi)) :
    f 0 * g 0 = c * psi := by
  have h₁ : Tendsto (fun r => f r * g r) (𝓝[Set.Ioi 0] 0) (𝓝 (f 0 * g 0)) :=
    hf.mul hg
  have h₂ : Tendsto (fun r : Real => c * ((r : Complex) + psi))
      (𝓝[Set.Ioi 0] 0) (𝓝 (c * psi)) := by
    have hc : Tendsto (fun r : Real => (r : Complex)) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.continuousWithinAt
    simpa only [zero_add] using tendsto_const_nhds.mul (hc.add tendsto_const_nhds)
  have he : (fun r => f r * g r) =ᶠ[𝓝[Set.Ioi 0] 0]
      (fun r : Real => c * ((r : Complex) + psi)) :=
    eventually_nhdsWithin_of_forall fun r hr => h r hr
  exact tendsto_nhds_unique h₁ (h₂.congr' he.symm)
