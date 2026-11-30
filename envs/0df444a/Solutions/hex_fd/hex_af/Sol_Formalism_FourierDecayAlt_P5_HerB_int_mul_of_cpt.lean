-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.int_mul_of_cpt
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:56:16.662755+00:00
-- url     : https://prove2.me/submissions/6406d661-33f6-4cc8-9a94-87472ee6b325

import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix MeasureTheory Filter
open scoped ComplexConjugate ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB

end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution {a b : ℂ → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hU : tsupport a ⊆ {c | c ≠ 0}) (hb : ContinuousOn b {c | c ≠ 0}) : Integrable (fun x => a x * b x)  := by
  have hcont : Continuous (fun x => a x * b x) := by
    refine continuous_iff_continuousAt.2 (fun x => ?_)
    by_cases hx : x ∈ tsupport a
    · exact ha.continuousAt.mul (hb.continuousAt (isOpen_ne.mem_nhds (hU hx)))
    · have : (fun y => a y * b y) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        rw [hy]; simp
      exact (continuousAt_const).congr this.symm
  exact hcont.integrable_of_hasCompactSupport hac.mul_right

