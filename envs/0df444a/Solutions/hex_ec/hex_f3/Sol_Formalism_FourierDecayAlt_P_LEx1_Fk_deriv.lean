-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LEx1.Fk_deriv
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:18:57.508634+00:00
-- url     : https://prove2.me/submissions/3df09d21-5278-457b-a666-8d01992d5fa1

import Definitions.hex_cf.hex_73.Def_Formalism_HermitianCurvature_StatementLE
import Definitions.hex_37.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaEprimeFromSteps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LEx1
open Formalism.FourierDecayAlt.LE
open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P.LEx1
theorem _root_.solution (k : ℕ) (s : ℝ) : deriv (Fk k s) = fun t => -(k:ℝ) * Fk k s t + s * Fk (k+1) (s+1) t := by
  funext t
  have hp : 0 < 1 + Real.exp (-t) := by positivity
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(k:ℝ) * t)) (Real.exp (-(k:ℝ) * t) * (-(k:ℝ) * 1)) t :=
    ((hasDerivAt_id t).const_mul (-(k:ℝ))).exp
  have h2 : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (Real.exp (-t) * (-1)) t :=
    ((hasDerivAt_id t).neg.exp).const_add 1
  have h3 := h2.rpow_const (p := -s) (Or.inl hp.ne')
  have h4 := h1.mul h3
  have h5 : deriv (Fk k s) t = _ := h4.deriv
  rw [h5]
  unfold Fk
  have e1 : Real.exp (-((k+1 : ℕ):ℝ) * t) = Real.exp (-(k:ℝ) * t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have e2 : -s - 1 = -(s+1) := by ring
  rw [e1, e2]; ring
end Formalism.FourierDecayAlt.P.LEx1
