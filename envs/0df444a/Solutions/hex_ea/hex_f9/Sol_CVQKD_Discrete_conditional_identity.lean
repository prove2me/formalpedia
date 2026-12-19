-- Prove2me | solution 1 for CVQKD.Discrete.conditional_identity
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:39:08.279081+00:00
-- url     : https://prove2.me/submissions/f72183d4-43ad-4c33-a886-e36ec603e456

import Definitions.hex_46.hex_f1.Def_CVQKD_Discrete_Correction_Residual
import Definitions.hex_e8.hex_2f.Def_CVQKD_Discrete_Correction_Shift
import Definitions.hex_47.hex_61.Def_CVQKD_Discrete_Correction_Slope

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem solution {a b u : ℝ} (h : 0 < 1-a*b*u)
    (hd : 0 < modeGap a b u) (c : ℝ) :
    let t := condRatio a b u
    1/(1-t) + c*t/(1-t)^2 =
      1 + (a*modeGap a b u+a*c*(1-a*b*u))*(1-u)/(modeGap a b u)^2 := by
  intro t
  have he : 1-t = modeGap a b u / (1-a*b*u) := by
    unfold t condRatio
    rw [eq_div_iff h.ne',sub_mul,div_mul_cancel₀ _ h.ne']
    unfold modeGap
    ring
  rw [he]
  unfold t condRatio
  field_simp
  unfold modeGap
  ring
