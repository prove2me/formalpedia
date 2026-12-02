-- Prove2me | solution 1 for DeGiorgi.smoothGradNorm_eq_zero_of_notMem_tsupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:42:08.26288+00:00
-- url     : https://prove2.me/submissions/4deb98b7-5f99-4bcd-894a-e0da697d8ed5

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x : E} (hx : x ∉ tsupport u) :
    smoothGradNorm u x = 0 := by
  rw [smoothGradNorm]
  have hfderiv_zero : fderiv ℝ u x = 0 :=
    fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := u) hx
  have hzero : (fun i : Fin d => (0 : ℝ)) = 0 := by
    ext i
    simp
  simp [hfderiv_zero, hzero]
end DeGiorgi
