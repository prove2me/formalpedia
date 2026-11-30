-- Prove2me | solution 1 for Gleason.ofReal_re_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:47:39.150971+00:00
-- url     : https://prove2.me/submissions/e2ecff31-7599-4843-adf1-d05e808ea30b

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    (((A.trace).re : ℝ) : ℂ) = A.trace := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, hA.eq]
end Gleason
