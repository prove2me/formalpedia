-- Prove2me | solution 1 for GleasonFinite.trace_eq_re_of_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:54.055372+00:00
-- url     : https://prove2.me/submissions/50a54279-7095-4a59-b7a7-f088af2491f2

module
public import Definitions.hex_59.hex_be.Def_GleasonFinite_Defs
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_40.hex_83.Def_GleasonFinite_Bridge

set_option autoImplicit false
@[expose] public section
public section
open LeanEval.Analysis Module
open scoped ComplexOrder
open GleasonFinite
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]
namespace GleasonFinite
theorem _root_.solution {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : M.trace = (M.trace.re : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  change star M.trace = M.trace
  rw [← Matrix.trace_conjTranspose, hM.eq]
end GleasonFinite
