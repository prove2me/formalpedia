-- Prove2me | solution 1 for KKPSpectral.P2M_BN_eigs__antitone_2cd9c935d584
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:49:34.98659+00:00
-- url     : https://prove2.me/submissions/92d9e9fd-90fd-48c5-afbe-7d8f993203c9

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution (hA : A.IsHermitian) : Antitone (eigs₀ hA) :=
  hA.eigenvalues₀_antitone
end BN
