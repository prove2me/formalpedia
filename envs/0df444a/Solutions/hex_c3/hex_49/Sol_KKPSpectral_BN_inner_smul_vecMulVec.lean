-- Prove2me | solution 1 for KKPSpectral.BN.inner_smul_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:59:10.671428+00:00
-- url     : https://prove2.me/submissions/f3ad7f9a-5cf0-49cf-8fb1-74fefd3dc150

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
public import Theorems.hex_15.hex_c3.Thm_KKPSpectral_BN_inner_vecMulVec
public import Theorems.hex_44.hex_de.Thm_KKPSpectral_BN_inner_smul_right


set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (r : ℝ) (C : Matrix n n ℝ) (u : n → ℝ) :
    inner C (r • vecMulVec u u) = r * (u ⬝ᵥ C *ᵥ u) := by
  rw [inner_smul_right, inner_vecMulVec]
end BN
