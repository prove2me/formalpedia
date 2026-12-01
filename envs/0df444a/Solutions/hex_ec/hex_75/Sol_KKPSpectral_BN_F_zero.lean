-- Prove2me | solution 1 for KKPSpectral.BN.F_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:04.093551+00:00
-- url     : https://prove2.me/submissions/05c09341-c552-426b-80ad-3673235a5012

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution : F (A := (0 : Matrix n n ℝ)) isHermitian_zero = 0 := by
  have hz : (isHermitian_zero : (0 : Matrix n n ℝ).IsHermitian).eigenvalues₀ = 0 := by
    have h := (IsHermitian.eigenvalues_eq_zero_iff
        (A := (0 : Matrix n n ℝ)) isHermitian_zero).2 rfl
    funext i
    simpa [IsHermitian.eigenvalues] using
      congr_fun h ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) i)
  dsimp [F]
  split_ifs <;> simp [hz]
end BN
