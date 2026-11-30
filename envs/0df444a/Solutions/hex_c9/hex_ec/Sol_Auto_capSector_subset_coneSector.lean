-- Prove2me | solution 1 for Auto.capSector_subset_coneSector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:28:17.190208+00:00
-- url     : https://prove2.me/submissions/1d712abc-ff10-494b-a9b5-9a6740e04c55

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_13.hex_7f.Thm_Auto_Phi_eq_conePt

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap
namespace Auto
theorem _root_.solution {w : ℝ} (I : Set ℝ) :
    capSector w I ⊆ coneSector 1 w I := by
  rintro ξ ⟨r, t, u, hr1, hr2, ht, hu, rfl⟩
  have hrpos : (0:ℝ) < r := by linarith
  refine ⟨r, t, u / r, hr1, ht, ?_, Phi_eq_conePt r t u (ne_of_gt hrpos)⟩
  rw [abs_div, abs_of_pos hrpos, div_le_iff₀ hrpos]
  nlinarith [abs_nonneg u, hu, hr1]
end Auto
