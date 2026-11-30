-- Prove2me | solution 1 for Auto.disjoint_Eband
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:23:35.15047+00:00
-- url     : https://prove2.me/submissions/ea79f735-d05d-4f84-8eab-d7236f74ae8f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution {D : ℝ} (hD : 0 < D) {s s' : ℕ} (h : s + 4 ≤ s') :
    Disjoint (Eband D s) (Eband D s') := by
  rw [Set.disjoint_left]
  rintro ξ ⟨-, hub⟩ ⟨hlb, -⟩
  have hmono : (4:ℝ) ^ (s + 4) ≤ 4 ^ s' := by
    exact pow_le_pow_right₀ (by norm_num) h
  have hexp : (4:ℝ) ^ (s + 4) = 256 * 4 ^ s := by
    rw [pow_add]
    ring
  rw [hexp] at hmono
  have hpos : (0:ℝ) < D ^ 2 * 4 ^ s := by positivity
  have hcoef : (0:ℝ) ≤ 1 / 8 * D ^ 2 := by positivity
  have hstep := mul_le_mul_of_nonneg_left hmono hcoef
  nlinarith [hstep, hub, hlb, hpos]
end Auto
