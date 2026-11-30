-- Prove2me | solution 1 for Auto.det3_conePt_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:32:00.017673+00:00
-- url     : https://prove2.me/submissions/30f8a5ac-1b10-4e34-bd6d-e8a232e0e117

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_ab.hex_89.Thm_Auto_det3_conePt
public import Theorems.hex_96.hex_ca.Thm_Auto_D3_lower_bound

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution {h r₁ r₂ r₃ t₁ t₂ t₃ ε₁ ε₂ ε₃ : ℝ} (hh : 0 < h)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (h12 : 2 * h ≤ t₂ - t₁) (h23 : 2 * h ≤ t₃ - t₂)
    (he₁ : |ε₁| ≤ h ^ 2) (he₂ : |ε₂| ≤ h ^ 2) (he₃ : |ε₃| ≤ h ^ 2) :
    0 < det3 (conePt r₁ t₁ ε₁) (conePt r₂ t₂ ε₂) (conePt r₃ t₃ ε₃) := by
  rw [det3_conePt]
  have hD := D3_lower_bound hh h12 h23 he₁ he₂ he₃
  have ht : 0 < t₃ - t₁ := by linarith
  have hpos : 0 < 2 * h ^ 2 * (t₃ - t₁) := by positivity
  have : 0 < D3 t₁ t₂ t₃ ε₁ ε₂ ε₃ := lt_of_lt_of_le hpos hD
  positivity
end Auto
