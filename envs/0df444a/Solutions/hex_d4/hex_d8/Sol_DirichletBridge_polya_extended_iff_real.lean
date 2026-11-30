-- Prove2me | solution 1 for DirichletBridge.polya_extended_iff_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:45:28.542103+00:00
-- url     : https://prove2.me/submissions/d9295e89-69e3-43d2-92bd-5a894af3eaef

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_27.hex_4f.Thm_dirichletEigenvalue_lt_top


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (j : ℕ) :
    (ENNReal.ofReal (4 * π * j) < volume Ω * dirichletEigenvalue Ω j) ↔
      (4 * π * j < (volume Ω).toReal * variationalEigenvalue Ω j) := by
  have hv := hbdd.measure_lt_top (μ := volume)
  have heig := dirichletEigenvalue_lt_top hopen hne j
  have heq : volume Ω * dirichletEigenvalue Ω j =
      ENNReal.ofReal ((volume Ω).toReal * variationalEigenvalue Ω j) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hv.ne, variationalEigenvalue, ENNReal.ofReal_toReal heig.ne]
  rw [heq]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)
end DirichletBridge
