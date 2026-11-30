-- Prove2me | solution 1 for GrothendieckBessel.besselGram_quadratic_eq_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:26:20.750957+00:00
-- url     : https://prove2.me/submissions/8dcc5745-8e52-4c59-a81d-4c41ea6e6312

import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
import Definitions.hex_a5.hex_a7.Def_Lean_Code_AbstractBessel
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last



set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate
open GrothendieckBessel
universe u
namespace GrothendieckBessel
theorem _root_.solution
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ℕ → H) (F : Finset ℕ) (c : ℕ → ℂ) :
    (F.sum (fun j => F.sum (fun k =>
      c j * star (c k) * besselGram x j k))).re =
      ‖F.sum (fun j => c j • x j)‖ ^ 2 := by
  classical
  have hcomplex :
      F.sum (fun j => F.sum (fun k =>
        c j * star (c k) * besselGram x j k)) =
        inner ℂ (F.sum (fun j => c j • x j))
          (F.sum (fun j => c j • x j)) := by
    simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm]
    simp [besselGram, mul_assoc, mul_comm, mul_left_comm]
  rw [hcomplex, inner_self_eq_norm_sq_to_K]
  norm_cast
end GrothendieckBessel
