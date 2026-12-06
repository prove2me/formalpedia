-- Prove2me | solution 1 for GlobalTheory.NoFixOne.ext_kc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:42:34.393111+00:00
-- url     : https://prove2.me/submissions/e593ab02-a45b-48f3-902d-21395ef532b0

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
import Theorems.hex_4c.hex_ad.Thm_GlobalTheory_NoFixOne_kc_conj
import Theorems.hex_ab.hex_fc.Thm_GlobalTheory_NoFixOne_upq_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
theorem solution {P Q R S : ℕ} (c : ℂ) (f : Pol P Q R S)
    (h : ∀ Y : Mat P Q, IsKC Y → Y ∈ upq P Q → fockAct1 P Q R S Y f + (c * Y.trace) • f = 0)
    (Y : Mat P Q) (hY : IsKC Y) : fockAct1 P Q R S Y f + (c * Y.trace) • f = 0 := by
  set A : Mat P Q := (1/2 : ℂ) • (Y - Yᴴ) with hAdef
  set B : Mat P Q := (1/(2*Complex.I)) • (Y + Yᴴ) with hBdef
  have hYAB : Y = A + Complex.I • B := by
    rw [hAdef, hBdef, smul_smul]
    have : Complex.I * (1 / (2 * Complex.I)) = 1/2 := by field_simp
    rw [this, ← smul_add]; ext a b; simp; ring
  have hcY := kc_conj Y hY
  have sw : ∀ a b : Ix P Q, ¬ sameBlock a b → ¬ sameBlock b a := by
    intro a b; rcases a with a | a <;> rcases b with b | b <;> simp [sameBlock]
  have hA1 : IsKC A := by intro a b hab; simp [hAdef, hY a b hab, hY b a (sw a b hab)]
  have hB1 : IsKC B := by intro a b hab; simp [hBdef, hY a b hab, hY b a (sw a b hab)]
  have hA2 : Aᴴ = -A := by
    rw [hAdef, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    ext a b; simp; ring
  have hB2 : Bᴴ = -B := by
    rw [hBdef, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    have : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
      simp [Complex.ext_iff, div_eq_mul_inv]
    rw [this]; ext a b; simp; ring
  have hA := h A hA1 (upq_of A hA1 hA2)
  have hB := h B hB1 (upq_of B hB1 hB2)
  clear_value A B
  clear hAdef hBdef
  rw [hYAB, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Matrix.trace_add, Matrix.trace_smul]
  calc _ = (fockAct1 P Q R S A f + (c * A.trace) • f) + Complex.I • (fockAct1 P Q R S B f + (c * B.trace) • f) := by
          simp only [smul_eq_mul]; module
    _ = 0 := by rw [hA, hB, smul_zero, add_zero]
