-- Prove2me | solution 1 for LateralTheory.DivDb.MatrixUnitConstruction.partner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:54:55.041699+00:00
-- url     : https://prove2.me/submissions/fb6bbec2-3ae9-4882-9420-f3e99e19f546

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_25.hex_40.Def_Development_EtaleCohomology_DivisorCycles_MatUnitsOf
import Theorems.hex_36.hex_e4.Thm_LateralTheory_DivDb_MatrixUnitConstruction_idem
import Theorems.hex_d7.hex_37.Thm_LateralTheory_DivDb_MatrixUnitConstruction_idemL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.MatrixUnitConstruction
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {A : Subalgebra C (Mat C N)} {p : Fin n → Mat C N}
namespace LateralTheory.DivDb.MatrixUnitConstruction
theorem _root_.solution (hp : Sys p) (hc : Corner A p) (hA : NoNil A) {i j : Fin n} {Y : Mat C N}
    (hYA : Y ∈ A) (hYl : p i * Y = Y) (hYr : Y * p j = Y) (hY0 : Y ≠ 0) :
    ∃ w, Pr A p i j Y w := by
  obtain ⟨b, hb, hnil⟩ : ∃ b ∈ A, ¬ IsNilpotent (b * Y) := by
    by_contra h
    push Not at h
    exact hY0 (hA Y hYA h)
  have hwA : p j * b * p i ∈ A := A.mul_mem (A.mul_mem (hc.1 j) hb) (hc.1 i)
  obtain ⟨c, hc1⟩ := hc.2 (Y * b) (A.mul_mem hYA hb) i
  obtain ⟨d, hd1⟩ := hc.2 (b * Y) (A.mul_mem hb hYA) j
  have hYw : Y * (p j * b * p i) = c • p i := by
    rw [← hc1]
    calc Y * (p j * b * p i) = (Y * p j) * b * p i := by simp only [mul_assoc]
      _ = (p i * Y) * b * p i := by rw [hYr, hYl]
      _ = p i * (Y * b) * p i := by simp only [mul_assoc]
  have hwY : (p j * b * p i) * Y = d • p j := by
    rw [← hd1]
    calc p j * b * p i * Y = p j * b * (p i * Y) := by simp only [mul_assoc]
      _ = p j * b * (Y * p j) := by rw [hYl, hYr]
      _ = p j * (b * Y) * p j := by simp only [mul_assoc]
  have e1 : Y * (p j * b * p i) * Y = c • Y := by rw [hYw, smul_mul_assoc, hYl]
  have e2 : Y * (p j * b * p i) * Y = d • Y := by rw [mul_assoc, hwY, mul_smul_comm, hYr]
  have hcd : c = d := by
    by_contra h
    have h3 : (c - d) • Y = 0 := by rw [sub_smul, ← e1, ← e2, sub_self]
    exact hY0 ((smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h))
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hnil
    refine ⟨2, ?_⟩
    have h0 : Y * b * Y = 0 := by
      have : Y * b * Y = Y * (p j * b * p i) * Y := by
        rw [show Y * (p j * b * p i) * Y = (Y * p j) * b * (p i * Y) by simp only [mul_assoc], hYr, hYl]
      rw [this, e1, zero_smul]
    rw [pow_two, show b * Y * (b * Y) = b * (Y * b * Y) by simp only [mul_assoc], h0, mul_zero]
  refine ⟨c⁻¹ • (p j * b * p i), hYA, A.smul_mem hwA _, ?_, ?_, ?_, ?_⟩
  · rw [hYl, hYr]
  · rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [mul_assoc, idem hp i, idemL hp j]
  · rw [mul_smul_comm, hYw, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · rw [smul_mul_assoc, hwY, ← hcd, smul_smul, inv_mul_cancel₀ hc0, one_smul]
end LateralTheory.DivDb.MatrixUnitConstruction
