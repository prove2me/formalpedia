-- Prove2me | solution 1 for UpperTheory.V.KT.gramlow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:37:32.094966+00:00
-- url     : https://prove2.me/submissions/9c8cf834-addf-4e15-a416-7000fff85c6e

import Mathlib
import Definitions.hex_df.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_HmkFactor
import Definitions.hex_21.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Gramlow
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_ff.Thm_PIW_AdelClassFin_hmk_box
import Theorems.hex_b4.hex_1e.Thm_PIW_AdelClassFin_hmk_factor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open Matrix
open scoped ComplexOrder
private theorem UpperTheory.V.KT.gramlow_fin (N : ℕ) (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.PosDef)
    (h : ∀ c : Fin N → ℤ, c ≠ 0 → 1 ≤ (fun i => (c i : ℝ)) ⬝ᵥ (G *ᵥ fun i => (c i : ℝ))) :
    1 ≤ (4 * (N : ℝ)) ^ N * G.det := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨B, rfl⟩ := PIW.AdelClassFin.hmk_factor G hG
  have hdetG : (Bᵀ * B).det = B.det ^ 2 := by rw [det_mul, det_transpose, sq]
  have hpos : 0 < (Bᵀ * B).det := hG.det_pos
  have hB : B.det ≠ 0 := by
    intro h0
    rw [hdetG, h0] at hpos
    simp at hpos
  obtain ⟨c, hc, hbox⟩ := PIW.AdelClassFin.hmk_box hN B hB
  set t := |B.det| ^ (1 / (N : ℝ)) with ht
  set y := B *ᵥ fun j => (c j : ℝ) with hy
  have hq : (fun i => (c i : ℝ)) ⬝ᵥ ((Bᵀ * B) *ᵥ fun i => (c i : ℝ)) = y ⬝ᵥ y := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hsum : y ⬝ᵥ y ≤ 4 * N * t ^ 2 := by
    have hi : ∀ i, y i * y i ≤ (2 * t) ^ 2 := by
      intro i
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbox i) 2
    calc y ⬝ᵥ y = ∑ i, y i * y i := rfl
      _ ≤ ∑ _i : Fin N, (2 * t) ^ 2 := Finset.sum_le_sum fun i _ => hi i
      _ = 4 * N * t ^ 2 := by
        simp
        ring
  have h1 : 1 ≤ 4 * N * t ^ 2 := (h c hc).trans (hq.le.trans hsum)
  have htN : t ^ N = |B.det| := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div,
      inv_mul_cancel₀ (by exact_mod_cast hN.ne'), Real.rpow_one]
  calc (1 : ℝ) = 1 ^ N := (one_pow N).symm
    _ ≤ (4 * N * t ^ 2) ^ N := pow_le_pow_left₀ zero_le_one h1 N
    _ = (4 * N) ^ N * (Bᵀ * B).det := by
      rw [mul_pow, ← pow_mul, mul_comm 2 N, pow_mul, htN, sq_abs, hdetG]
end

set_option autoImplicit false
open Matrix
open scoped ComplexOrder
namespace UpperTheory.V.KT
theorem _root_.solution :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ), G.PosDef →
    (∀ c : ι → ℤ, c ≠ 0 → 1 ≤ (fun i => (c i : ℝ)) ⬝ᵥ (G *ᵥ fun i => (c i : ℝ))) →
    1 ≤ (4 * (Fintype.card ι : ℝ)) ^ Fintype.card ι * G.det := by
  intro ι _ _ G hG h
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hG' : (G.submatrix e.symm e.symm).PosDef := hG.submatrix e.symm.injective
  rw [← det_submatrix_equiv_self e.symm G]
  refine UpperTheory.V.KT.gramlow_fin _ _ hG' ?_
  intro c hc
  have hc' : c ∘ e ≠ 0 := by
    intro h0
    apply hc
    funext i
    simpa using congrFun h0 (e.symm i)
  have key := h (c ∘ e) hc'
  rw [submatrix_mulVec_equiv, Equiv.symm_symm, dotProduct_comp_equiv_symm]
  exact key
end UpperTheory.V.KT
