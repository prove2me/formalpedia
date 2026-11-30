-- Prove2me | solution 1 for GlobalTheory.RealWeil.coef_qDecay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T20:28:29.851646+00:00
-- url     : https://prove2.me/submissions/aae6125e-8a69-429f-850c-3178b5ed5a1f

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixCoeffDecaySecondPart
import Theorems.hex_f1.hex_1b.Thm_GlobalTheory_RealWeil_CoefQDecay_norm_integral_eq
import Theorems.hex_40.hex_b1.Thm_GlobalTheory_RealWeil_CoefQDecay_fourier_bound
import Theorems.hex_f0.hex_93.Thm_GlobalTheory_RealWeil_CoefQDecay_one_add_pow_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.RealWeil
open scoped SchwartzMap
open scoped FourierTransform ContDiff RealInnerProductSpace Real
noncomputable section
namespace GlobalTheory.RealWeil
theorem _root_.solution : ∀ (n : ℕ) (g g' : Sch (Fin n)) (N : ℕ), ∃ C : ℝ,
    ∀ w : Fin n ⊕ Fin n → ℝ, ‖∫ x, rhoFun w ⇑g x * starRingEnd ℂ (g' x)‖ * (1 + ‖qPart w‖) ^ N ≤ C := by
  intro n g g' N
  open GlobalTheory.RealWeil.CoefQDecay in
  set T := ∑ j ∈ Finset.range (N + 1), ∫ x, derivBound g g' j x with hT
  refine ⟨2 ^ N * (T + 2 ^ N * T), fun w => ?_⟩
  rw [GlobalTheory.RealWeil.CoefQDecay.norm_integral_eq]
  set F := ‖𝓕 (GlobalTheory.RealWeil.CoefQDecay.prodTrans g g' (pPart w)) (-qPart w)‖ with hF
  have h0 := GlobalTheory.RealWeil.CoefQDecay.fourier_bound g g' (pPart w) (-qPart w) N 0 (Nat.zero_le _)
  have hN := GlobalTheory.RealWeil.CoefQDecay.fourier_bound g g' (pPart w) (-qPart w) N N le_rfl
  rw [norm_neg] at hN
  simp only [pow_zero, one_mul] at h0
  have hq := GlobalTheory.RealWeil.CoefQDecay.one_add_pow_le ‖qPart w‖ (norm_nonneg _) N
  have hF0 : 0 ≤ F := norm_nonneg _
  calc F * (1 + ‖qPart w‖) ^ N ≤ F * (2 ^ N * (1 + ‖qPart w‖ ^ N)) := by gcongr
    _ = 2 ^ N * (F + ‖qPart w‖ ^ N * F) := by ring
    _ ≤ 2 ^ N * (T + 2 ^ N * T) := by gcongr
end GlobalTheory.RealWeil
