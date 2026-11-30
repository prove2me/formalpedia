-- Prove2me | solution 1 for GlobalTheory.LowestBound.norm_minorProd_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:01:30.18085+00:00
-- url     : https://prove2.me/submissions/1043e967-302b-4aea-a904-b24d15d6c822

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LowestWeightFunctionMulEq
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsOrthonormalOfLinearIndependent
import Definitions.hex_71.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExtendByZeroAntitoneOffBreak
import Theorems.hex_03.hex_a8.Thm_GlobalTheory_LowestBound_norm_lminor_le
import Theorems.hex_86.hex_b2.Thm_GlobalTheory_LowestBound_norm_det_eq_one
import Theorems.hex_d0.hex_22.Thm_GlobalTheory_LowestBound_extendByZero_antitone_off_break
import Theorems.hex_21.hex_b8.Thm_GlobalTheory_FramePotential_one_le_norm_lminor_sq
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.LowestBound
namespace GlobalTheory.LowestBound
theorem _root_.solution {r p : ℕ} (h : p ≤ r) (la : Fin r → ℤ) (n : ℕ)
    (h1 : ∀ i j : Fin r, i ≤ j → (j : ℕ) < p → la j ≤ la i)
    (h2 : ∀ i j : Fin r, p ≤ (i : ℕ) → i ≤ j → la j ≤ la i)
    (h3 : ∀ i j : Fin r, (i : ℕ) < p → p ≤ (j : ℕ) → la i + n ≤ la j)
    (Y : Matrix (Fin r) (Fin r) ℂ)
    (hY : Yᵀ * (Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) * Y.map (starRingEnd ℂ) =
      Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) :
    ‖minorProd la Y‖ * ‖lminor Y ⟨p, Nat.lt_succ_of_le h⟩‖ ^ n ≤ 1 := by
  set δ := ‖lminor Y ⟨p, Nat.lt_succ_of_le h⟩‖ with hδ
  have hδ1 : 1 ≤ δ := by
    have := FramePotential.one_le_norm_lminor_sq h Y hY
    nlinarith [norm_nonneg (lminor Y ⟨p, Nat.lt_succ_of_le h⟩)]
  have hδ0 : 0 < δ := by linarith
  have hlast : ∀ k : Fin (r + 1), (k : ℕ) = r → ‖lminor Y k‖ = 1 := by
    intro k hk
    obtain rfl : k = Fin.last r := Fin.ext hk
    rw [← norm_det_eq_one Y hY]
    rfl
  set M : ℕ → ℤ := fun k => ext0 la (min k (r - 1)) with hM
  have hb : ‖minorProd la Y‖ ≤ δ ^ (M 0 - M r) := by
    have hz : ∀ s : Finset ℕ, ∀ g : ℕ → ℤ, δ ^ (∑ k ∈ s, g k) = ∏ k ∈ s, δ ^ g k := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hδ0.ne', ih]
    rw [← Finset.sum_range_sub' M r, hz, Finset.prod_range, minorProd, norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_
    have hk := k.isLt
    rw [norm_zpow]
    by_cases hk' : (k : ℕ) + 1 = r
    · rw [hlast _ hk', _root_.one_zpow]
      simp only [hM]
      rw [show min ((k : ℕ) + 1) (r - 1) = min (k : ℕ) (r - 1) by omega, sub_self, zpow_zero]
    simp only [hM]
    rw [show min ((k : ℕ) + 1) (r - 1) = k + 1 by omega, show min (k : ℕ) (r - 1) = k by omega]
    by_cases hp : (k : ℕ) + 1 = p
    · have : k.succ = ⟨p, Nat.lt_succ_of_le h⟩ := Fin.ext hp
      rw [this]
    · exact zpow_le_zpow_left₀ (extendByZero_antitone_off_break la h1 h2 (by omega) hp) (norm_nonneg _)
        (norm_lminor_le h Y hY _)
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [← zpow_natCast, ← zpow_add₀ hδ0.ne']
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have : δ = 1 := by simp [hδ, lminor]
    simp [this]
  rcases h.eq_or_lt with rfl | hpr
  · have : δ = 1 := hlast _ rfl
    simp [this]
  refine zpow_le_one_of_nonpos₀ hδ1 ?_
  have := h3 ⟨0, by omega⟩ ⟨r - 1, by omega⟩ hp (by simp only; omega)
  have e1 : M 0 = la ⟨0, by omega⟩ := by simp [hM, ext0, show 0 < r by omega]
  have e2 : M r = la (⟨r - 1, by omega⟩ : Fin r) := by simp [hM, ext0, show r - 1 < r by omega]
  omega
end GlobalTheory.LowestBound
