-- Prove2me | solution 1 for GlobalTheory.ScalarPoin.det_ratio_pow_mul_borel_eq_weight_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:27:45.641675+00:00
-- url     : https://prove2.me/submissions/10c12fce-e21f-4d27-8426-81b573615939

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_ed.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarPoincareDetRatioPowerRmulBorel
import Theorems.hex_9c.hex_f9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_tl_bor___36e688b9c17f
import Theorems.hex_26.hex_e4.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_toBlocks___mul_2640c3b66a1c
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_f0.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_eT_inr
import Theorems.hex_51.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_bdiag_ne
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
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
open GlobalTheory GlobalTheory.ScalarPoin
noncomputable section
namespace GlobalTheory.ScalarPoin
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
    (k : ℕ) (b : Frame X.Ψ r) (hb : b ∈ Bor X.Ψ r) (τ : X.Ψ) (M : Matrix (Fin (r - X.p0) ⊕ Fin X.p0) (Fin (r - X.p0) ⊕ Fin X.p0) ℂ) :
    ((M * KU.tl X (mat b τ)).det / (M * KU.tl X (mat b τ)).toBlocks₂₂.det ^ 2) ^ k =
      (∏ i, b τ i i ^ laS X k τ i) * (M.det / M.toBlocks₂₂.det ^ 2) ^ k := by
  set T := KU.tl X (mat b τ) with hT
  have h22 : (M * T).toBlocks₂₂ = M.toBlocks₂₂ * T.toBlocks₂₂ := by
    rw [KU.toBlocks₂₂_mul, KU.tl_bor₁₂ X hb τ, Matrix.mul_zero, zero_add]
  set D1 : ℂ := ∏ j : Fin (r - X.p0), b τ (KU.eT X (Sum.inl j)) (KU.eT X (Sum.inl j)) with hD1
  set D2 : ℂ := ∏ i : Fin X.p0, b τ (KU.eT X (Sum.inr i)) (KU.eT X (Sum.inr i)) with hD2
  have hD2ne : D2 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => FrameDegreeData.bdiag_ne X hb τ _
  have hdetT : T.det = D1 * D2 := by
    have ht : (mat b τ).BlockTriangular id := fun i j hij => (hb τ).2 i j hij
    rw [hT, KU.tl, Matrix.det_submatrix_equiv_self, Matrix.det_of_upperTriangular ht,
      ← Fintype.prod_equiv (KU.eT X) (fun s => mat b τ (KU.eT X s) (KU.eT X s)) _ (fun _ => rfl),
      Fintype.prod_sum_type]
    rfl
  have hdetT22 : T.toBlocks₂₂.det = D2 := by
    have ht : T.toBlocks₂₂.BlockTriangular id := by
      intro i j hij
      simp only [hT, KU.tl, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, KU.eT_inr]
      exact (hb τ).2 _ _ (show (Fin.castLE X.p0_le j : ℕ) < Fin.castLE X.p0_le i from hij)
    rw [Matrix.det_of_upperTriangular ht]
    rfl
  have hchar : (∏ i, b τ i i ^ laS X k τ i) = D1 ^ k * (D2 ^ k)⁻¹ := by
    rw [← Fintype.prod_equiv (KU.eT X) (fun s => b τ (KU.eT X s) (KU.eT X s) ^ laS X k τ (KU.eT X s)) _
      (fun _ => rfl), Fintype.prod_sum_type, hD1, hD2, ← Finset.prod_pow, ← Finset.prod_pow,
      ← Finset.prod_inv_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      have : X.p0 ≤ (KU.eT X (Sum.inl j) : ℕ) := by simp [KU.eT]
      simp [laS, this]
    · refine Finset.prod_congr rfl fun i _ => ?_
      have : ¬ X.p0 ≤ (KU.eT X (Sum.inr i) : ℕ) := by simp [KU.eT]
      simp [laS, this, zpow_neg]
  rw [Matrix.det_mul, h22, Matrix.det_mul, hdetT, hdetT22, hchar, ← inv_pow, ← mul_pow, ← mul_pow]
  congr 1
  have hc : D2 * (D2 ^ 2)⁻¹ = D2⁻¹ := by
    rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hD2ne, one_mul]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_inv]
  calc M.det * (D1 * D2) * ((M.toBlocks₂₂.det ^ 2)⁻¹ * (D2 ^ 2)⁻¹)
      = D1 * (D2 * (D2 ^ 2)⁻¹) * (M.det * (M.toBlocks₂₂.det ^ 2)⁻¹) := by ring
    _ = _ := by rw [hc]
end GlobalTheory.ScalarPoin
