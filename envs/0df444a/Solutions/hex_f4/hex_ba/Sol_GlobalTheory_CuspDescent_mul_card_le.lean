-- Prove2me | solution 1 for GlobalTheory.CuspDescent.mul_card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:03:05.68631+00:00
-- url     : https://prove2.me/submissions/f4e8fb42-a393-4cde-9fff-2d71d7457ad6

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_02.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModerateGrowthOfFirstMinimumAndFlowBounds
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspDescent
variable {G : Type} [AddCommGroup G]
namespace GlobalTheory.CuspDescent
theorem _root_.solution (Q Q' : G → ℝ)
    (hsub : ∀ v w, Q (v - w) ≤ 2 * Q v + 2 * Q w) (hsm : ∀ (k : ℤ) v, Q (k • v) = (k : ℝ) ^ 2 * Q v)
    (hsub' : ∀ v w, Q' (v - w) ≤ 2 * Q' v + 2 * Q' w) (hsm' : ∀ (k : ℤ) v, Q' (k • v) = (k : ℝ) ^ 2 * Q' v)
    (δ : ℝ) (K : ℕ) (ξ : G) (h0 : 0 < Q ξ) (hξ : 16 * (K : ℝ) ^ 2 * Q ξ < δ)
    (hξ' : Q' ξ = 16 * (K : ℝ) ^ 2 * Q ξ) (hK : 0 < K)
    (hle : ∀ v, Q' v < δ → Q v ≤ Q' v) (hS : {v | Q v < δ}.Finite) :
    K * {v | Q' v < δ / 4}.ncard ≤ {v | Q v < δ}.ncard := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set a : ℝ := 16 * (K : ℝ) ^ 2 * Q ξ with ha
  have ha0 : 0 < a := by positivity
  have hδ : 0 < δ := ha0.trans hξ
  set y : ℝ := Real.sqrt (δ / a) with hy
  have hy2 : y ^ 2 = δ / a := Real.sq_sqrt (by positivity)
  have hy1 : 1 ≤ y := Real.one_le_sqrt.mpr ((one_le_div ha0).mpr hξ.le)
  set L : ℕ := ⌈y⌉₊ with hL
  have hL1 : y ≤ L := Nat.le_ceil y
  have hL2 : (L : ℝ) ≤ 2 * y := by
    have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    linarith
  have hA : δ ≤ (L : ℝ) ^ 2 * a := by
    have : y ^ 2 ≤ (L : ℝ) ^ 2 := by gcongr
    rw [hy2, div_le_iff₀ ha0] at this
    exact this
  have hB : (L : ℝ) ^ 2 * a ≤ 4 * δ := by
    have : (L : ℝ) ^ 2 ≤ (2 * y) ^ 2 := by gcongr
    rw [mul_pow, hy2] at this
    calc (L : ℝ) ^ 2 * a ≤ 2 ^ 2 * (δ / a) * a := by gcongr
      _ = 4 * δ := by field_simp; norm_num
  have hmap : ∀ p ∈ (Set.univ : Set (Fin K)) ×ˢ {v | Q' v < δ / 4},
      p.2 - (((p.1 : ℕ) : ℤ) * L) • ξ ∈ {v | Q v < δ} := by
    rintro ⟨j, v⟩ ⟨-, hv⟩
    have hv' : Q' v < δ / 4 := hv
    have h1 := hsub v ((((j : ℕ) : ℤ) * L) • ξ)
    have h2 := hle v (by linarith)
    rw [hsm] at h1
    have hj : ((j : ℕ) : ℝ) ≤ K := by exact_mod_cast j.2.le
    have h3 : ((((j : ℕ) : ℤ) * L : ℤ) : ℝ) ^ 2 * Q ξ ≤ δ / 4 := by
      push_cast
      calc (((j : ℕ) : ℝ) * L) ^ 2 * Q ξ ≤ ((K : ℝ) * L) ^ 2 * Q ξ := by gcongr
        _ = (L : ℝ) ^ 2 * a / 16 := by rw [ha]; ring
        _ ≤ δ / 4 := by linarith
    show Q _ < δ
    linarith
  have hinj : Set.InjOn (fun p : Fin K × G => p.2 - (((p.1 : ℕ) : ℤ) * L) • ξ)
      ((Set.univ : Set (Fin K)) ×ˢ {v | Q' v < δ / 4}) := by
    rintro ⟨j, v⟩ ⟨-, hv⟩ ⟨i, w⟩ ⟨-, hw⟩ h
    have hv' : Q' v < δ / 4 := hv
    have hw' : Q' w < δ / 4 := hw
    have h' : v - (((j : ℕ) : ℤ) * L) • ξ = w - (((i : ℕ) : ℤ) * L) • ξ := h
    have h1 : v - w = ((((j : ℕ) : ℤ) - (i : ℕ)) * L) • ξ := by
      rw [sub_mul, sub_smul]
      rw [sub_eq_sub_iff_sub_eq_sub] at h'
      exact h'
    have h2 := hsub' v w
    rw [h1, hsm', hξ'] at h2
    have hji : ((j : ℕ) : ℤ) - (i : ℕ) = 0 := by
      by_contra hne
      have h3 : (1 : ℤ) ≤ (((j : ℕ) : ℤ) - (i : ℕ)) ^ 2 := by
        have := sq_pos_of_ne_zero hne
        omega
      have h4 : (1 : ℝ) ≤ ((((j : ℕ) : ℤ) - (i : ℕ) : ℤ) : ℝ) ^ 2 := by exact_mod_cast h3
      rw [Int.cast_mul, mul_pow, Int.cast_natCast, mul_assoc] at h2
      have h5 : (L : ℝ) ^ 2 * a ≤ ((((j : ℕ) : ℤ) - (i : ℕ) : ℤ) : ℝ) ^ 2 * ((L : ℝ) ^ 2 * a) :=
        le_mul_of_one_le_left (by positivity) h4
      linarith
    rw [hji, zero_mul, zero_smul, sub_eq_zero] at h1
    have : j = i := Fin.ext (by omega)
    rw [this, h1]
  have := Set.ncard_le_ncard_of_injOn _ hmap hinj hS
  rwa [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
end GlobalTheory.CuspDescent
