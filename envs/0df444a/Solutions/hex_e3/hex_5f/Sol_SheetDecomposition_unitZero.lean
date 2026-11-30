-- Prove2me | solution 1 for SheetDecomposition.unitZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:03.780169+00:00
-- url     : https://prove2.me/submissions/b2aee85e-5d76-4df7-a6e8-20886c6d3305

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_c4.hex_a9.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushUnit
import Theorems.hex_7d.hex_8c.Thm_SheetDecomposition_UnitZ_exists_rel
import Theorems.hex_c6.hex_2b.Thm_SheetDecomposition_UnitZ_divCycle_le
import Theorems.hex_dd.hex_06.Thm_SheetDecomposition_UnitZ_exists_section
import Theorems.hex_e5.hex_ad.Thm_SheetDecomposition_UnitZ_vdeg_chart
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_19.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_full_8d5f762e8d7e
import Theorems.hex_d3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_full_ac03394930d4
import Theorems.hex_a9.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_full_b68354a103bc
import Theorems.hex_58.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_full_6e6f900afb9f
import Theorems.hex_ae.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_full_3e83791d07cb
import Theorems.hex_88.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_full_1ae94674fa8c
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_full_b71e103d3043
import Theorems.hex_56.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_full_2dd95aaf6200
import Theorems.hex_3c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_full_86bdbec1ad71
import Theorems.hex_8c.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_full_0f663b3745c8
import Theorems.hex_36.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_full_5a5c38a32bde
import Theorems.hex_3a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_full_0f2f0f58e172
import Theorems.hex_6f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_full_5ed47ff014e6
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_17.hex_08.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_full_6df51af375e0
import Theorems.hex_b1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_full_445a4fc5d4ad
import Theorems.hex_17.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_full_f0ce13bb1efa
import Theorems.hex_4e.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_full_8f84846f6911
import Theorems.hex_e5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_full_6a25c94c4fbb
import Theorems.hex_c3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_full_d8fe33f0d33f
import Theorems.hex_1e.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_full_9a265befc0bd
import Theorems.hex_be.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_full_8a29ddac6ae8
import Theorems.hex_f2.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_full_ddb66bf62e3b
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_full_43857f204b40
import Theorems.hex_bd.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaContracted_full_172c369c81be
import Theorems.hex_15.hex_89.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_full_0a5670f550c6
import Theorems.hex_83.hex_15.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_full_6877e7527e38
import Theorems.hex_12.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_full_0c9654587864
import Theorems.hex_0b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_full_d903e62f16ff
import Theorems.hex_6e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_full_96f7f7138ed3
import Theorems.hex_65.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_full_2a21a1de630e
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_bc.hex_15.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_pointConeMap_of_homog_d558e640ba56
import Theorems.hex_5b.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_le_and_isRelevant_of_divCycle_ne_zero_6b368bc3dee6
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
noncomputable section
namespace SheetDecomposition
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
namespace UnitZ
section Div
variable {k : Type} [Field k] {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
end Div
section Rep
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ b, Fintype (ι b)]
end Rep
end UnitZ
private theorem zpow_mem_valuationSubring_of_unit {L : Type} [Field L] (V : ValuationSubring L) (x : L) (h1 : x ∈ V)
    (h2 : x⁻¹ ∈ V) (z : ℤ) : x ^ z ∈ V := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_coe, zpow_natCast]
    exact V.pow_mem h1 n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact V.pow_mem h2 _
end SheetDecomposition
end
end

set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
set_option maxHeartbeats 400000
open UnitZ
namespace SheetDecomposition
theorem _root_.solution : PtDim → UnitZero := by
  intro hpt k _ Ω _ _ K _ ι _ y n a b hy htop hval
  classical
  obtain ⟨hMP, hrel, -⟩ := hpt k Ω K ι y (n + 1) hy
  obtain ⟨ρ, hρ, hv⟩ := hval
  obtain ⟨bf, bg, f, g, hf, hg, hgne, hfg, hb⟩ := exists_section y hy.1 htop b ρ
  have hfne : aeval y f ≠ 0 := by
    rw [← hfg]
    exact mul_ne_zero hρ hgne
  set P := pointIdeal k y with hPdef
  have hP : P.IsPrime := hMP.isPrime
  let L := FractionRing (MvPolynomial K Ω)
  let T : K → L := fun j => algebraMap (MvPolynomial K Ω) L (X j)
  let ψ : Ω →+* L := (algebraMap (MvPolynomial K Ω) L).comp C
  let φ : MRing ι k →+* L := (algebraMap (MvPolynomial K Ω) L).comp (pointConeMap k y).toRingHom
  have hinj := IsFractionRing.injective (MvPolynomial K Ω) L
  have hφ0 : ∀ s, φ s = 0 ↔ s ∈ P := by
    intro s
    rw [hPdef, pointIdeal, RingHom.mem_ker]
    change algebraMap (MvPolynomial K Ω) L (pointConeMap k y s) = 0 ↔ _
    exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  have hφeq : ∀ s t, φ s = φ t → s - t ∈ P := fun s t h =>
    (hφ0 _).1 (by rw [map_sub, h, sub_self])
  have hψ : ∀ z, ψ z = 0 ↔ z = 0 := fun z =>
    map_eq_zero_iff ψ (hinj.comp (MvPolynomial.C_injective _ _))
  have hT : ∀ j, T j ≠ 0 := fun j h => MvPolynomial.X_ne_zero j (hinj (h.trans (map_zero _).symm))
  have hφhom : ∀ (h : MRing ι k) (d : K → ℕ), IsMultiHomog h d →
      φ h = ψ (aeval y h) * ∏ j, T j ^ d j := by
    intro h d hh
    change algebraMap (MvPolynomial K Ω) L (pointConeMap k y h) = _
    rw [GenericProjClosureDivisor.pointConeMap_of_homog y hh, map_mul, map_prod]
    simp only [map_pow]
    rfl
  have hφX : ∀ p : (Σ j, ι j), φ (X p) = ψ (y p) * T p.1 := by
    intro p
    change algebraMap (MvPolynomial K Ω) L (pointConeMap k y (X p)) =
      algebraMap (MvPolynomial K Ω) L (C (y p)) * algebraMap (MvPolynomial K Ω) L (X p.1)
    rw [← map_mul]
    congr 1
    simp [pointConeMap]
  have hφne : ∀ (h : MRing ι k) (d : K → ℕ), IsMultiHomog h d → aeval y h ≠ 0 → h ∉ P := by
    intro h d hh hne hP'
    have h0 := (hφ0 h).2 hP'
    rw [hφhom h d hh] at h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact hne ((hψ _).1 h1)
    · exact (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hT j)) h1
  have hfP := hφne f bf hf hfne
  have hgP := hφne g bg hg hgne
  have hcut := GroundTheory.Heights₂.Heights.FieldNumbers.CutRational.full k K ι P hMP n hrel bf bg f g hf hg
    hfP hgP a
  have hunit : ∀ (W : Ideal (MRing ι k)) [W.IsPrime], P ≤ W → IsRelevant W →
      ∀ V : ValuationSubring L, (∀ s, φ s ∈ V) → (∀ s, s ∉ W → (φ s)⁻¹ ∈ V) →
        φ f / φ g ∈ V ∧ φ g / φ f ∈ V := by
    intro W _ hPW hWr V hVS hVinv
    have hWr' : ∀ j, ∃ i, (X ⟨j, i⟩ : MRing ι k) ∉ W := hWr
    choose c hc using hWr'
    have hk : ∀ s, s ∉ W → φ s ≠ 0 := fun s hs h0 => hs (hPW ((hφ0 s).1 h0))
    have hyc : ∀ j, y ⟨j, c j⟩ ≠ 0 := fun j h0 =>
      hk _ (hc j) (by rw [hφX, h0, map_zero, zero_mul])
    let O := V.comap ψ
    have hdiv : ∀ j i, y ⟨j, i⟩ / y ⟨j, c j⟩ ∈ O := by
      intro j i
      change ψ (y ⟨j, i⟩ / y ⟨j, c j⟩) ∈ V
      have e : ψ (y ⟨j, i⟩ / y ⟨j, c j⟩) = φ (X ⟨j, i⟩) * (φ (X ⟨j, c j⟩))⁻¹ := by
        rw [hφX, hφX, map_div₀, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (hT j), mul_one,
          div_eq_mul_inv]
      rw [e]
      exact mul_mem (hVS _) (hVinv _ (hc j))
    have hkO : ∀ x : k, algebraMap k Ω x ∈ O := by
      intro x
      change ψ (algebraMap k Ω x) ∈ V
      have e : ψ (algebraMap k Ω x) = φ (C x) := by
        change algebraMap (MvPolynomial K Ω) L (C (algebraMap k Ω x)) =
          algebraMap (MvPolynomial K Ω) L (pointConeMap k y (C x))
        congr 1
        simp [pointConeMap, MvPolynomial.algebraMap_eq]
      rw [e]
      exact hVS _
    have hv' := hv O hkO
    have h0 : vdeg O y 0 = 1 := by simp [vdeg]
    rw [vdeg_chart O y c hyc hdiv b, h0, mul_one] at hv'
    set Y := ∏ j, y ⟨j, c j⟩ ^ b j with hYdef
    have hY : Y ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hyc j)
    have hw1 : O.valuation (ρ / Y) = 1 := by
      rw [map_div₀, ← hv']
      exact div_self ((Valuation.ne_zero_iff _).2 hY)
    have hwO : ψ (ρ / Y) ∈ V := (O.valuation_le_one_iff _).1 hw1.le
    have hwO' : ψ ((ρ / Y)⁻¹) ∈ V :=
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hw1, inv_one])
    have he1 : ∀ j, φ (X ⟨j, c j⟩) ∈ V := fun j => hVS _
    have he2 : ∀ j, (φ (X ⟨j, c j⟩))⁻¹ ∈ V := fun j => hVinv _ (hc j)
    have hb' : ∀ j, b j = (bf j : ℤ) - bg j := fun j => (congrFun hb j).symm
    have hA : ∏ j, T j ^ b j = (∏ j, T j ^ bf j) / ∏ j, T j ^ bg j := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hb', zpow_sub₀ (hT j), zpow_natCast, zpow_natCast]
    have hYψ : ∏ j, ψ (y ⟨j, c j⟩) ^ b j = ψ Y := by
      rw [hYdef, map_prod]
      simp [map_zpow₀]
    have hψY : ψ Y ≠ 0 := fun h0 => hY ((hψ _).1 h0)
    have hψg : ψ (aeval y g) ≠ 0 := fun h0 => hgne ((hψ _).1 h0)
    have hR : ∏ j, φ (X ⟨j, c j⟩) ^ b j = ψ Y * ((∏ j, T j ^ bf j) / ∏ j, T j ^ bg j) := by
      rw [← hA, ← hYψ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hφX, mul_zpow]
    have hprod : φ f / φ g = ψ (ρ / Y) * ∏ j, φ (X ⟨j, c j⟩) ^ b j := by
      rw [hR, hφhom f bf hf, hφhom g bg hg, ← hfg, map_mul, map_div₀]
      rw [mul_div_mul_comm, mul_div_cancel_right₀ _ hψg, ← mul_assoc, div_mul_cancel₀ _ hψY]
    have hprod' : φ g / φ f = ψ ((ρ / Y)⁻¹) * ∏ j, (φ (X ⟨j, c j⟩))⁻¹ ^ b j := by
      rw [← inv_div, hprod, mul_inv, map_inv₀, ← Finset.prod_inv_distrib]
      simp [inv_zpow]
    constructor
    · rw [hprod]
      exact mul_mem hwO (prod_mem fun j _ => zpow_mem_valuationSubring_of_unit V _ (he1 j) (he2 j) _)
    · rw [hprod']
      exact mul_mem hwO' (prod_mem fun j _ =>
        zpow_mem_valuationSubring_of_unit V _ (he2 j) (by rw [inv_inv]; exact he1 j) _)
  have hzero : ∀ W, divCycle P f W = divCycle P g W := by
    intro W
    by_cases hW : W.IsPrime ∧ P ≤ W ∧ IsRelevant W
    · obtain ⟨hWp, hPW, hWr⟩ := hW
      haveI := hWp
      have hk : ∀ s, s ∉ W → φ s ≠ 0 := fun s hs h0 => hs (hPW ((hφ0 s).1 h0))
      have hφf : φ f ≠ 0 := fun h0 => hfP ((hφ0 f).1 h0)
      have hφg : φ g ≠ 0 := fun h0 => hgP ((hφ0 g).1 h0)
      obtain ⟨N1, h1⟩ := exists_rel φ W hk f g hφg fun V hV1 hV2 =>
        (hunit W hPW hWr V hV1 hV2).1
      obtain ⟨N2, h2⟩ := exists_rel φ W hk g f hφf fun V hV1 hV2 =>
        (hunit W hPW hWr V hV1 hV2).2
      have l1 := divCycle_le P hP f g hfP hgP W hWp hPW N1 fun m => by
        obtain ⟨s, r, hs, e⟩ := h1 m
        exact ⟨s, r, hs, hφeq _ _ e⟩
      have l2 := divCycle_le P hP g f hgP hfP W hWp hPW N2 fun m => by
        obtain ⟨s, r, hs, e⟩ := h2 m
        exact ⟨s, r, hs, hφeq _ _ e⟩
      omega
    · have e1 : divCycle P f W = 0 := by
        by_contra hne
        exact hW (le_and_isRelevant_of_divCycle_ne_zero hne)
      have e2 : divCycle P g W = 0 := by
        by_contra hne
        exact hW (le_and_isRelevant_of_divCycle_ne_zero hne)
      rw [e1, e2]
  have hI : inum k y (Fin.snoc a b) = intNum k P (Fin.snoc a fun j => (bf j : ℤ) - bg j) := by
    rw [← hb]
    rfl
  rw [hI, hcut]
  unfold cycEval ratDiv
  simp [hzero]
end SheetDecomposition
