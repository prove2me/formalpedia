-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.finrank_coneTangent_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:44.529127+00:00
-- url     : https://prove2.me/submissions/095b962d-64c3-40b6-9163-2e1032162242

import Mathlib
import Definitions.hex_85.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarLeviChartReg
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_b0.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRefChartDisc
import Definitions.hex_ce.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjHoloLocal
import Definitions.hex_eb.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjSmoothAlong
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_72.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PChartVelLift
import Definitions.hex_85.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PInjectiveHolomorphicInverse
import Definitions.hex_02.hex_30.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalOrbitChart
import Definitions.hex_98.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviChartRegularityStatementHolds
import Theorems.hex_be.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Giv_finrank_add_le_of_perp
import Theorems.hex_47.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Giv_sum_pderiv_smul_of_multiHomog
import Theorems.hex_3e.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Reg_card_le_finrank_jacSpanAt
import Theorems.hex_fe.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_PB_SmoothMan_card_le_finrank_jacSpanAt
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_d0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_3cad6f9af78e
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_c1.hex_df.Thm_ReciprocityTheory_AnForm_R_mem_conePts_iff_chartIdeal
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic
import Theorems.hex_9f.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_pC
import Theorems.hex_90.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_iff_conePts_pC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
  GroundTheory.Heights₂.Heights.NineStatements Filter Topology
open ReciprocityTheory.AnForm (levi levi_comp levi_add_smul levi_re_analytic levi_congr)
open ReciprocityTheory.AnForm.M (IsCompatChart)
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [inst : Algebra ℚ Ω] (y : (Σ k, ι k) → Ω) (n : ℕ) (hP : IsArithVar (mCoordIdeal y) (n + 1))
    (hsm : SmoothGenericFibreM y) (z : (Σ k, ι k) → ℂ) (hz : z ∈ mcPts (mCoordIdeal y))
    (T : Submodule ℂ ((Σ k, ι k) → ℂ))
    (hT : ∀ v ∈ T, IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal y) z v) :
    Module.finrank ℂ T ≤ n + Fintype.card K := by
  classical
  have : CharZero Ω := algebraRat.charZero Ω
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hPh : ReciprocityTheory.AnForm.R.IsMultiHomogIdeal (pC (mCoordIdeal y)) :=
    isMultiHomogIdeal_pC hP.2.1.2.1
  obtain ⟨p, hp, -⟩ := ReciprocityTheory.AnForm.R.exists_chart z hz.1
  have hy : ∀ k, y ⟨k, p k⟩ ≠ 0 := by
    intro k h0
    have hX : (X ⟨k, p k⟩ : MRing ι) ∈ mCoordIdeal y := by
      rw [mCoordIdeal, RingHom.mem_ker, mConeMap, aeval_X, h0]
      simp
    have h1 := hz.2 _ hX
    rw [map_X, eval_X] at h1
    exact hp k h1
  set w := ReciprocityTheory.AnForm.R.affCoord p z with hwdef
  set c : K → ℂ := fun k => (z ⟨k, p k⟩)⁻¹ with hcdef
  have hc : ∀ k, c k ≠ 0 := fun k => inv_ne_zero (hp k)
  have hwc : w = fun q => c q.1 * z q := by
    funext q
    simp [hwdef, hcdef, ReciprocityTheory.AnForm.R.affCoord, div_eq_inv_mul]
  have hzero : ∀ h ∈ ReciprocityTheory.AnForm.R.chartIdeal (pC (mCoordIdeal y)) p, eval w h = 0 :=
    (ReciprocityTheory.AnForm.R.mem_conePts_iff_chartIdeal hPh p z hp).1 ((mem_mcPts_iff_conePts_pC _ _).1 hz)
  have hrank := GlobalTheory.CompanionTheory.Ar.PB.SmoothMan.card_le_finrank_jacSpanAt K ι Ω y n hP hsm p hy w hzero

  let Dc : ((Σ k, ι k) → ℂ) →ₗ[ℂ] ((Σ k, ι k) → ℂ) :=
    LinearMap.pi fun q => c q.1 • LinearMap.proj q
  have hDc : ∀ v q, Dc v q = c q.1 * v q := fun v q => by simp [Dc]
  have hDinj : Function.Injective Dc := by
    refine (injective_iff_map_eq_zero Dc).2 fun v hv => ?_
    funext q
    have := congrFun hv q
    rw [hDc] at this
    simpa [hc q.1] using this

  have hstep : ∀ v ∈ T, pC (mCoordIdeal y) ≤ tanIdeal w (Dc v) := by
    intro v hv
    have hz1 : pC (mCoordIdeal y) ≤ tanIdeal z v := by
      rw [pC, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨hz.2 g hg, hT v hv g hg⟩
    obtain ⟨S, hS, hPS⟩ := hPh
    have hsub : S ⊆ (pC (mCoordIdeal y) : Set _) := by
      rw [hPS]
      exact Ideal.subset_span
    rw [hPS, Ideal.span_le]
    intro f hfS
    obtain ⟨a, ha⟩ := hS f hfS
    have hfP := hsub hfS
    refine ⟨hzero f (Ideal.mem_sup_left hfP), ?_⟩
    have h3 := sum_pderiv_smul_of_multiHomog ha c z v
    rw [(hz1 hfP).2, mul_zero, ← hwc] at h3
    simpa only [hDc] using h3
  have hchart : ∀ v ∈ T, (∀ k, v ⟨k, p k⟩ = 0) →
      ReciprocityTheory.AnForm.R.chartIdeal (pC (mCoordIdeal y)) p ≤ tanIdeal w (Dc v) := by
    intro v hv hv0
    refine sup_le (hstep v hv) ?_
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨hzero _ (Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩)), ?_⟩
    have hd : ∀ i, eval w (pderiv i (X ⟨k, p k⟩ - 1 : MvPolynomial (Σ k, ι k) ℂ)) =
        if i = ⟨k, p k⟩ then 1 else 0 := by
      intro i
      by_cases hi : i = ⟨k, p k⟩
      · subst hi
        simp
      · rw [if_neg hi]
        simp [pderiv_X_of_ne (Ne.symm hi)]
    simp only [hd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hDc, hv0 k, mul_zero]

  let Ψ : T →ₗ[ℂ] (K → ℂ) := (LinearMap.pi fun k => LinearMap.proj ⟨k, p k⟩) ∘ₗ T.subtype
  have hΨ : ∀ (v : T) k, Ψ v k = (v : (Σ k, ι k) → ℂ) ⟨k, p k⟩ := fun v k => rfl
  have hker : Module.finrank ℂ (LinearMap.ker Ψ) +
      Module.finrank ℂ (ReciprocityTheory.AnForm.R.jacSpanAt
        (ReciprocityTheory.AnForm.R.chartIdeal (pC (mCoordIdeal y)) p) w) ≤ Fintype.card (Σ k, ι k) := by
    refine finrank_add_le_of_perp (N := ↥(LinearMap.ker Ψ)) _
      (Dc ∘ₗ T.subtype ∘ₗ (LinearMap.ker Ψ).subtype) ?_ ?_
    · exact hDinj.comp (T.injective_subtype.comp (Submodule.injective_subtype _))
    · intro g hg x
      have hxT : ((x : T) : (Σ k, ι k) → ℂ) ∈ T := (x : T).2
      have hx0 : ∀ k, ((x : T) : (Σ k, ι k) → ℂ) ⟨k, p k⟩ = 0 := fun k => by
        have := congrFun (LinearMap.mem_ker.1 x.2) k
        simpa [hΨ] using this
      have hle := hchart _ hxT hx0
      set u := Dc ((x : T) : (Σ k, ι k) → ℂ) with hu
      let ev : ((Σ k, ι k) → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun g => ∑ q, g q * u q
          map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun a b => by simp [Finset.mul_sum, mul_assoc] }
      have hJ : ReciprocityTheory.AnForm.R.jacSpanAt
          (ReciprocityTheory.AnForm.R.chartIdeal (pC (mCoordIdeal y)) p) w ≤ LinearMap.ker ev := by
        rw [ReciprocityTheory.AnForm.R.jacSpanAt, Submodule.span_le]
        rintro _ ⟨h, hh, rfl⟩
        exact (hle hh).2
      exact hJ hg
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  have hrg : Module.finrank ℂ (LinearMap.range Ψ) ≤ Fintype.card K := by
    have := Submodule.finrank_le (LinearMap.range Ψ)
    simpa using this
  omega
end GlobalTheory.CompanionTheory.Ar.Giv
