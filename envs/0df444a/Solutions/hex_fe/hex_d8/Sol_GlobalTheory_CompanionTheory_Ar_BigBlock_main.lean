-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BigBlock.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:32:16.247695+00:00
-- url     : https://prove2.me/submissions/95656377-b434-48d5-93f2-510d1f0fd13c

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_57.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundleStatement
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_e2.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueLatOfChartBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_ef.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionSum
import Theorems.hex_ce.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_BigBlock_iotaMulti_comb
import Theorems.hex_34.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_BigBlock_unitAt_div_of_span_eq
import Theorems.hex_24.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_BigBlock_exists_open_le
import Theorems.hex_b2.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_BigBlock_exists_nonzero_cover
import Theorems.hex_b1.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_BigBlock_tens_isGenAt
import Theorems.hex_02.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_BigBlock_detLat_isGenAt
import Theorems.hex_8e.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_BigBlock_exists_block_frame
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_cb.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_cover
import Theorems.hex_7a.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_pow_mul_mem
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_3c.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_pow_mul_mem
import Theorems.hex_3f.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_regAt_genPt
import Theorems.hex_25.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_TieVB_exists_pow_mul_mem
import Theorems.hex_75.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_TieVB_regAt_genPt
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b2.hex_8e.Thm_GlobalTheory_T_segre_chart_bundle
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BigBlock
open GlobalTheory.CompanionTheory.Ar.ChartTie
namespace GlobalTheory.CompanionTheory.Ar.BigBlock
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (Dc : ComponentData II (CMType H) K J Ω W) (S₀ : Finset ℕ) (𝔐 : HodgeCpt Y S₀ Dc.y) (bg sm : CMType H → CMType H ⊕ CMType H) (i : ∀ τ, W τ →ₗ[Ω] 𝔐.Li) (s : CMType H → Fin (Dc.N - Dc.j) → 𝔐.Li) (aMu : K → ℤ) (e₀ : Ω), (∀ τ, Function.Injective (i τ)) → (∀ τ, LinearMap.range (i τ) = 𝔐.Vgen (bg τ) ⊔ 𝔐.Vgen (sm τ)) → (∀ τ, bg τ ≠ sm τ) → (∀ τ, labelRk D (bg τ) = Dc.j) → (∀ τ, labelRk D (sm τ) = Dc.N - Dc.j) → (∀ τ, (Lat.comap (fun p => 𝔐.V (bg τ) p ⊔ 𝔐.V (sm τ) p) (i τ)).IsVB Dc.N ⊤) → (∀ τ, (Lat.comap (fun p => 𝔐.V (bg τ) p ⊔ 𝔐.V (sm τ) p) (i τ)).IsChartOf (segreCoord Dc.y) (Dc.W τ).lat) → (∀ τ, LinearIndependent Ω (s τ)) → (∀ τ, Submodule.span Ω (Set.range (s τ)) = 𝔐.Vgen (sm τ)) → (Lat.tens (fun τ => Cusp.detLat (𝔐.V (sm τ)) (s τ)) (fun _ => -1)).IsDegOn Set.univ Dc.y aMu e₀ → ∃ Hd : HodgeData Dc, ∀ τ, Hd.F τ = (𝔐.Vgen (bg τ)).comap (i τ) := by
  intro E _ _ _ H D l Xo c Y II K _ J _ Ω _ _ W _ _ Dc S₀ 𝔐 bg sm i s aMu e₀ hinj hrange hne hbg hsm hvb hch hsli hsspan hdeg
  classical
  have hT : CoordTie ℤ 𝔐.ξ (segreCoord Dc.y) := 𝔐.tie
  have hVB : ∀ t, (𝔐.V t).IsVB (labelRk D t) (𝔐.Vgen t) := 𝔐.vb
  have hj := Dc.j_le_N
  have hpre : ∀ τ a, ∃ w, i τ w = s τ a := fun τ a => by
    have h : s τ a ∈ LinearMap.range (i τ) := by
      rw [hrange τ]
      exact Submodule.mem_sup_right (hsspan τ ▸ Submodule.subset_span ⟨a, rfl⟩)
    exact h
  choose w hw using hpre
  have he₀ : e₀ ≠ 0 := hdeg.1
  let F : ∀ τ, Submodule Ω (W τ) := fun τ => (𝔐.Vgen (bg τ)).comap (i τ)
  let Pw : PiTensorProduct Ω (fun τ => ⋀[Ω]^(Dc.N - Dc.j) (W τ ⧸ F τ)) :=
    PiTensorProduct.tprod Ω fun τ => exteriorPower.ιMulti Ω (Dc.N - Dc.j) fun a => (F τ).mkQ (w τ a)
  refine ⟨⟨F, aMu, e₀⁻¹ • Pw, ?_⟩, fun _ => rfl⟩
  intro c hc
  let Q : 𝔐.X.Opens → Prop := fun V => ∃ b : ∀ τ, Fin Dc.N → W τ,
    (∀ τ, Submodule.span Ω (Set.range (b τ)) = ⊤) ∧
    (∀ τ, Submodule.span Ω (Set.range (b τ ∘ headIdx hj)) = F τ) ∧
    (∀ τ a, i τ (b τ (tailIdx hj a)) ∈ 𝔐.Vgen (sm τ)) ∧
    ∀ τ (q : Cpt 𝔐.ξ), q.1 ∈ V →
      (Lat.comap (fun p => 𝔐.V (bg τ) p ⊔ 𝔐.V (sm τ) p) (i τ)).IsFrameAt (b τ) q ∧
      (𝔐.V (sm τ)).IsFrameAt (fun a => i τ (b τ (tailIdx hj a))) q
  have hQ : ∀ p : Cpt 𝔐.ξ, InChart 𝔐.ξ (segreCoord Dc.y) c p → ∃ V : 𝔐.X.Opens, p.1 ∈ V ∧ Q V := by
    intro p _
    have hloc := fun τ => exists_block_frame 𝔐.X Ω 𝔐.ξ 𝔐.Li (W τ) (i τ) (𝔐.V (bg τ)) (𝔐.V (sm τ)) (𝔐.Vgen (bg τ)) (𝔐.Vgen (sm τ))
      Dc.N Dc.j hj (hinj τ) (hrange τ) (hbg τ ▸ hVB (bg τ)) (hsm τ ▸ hVB (sm τ)) (hvb τ) p
    choose U hpU b hb1 hb2 hb3 hb4 using hloc
    obtain ⟨V, hpV, hVU⟩ := exists_open_le U hpU
    exact ⟨V, hpV, b, hb1, hb2, hb3, fun τ q hq => hb4 τ q (hVU τ hq)⟩
  obtain ⟨k, f, g, hf, hg, hsum, hl⟩ := exists_cover hT hc Q hQ
  let p₀ : Cpt 𝔐.ξ := ⟨genPt 𝔐.ξ, specializes_rfl⟩
  have hreg₀ : ∀ a : Ω, a ∈ regAt 𝔐.ξ p₀ := TieVB.regAt_genPt hT.gen
  have hp₀ : InChart 𝔐.ξ (segreCoord Dc.y) c p₀ := ⟨hc, fun c' => hreg₀ _⟩
  have key : ∀ l, f l ≠ 0 → ∃ b : ∀ τ, Fin Dc.N → W τ,
      (∀ τ, IsAdaptedFrame Dc.y (Dc.W τ) (F τ) hj c (f l) (b τ)) ∧
      ∃ u : Ω, IsUnitOn Dc.y c (f l) u ∧
        e₀⁻¹ • Pw = (u * chartMono Dc.y c aMu) • PiTensorProduct.tprod Ω fun τ => quotWedge (F τ) hj (b τ) := by
    intro l hfl
    obtain ⟨V, ⟨b, hspan, hhead, hmem, hfr⟩, hV⟩ := hl l
    refine ⟨b, fun τ => ⟨(GlobalTheory.T.segre_chart_bundle 𝔐.X Ω 𝔐.ξ K J Dc.y (W τ) Dc.N (Dc.W τ) _ hT (hvb τ) (hch τ) c (f l) (b τ) hc (hf l) hfl).2
      fun p hp hu => (hfr τ p (hV p hp hu)).1, hspan τ, hhead τ⟩, ?_⟩
    have hex : ∀ τ, ∃ T : Matrix (Fin (Dc.N - Dc.j)) (Fin (Dc.N - Dc.j)) Ω,
        ∀ a, i τ (b τ (tailIdx hj a)) = ∑ a', T a' a • s τ a' := fun τ => by
      have h : ∀ a, ∃ v : Fin (Dc.N - Dc.j) → Ω, ∑ a', v a' • s τ a' = i τ (b τ (tailIdx hj a)) := fun a =>
        (Submodule.mem_span_range_iff_exists_fun Ω).1 (by rw [hsspan τ]; exact hmem τ a)
      choose v hv using h
      exact ⟨Matrix.of fun a' a => v a a', fun a => (hv a).symm⟩
    choose T hTs using hex
    have hbw : ∀ τ a, b τ (tailIdx hj a) = ∑ a', T τ a' a • w τ a' := fun τ a => hinj τ (by
      rw [hTs, map_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [map_smul, hw])
    have hq : ∀ τ, quotWedge (F τ) hj (b τ) =
        (T τ).det • exteriorPower.ιMulti Ω (Dc.N - Dc.j) fun a => (F τ).mkQ (w τ a) := fun τ => by
      rw [← iotaMulti_comb]
      unfold quotWedge
      congr 1
      funext a
      rw [hbw, map_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [map_smul]
    have htp : (PiTensorProduct.tprod Ω fun τ => quotWedge (F τ) hj (b τ)) = (∏ τ, (T τ).det) • Pw := by
      simp_rw [hq]
      exact MultilinearMap.map_smul_univ _ _ _
    have hgen : ∀ p : Cpt 𝔐.ξ, InChart 𝔐.ξ (segreCoord Dc.y) c p → unitAt 𝔐.ξ p (f l) →
        (Lat.tens (fun τ => Cusp.detLat (𝔐.V (sm τ)) (s τ)) (fun _ => -1)).IsGenAt p (∏ τ, (T τ).det ^ (-1 : ℤ)) :=
      fun p hp hu => tens_isGenAt 𝔐.X Ω 𝔐.ξ _ _ _ p _ fun τ => detLat_isGenAt 𝔐.X Ω 𝔐.ξ 𝔐.Li _ _ (s τ) _ (T τ) p (hsli τ)
        (hfr τ p (hV p hp hu)).2 (hTs τ)
    have hu₀ : unitAt 𝔐.ξ p₀ (f l) := ⟨hfl, hreg₀ _, hreg₀ _⟩
    have ht₀ : (∏ τ, (T τ).det ^ (-1 : ℤ)) ≠ 0 := (hgen p₀ hp₀ hu₀).1
    have hm₀ : chartMono Dc.y c aMu ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun k' _ => zpow_ne_zero _ ?_
      exact Finset.prod_ne_zero_iff.1 hc k' (Finset.mem_univ _)
    have hme : chartMono Dc.y c aMu * e₀ ≠ 0 := mul_ne_zero hm₀ he₀
    have hunit : ∀ p : Cpt 𝔐.ξ, InChart 𝔐.ξ (segreCoord Dc.y) c p → unitAt 𝔐.ξ p (f l) →
        unitAt 𝔐.ξ p ((∏ τ, (T τ).det ^ (-1 : ℤ)) / (chartMono Dc.y c aMu * e₀)) := fun p hp hu =>
      unitAt_div_of_span_eq ht₀ hme ((hgen p hp hu).2.symm.trans (hdeg.2 p trivial c hp))
    refine ⟨(∏ τ, (T τ).det ^ (-1 : ℤ)) / (chartMono Dc.y c aMu * e₀), ⟨div_ne_zero ht₀ hme, ?_, ?_⟩, ?_⟩
    · exact exists_pow_mul_mem hT hc (hf l) fun p hp hu => (hunit p hp hu).2.1
    · exact exists_pow_mul_mem hT hc (hf l) fun p hp hu => (hunit p hp hu).2.2
    · rw [htp, smul_smul]
      congr 1
      have hD : (∏ τ, (T τ).det ^ (-1 : ℤ)) * ∏ τ, (T τ).det = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun τ _ => ?_
        have : (T τ).det ≠ 0 := fun h0 => ht₀ (Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [h0]))
        simp [this]
      generalize (∏ τ, (T τ).det ^ (-1 : ℤ)) = A at hD ⊢
      generalize (∏ τ, (T τ).det) = B at hD ⊢
      have h1 : A / (chartMono Dc.y c aMu * e₀) * chartMono Dc.y c aMu * B = (A * B) * e₀⁻¹ := by
        field_simp
      rw [h1, hD, _root_.one_mul]
  obtain ⟨f', g', hf', hg', hsum', hP⟩ := exists_nonzero_cover (chartRing ℤ (segreCoord Dc.y) c).toSubring
    (fun f₁ => ∃ b : ∀ τ, Fin Dc.N → W τ,
      (∀ τ, IsAdaptedFrame Dc.y (Dc.W τ) (F τ) hj c f₁ (b τ)) ∧
      ∃ u : Ω, IsUnitOn Dc.y c f₁ u ∧
        e₀⁻¹ • Pw = (u * chartMono Dc.y c aMu) • PiTensorProduct.tprod Ω fun τ => quotWedge (F τ) hj (b τ))
    f g hf hg hsum key
  exact ⟨k, f', g', hf', hg', hsum', hP⟩
end GlobalTheory.CompanionTheory.Ar.BigBlock
