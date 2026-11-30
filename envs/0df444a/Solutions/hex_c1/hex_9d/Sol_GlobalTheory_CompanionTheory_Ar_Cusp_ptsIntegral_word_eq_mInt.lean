-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ptsIntegral_word_eq_mInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:15:33.078619+00:00
-- url     : https://prove2.me/submissions/3d6940e8-32eb-46a4-b81d-18182aebc331

import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_46.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeHeightLimit
import Theorems.hex_24.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_holoOn_mono
import Theorems.hex_4f.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_positionPot_lt
import Theorems.hex_b6.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_positionPot_ge
import Theorems.hex_50.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_add_ofFun_U
import Theorems.hex_57.hex_53.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_add_ofFun___4a2f40ca5266
import Theorems.hex_52.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_sum_log_vertFactor_local
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_1d.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_CuspTieOn_restrict
import Theorems.hex_51.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_add
import Theorems.hex_b0.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_sub
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_cb.hex_45.Thm_GlobalTheory_T_mixed_integral_model_formula
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_regular_chart_data_properties
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_70.hex_09.Thm_ReciprocityTheory_AnForm_M_holoOn_mono
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_8f.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_goodProjExists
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
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : Ψ → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W) (Hd : HodgeData D) (M : XModel D) (S : LogLogRegularisationSetting M D.Xo (muLine Hd)) (B : ℕ) (Nb Bm : HermLine J) (Pn : ReciprocityTheory.AnForm.M.LocPot M.Xc) (i : ℕ) (f G₀ : M.Xc → ℝ) (g : ((Σ k, J k) → ℂ) → ℝ), ReciprocityTheory.AnForm.M.IsPotential M.atlas Pn → (∀ x, ∀ y₀ ∈ (Pn).U x ∩ Set.univ, ∃ U : Set M.Xc, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ (Pn).U x ∩ Set.univ ∧ ∃ s : M.Xc → (Σ k, J k) → ℂ, (∀ y' ∈ U, s y' ∈ mcPts (mCoordIdeal D.y) ∧ M.proj (s y') = y') ∧ (∀ p, M.atlas.HoloOn U fun y' => s y' p) ∧ ∃ G : M.Xc → ℂ, M.atlas.HoloOn U G ∧ ∀ y' ∈ U, (Pn).φ x y' - (fun z => Real.log (Nb.h z)) (s y') = (G y').re) → M.atlas.SmoothOn S.R.Yo f → (∀ z ∈ mcPts (mCoordIdeal D.y), M.proj z ∈ S.R.Yo → Real.log (Bm.h z) = Real.log (S.ref.h z) + f (M.proj z) + ∑ p ∈ D.SB B, Real.log (D.vertFactor p z)) → (∀ z ∈ mcPts (mCoordIdeal D.y), M.proj z ∈ S.R.Yo → g z = G₀ (M.proj z)) → (∀ j, MeasureTheory.AEStronglyMeasurable (G₀ ∘ (M.atlas.chart j).symm) (MeasureTheory.volume.restrict (M.atlas.chart j).target)) → ReciprocityTheory.AnForm.M.MIntegrable M.atlas (positionPot S.R.th Pn f i) G₀ → ptsIntegral (mCoordIdeal D.y) (pot fun j : Fin D.n => if (j : ℕ) < i then Bm else Nb) g = ReciprocityTheory.AnForm.M.mInt M.atlas (positionPot S.R.th Pn f i) G₀ := by
  intro K _ J _ II Ψ _ Ω _ _ W _ _ D Hd M S B Nb Bm Pn i f G₀ g hPot hPn hf hBm hg hG₀ hInt
  obtain ⟨hYo, hnull, -, -⟩ := GlobalTheory.T.regular_chart_data_properties D.n M.Xc M.atlas S.R
  have hex : ∃ Q : (((k : K) → J k) → ℂ) →ₗ[ℂ] (Fin (D.n + 1) → ℂ), IsGoodProj (mCoordIdeal D.y) Q :=
    goodProjExists K J _ D.n D.arith
  have hnull' : ∀ j, volume ((M.atlas.chart j).target ∩ (M.atlas.chart j).symm ⁻¹' (S.R.Yoᶜ ∪ ∅)) = 0 := by
    intro j
    rw [Set.union_empty]
    exact hnull j
  have hN : IsPtsNull (mCoordIdeal D.y) D.n (∅ : Set ((Σ k, J k) → ℂ)) := fun _ _ => by simp
  have hsm : ∀ (j : Fin D.n) x, M.atlas.SmoothOn ((positionPot S.R.th Pn f i j).U x ∩ S.R.Yo)
      ((positionPot (e := D.n) S.R.th Pn f i j).φ x) := by
    intro j x a
    by_cases hj : (j : ℕ) < i
    · rw [positionPot_lt _ _ _ hj, add_ofFun_U]
      have s1 : (M.atlas.chart a).target ∩ (M.atlas.chart a).symm ⁻¹' ((S.R.th.U x ∩ Set.univ) ∩ S.R.Yo) ⊆
          (M.atlas.chart a).target ∩ (M.atlas.chart a).symm ⁻¹' S.R.th.U x := fun w hw => ⟨hw.1, hw.2.1.1⟩
      have s2 : (M.atlas.chart a).target ∩ (M.atlas.chart a).symm ⁻¹' ((S.R.th.U x ∩ Set.univ) ∩ S.R.Yo) ⊆
          (M.atlas.chart a).target ∩ (M.atlas.chart a).symm ⁻¹' S.R.Yo := fun w hw => ⟨hw.1, hw.2.2⟩
      exact ((S.R.th_pot.1 x a).mono s1).add ((hf a).mono s2)
    · rw [positionPot_ge _ _ _ hj, add_ofFun_U]
      have s1 : (M.atlas.chart a).target ∩ (M.atlas.chart a).symm ⁻¹' ((Pn.U x ∩ Set.univ) ∩ S.R.Yo) ⊆
          (M.atlas.chart a).target ∩ (M.atlas.chart a).symm ⁻¹' Pn.U x := fun w hw => ⟨hw.1, hw.2.1.1⟩
      exact ((hPot.1 x a).mono s1).add contDiffOn_const
  have hloc : ∀ (j : Fin D.n), ∀ x, ∀ y₀ ∈ (positionPot (e := D.n) S.R.th Pn f i j).U x ∩ S.R.Yo,
      ∃ U : Set M.Xc, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ (positionPot (e := D.n) S.R.th Pn f i j).U x ∩ S.R.Yo ∧
        ∃ s : M.Xc → (Σ k, J k) → ℂ, (∀ y' ∈ U, s y' ∈ mcPts (mCoordIdeal D.y) ∧ M.proj (s y') = y') ∧
          (∀ p, M.atlas.HoloOn U fun y' => s y' p) ∧ ∃ G : M.Xc → ℂ, M.atlas.HoloOn U G ∧
            ∀ y' ∈ U, (positionPot (e := D.n) S.R.th Pn f i j).φ x y' -
              (fun z => (1 : ℝ) * Real.log ((if (j : ℕ) < i then Bm else Nb).h z)) (s y') = (G y').re := by
    intro j x y₀ hy
    by_cases hj : (j : ℕ) < i
    · rw [positionPot_lt _ _ _ hj, add_ofFun_U] at hy
      rw [positionPot_lt _ _ _ hj, add_ofFun_U]
      simp only [if_pos hj, _root_.one_mul, add_ofFun_φ]
      obtain ⟨hyU, hyY⟩ := hy
      obtain ⟨U, hUo, hyU', hUs, s, hs, hh, G, hG, hre⟩ := S.th_ref x y₀ hyU.1
      obtain ⟨U₂, hU₂o, hy₂, hU₂s, G₂, hG₂, hre₂⟩ := sum_log_vertFactor_local D M (D.SB B)
        (fun p hp => (Finset.mem_filter.1 hp).1) (hUo.inter hYo) (s := s) (fun y hy => (hs y hy.1).1)
        (fun p => holoOn_mono _ (hh p) Set.inter_subset_left) ⟨hyU', hyY⟩
      refine ⟨U₂, hU₂o, hy₂, fun y hy => ⟨⟨hUs (hU₂s hy).1, trivial⟩, (hU₂s hy).2⟩, s,
        fun y hy => hs y (hU₂s hy).1, fun p => holoOn_mono _ (hh p) fun y hy => (hU₂s hy).1,
        fun y => G y - G₂ y, ?_, ?_⟩
      · intro a w hw
        exact (hG a w ⟨hw.1, (hU₂s hw.2).1⟩).sub (hG₂ a w hw)
      · intro y hy
        have hmem := hs y (hU₂s hy).1
        have hpY : M.proj (s y) ∈ S.R.Yo := by
          rw [hmem.2]
          exact (hU₂s hy).2
        have e1 := hBm (s y) hmem.1 hpY
        rw [hmem.2] at e1
        have e2 := hre y (hU₂s hy).1
        have e3 := hre₂ y hy
        rw [e1, Complex.sub_re]
        linarith
    · rw [positionPot_ge _ _ _ hj, add_ofFun_U] at hy
      rw [positionPot_ge _ _ _ hj, add_ofFun_U]
      simp only [if_neg hj, _root_.one_mul, add_ofFun_φ, add_zero]
      obtain ⟨hyU, hyY⟩ := hy
      obtain ⟨U, hUo, hyU', hUs, s, hs, hh, G, hG, hre⟩ := hPn x y₀ hyU
      exact ⟨U ∩ S.R.Yo, hUo.inter hYo, ⟨hyU', hyY⟩, fun y hy => ⟨hUs hy.1, hy.2⟩, s,
        fun y hy => hs y hy.1, fun p => holoOn_mono _ (hh p) Set.inter_subset_left, G,
        holoOn_mono _ hG Set.inter_subset_left, fun y hy => hre y hy.1⟩
  have hmain := GlobalTheory.T.mixed_integral_model_formula K J (mCoordIdeal D.y) D.n M hex.choose S.R.Yo ∅ ∅ (fun _ => 1)
    (fun j : Fin D.n => if (j : ℕ) < i then Bm else Nb) (positionPot S.R.th Pn f i) g G₀ D.arith hex.choose_spec
    hYo hnull' hN hsm hloc (fun z hz _ hY _ => hg z hz hY) hG₀
  have h := (hmain.2.2 hInt).2
  have hfun : (fun (j : Fin D.n) z => (1 : ℝ) * Real.log ((if (j : ℕ) < i then Bm else Nb).h z)) =
      pot fun j : Fin D.n => if (j : ℕ) < i then Bm else Nb := by
    funext j z
    simp [pot]
  unfold ptsIntegral
  rw [dif_pos hex, ← hfun]
  exact h
end GlobalTheory.CompanionTheory.Ar.Cusp
