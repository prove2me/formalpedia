-- Prove2me | solution 1 for GlobalTheory.UnifJets.jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:48.45059+00:00
-- url     : https://prove2.me/submissions/d716062e-02e7-4d30-a79f-e12fff48e39f

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_2c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGt
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_ad.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenOfTop
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GermExistsUniqueLinearBis
import Definitions.hex_2d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalJetsReindexFinStatement
import Definitions.hex_26.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPowFrame
import Theorems.hex_2b.hex_6a.Thm_GlobalTheory_UnifJets_exists_pow_frame
import Theorems.hex_fe.hex_eb.Thm_GlobalTheory_UnifJets_sval_comp
import Theorems.hex_c4.hex_2e.Thm_GlobalTheory_UnifJets_cst_spMap
import Theorems.hex_f0.hex_5a.Thm_GlobalTheory_UnifJets_cst_sum
import Theorems.hex_87.hex_2f.Thm_GlobalTheory_UnifJets_coeff_of_jet
import Theorems.hex_4b.hex_05.Thm_GlobalTheory_UnifJets_jetCoef_smul
import Theorems.hex_ea.hex_fe.Thm_GlobalTheory_BoxExpansion_exists_secLin
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_11.hex_2a.Thm_GlobalTheory_BoxExpansion_secLin_val
import Theorems.hex_b3.hex_7a.Thm_GlobalTheory_ExpansionValueZero_cst_sum
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_74.hex_6e.Thm_GlobalTheory_GermBasic_main
import Theorems.hex_72.hex_10.Thm_GlobalTheory_GermJets_nuGe_of_class
import Theorems.hex_0b.hex_6f.Thm_GlobalTheory_GermJets_nuGe_sum
import Theorems.hex_c8.hex_81.Thm_GlobalTheory_GermJets_secLin_comb
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_c1.hex_3d.Thm_GlobalTheory_NotLeSqSup_main
import Theorems.hex_24.hex_20.Thm_GlobalTheory_SmallJets_cst_spMap
import Theorems.hex_76.hex_ee.Thm_GlobalTheory_SmallJets_small_characters_span_jets
import Theorems.hex_f0.hex_4f.Thm_GlobalTheory_T_germ_existsUnique_linear
import Theorems.hex_cd.hex_6c.Thm_GlobalTheory_T_universalJets_reindex_fin
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_val_eq
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
import Theorems.hex_ea.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_twistBCSpan_of
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_62.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_ext
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_ad.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.UnifJets
namespace GlobalTheory.UnifJets
theorem _root_.solution : Laws → Laws2 → Laws4 → TwistBaseChangeStatement → AJetSt := by
  intro hL _ _ hT V _ _ _ _ ϖ hϖ D A G _ _ U κ _ _ z hz τ hτ hτT Q hQ Φ M0 r b hΦ0 hM0 hb hbw F _ _ _ _ _ v hv q n hq hn f
  have hLB := U.LG.isLB
  obtain ⟨x, hx, hM⟩ := GlobalTheory.T.universalJets_reindex_fin V G κ z hz _ (Fintype.equivFin κ).symm
  obtain ⟨ψ, -, hψ⟩ := hM n
  obtain ⟨τ', hτ', hvτ⟩ := exists_pow_frame hLB (ψ : Chart.JetR V (Fin (Fintype.card κ)) n →+* Jet V κ n)
    (ψ.symm : Jet V κ n →+* Chart.JetR V (Fin (Fintype.card κ)) n) (RingHom.ext fun a => ψ.apply_symm_apply a)
    (RingHom.ext fun a => ψ.symm_apply_apply a) (x n).left (z n).left hψ q (τ n) (hτ n)
  obtain ⟨l, σ, fa, χ, a, hexp, hΦ, hχ, hsupp, hval, hspan⟩ :=
    SmallJets.small_characters_span_jets hL (twistBCSpan_of hT) V ϖ hϖ D A G U Q hQ r b Φ M0 hΦ0 hM0 hb hbw
      q n hq hn _ x hx τ' hτ'
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun V).1
    (show ψ.symm (psJet n f) ∈ Submodule.span V (Set.range a) by rw [hspan]; trivial)
  have hθ := fun i => (hΦ i).elim fun Φ hΦ' =>
    FamBaseChange.main hL.globalFns V (maximalIdeal V) D q Φ (fa i) hΦ' F
  choose θ hθ using hθ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨gm, h0, hle, hge⟩ : ∃ gm : ℚ, 0 ≤ gm ∧ (gm : ℝ) ≤ (n : ℝ) ^ 2 * Φ / q ∧
      ∀ i, (Q (χ i) : ℚ) / q ≤ gm := by
    refine ⟨(⌊(n : ℝ) ^ 2 * Φ⌋ : ℤ) / q, ?_, ?_, fun i => ?_⟩
    · have : 0 ≤ ⌊(n : ℝ) ^ 2 * Φ⌋ := Int.floor_nonneg.2 (mul_nonneg (sq_nonneg _) hΦ0)
      positivity
    · push_cast
      exact div_le_div_of_nonneg_right (Int.floor_le _) hq0.le
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Int.le_floor.2 (hχ i)) (Nat.cast_nonneg q)
  obtain ⟨lam, hlam0, hlam⟩ : ∃ lam : F, lam ≠ 0 ∧ v lam = (gm : WithTop ℚ) := by
    rcases h0.eq_or_lt with h | h
    · exact ⟨1, one_ne_zero, by rw [← h]; simp⟩
    · exact exists_val_eq hv h
  obtain ⟨σ', hσ'⟩ := BoxExpansion.exists_secLin (φ := fun _ : Fin 1 => 𝟙 G.left) (ε := fun _ => (q : ℤ)) hLB
    (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left (UnifPre.gFK (R := V) (G := G) F)
    (fun _ => UnifPre.gFK (R := V) (G := G) F) (fun _ => (Category.comp_id _).symm) σ
    (fun i => lam * algebraMap V F (c i))
  obtain ⟨g, hg⟩ := (GlobalTheory.T.germ_existsUnique_linear V D A G U κ z hz τ hτ F q).2.2 hτT σ'
  refine ⟨∑ i, (lam * algebraMap V F (c i)) • θ i, σ', g, lam, GermJets.nuGe_sum _ _ _ fun i _ => ?_,
    ⟨l, _, σ, fa, hexp, hσ', GermJets.secLin_comb _ hθ⟩, hg, hlam0, ⟨gm, hlam, hle⟩, ?_⟩
  · have hci : (0 : WithTop ℚ) ≤ v (algebraMap V F (c i)) := by
      rw [IsScalarTower.algebraMap_apply V (FractionRing V) F]
      exact (TWO.v_of_V v hϖ hv (c i)).1
    have h2 := NuGe.smul Q (q := gm) (ζ := lam * algebraMap V F (c i))
      (by rw [AddValuation.map_mul, hlam]; exact le_add_of_nonneg_right hci) ((isSmul_iff _ _ _).2 rfl)
      (GermJets.nuGe_of_class hϖ hQ hv (by omega) (hθ i) (χ i) (hsupp i))
    exact NuGe.mono Q h2 (by have := hge i; linarith)
  · refine coeff_of_jet (algebraMap V F) n f g lam ?_
    obtain ⟨zF, e₁, e₂, hzF⟩ := hg n
    refine H1.cst_ext fun y => ?_
    obtain ⟨J, hJ, -⟩ := exists_good U.LG.L hLB y (K := PEmpty) (fun k => k.elim) (fun k => k.elim)
      (fun k => k.elim) (fun k => k.elim)
    have h₁ := (hzF y J hJ).symm.trans (BoxExpansion.secLin_val hσ' zF y hJ)
    have h₂ : ∀ i, gs zF y ⊤ (Out.scal (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left
          (lam * algebraMap V F (c i))) * sval (σ i) (zF ≫ UnifPre.gFK (R := V) (G := G) F) y J =
        cst (𝟙 _) y (algebraMap F (Jet F κ n) lam * jetCoef (algebraMap V F) κ n (ψ (c i • a i))) *
          (val (τ n) (spMap (jetCoef (algebraMap V F) κ n)) y J ^ q).val := fun i => by
      have k₁ : gs zF y ⊤ (Out.scal (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left
          (lam * algebraMap V F (c i))) = cst (𝟙 _) y (algebraMap F (Jet F κ n) (lam * algebraMap V F (c i))) :=
        (gs_pull zF _ y ⊤ trivial _).trans ((congrArg (fun w => cst w y (lam * algebraMap V F (c i))) e₁).trans
          (H1.gs_spec _ y _))
      have k₂ := sval_comp hLB (σ i) (x n).left τ' _ (hval i)
        (spMap (jetCoef (algebraMap V F) κ n) ≫ spMap (ψ : Chart.JetR V (Fin (Fintype.card κ)) n →+* Jet V κ n)) y J hJ
      rw [hvτ _ _ y J hJ] at k₂
      have k₃ : sval (σ i) (zF ≫ UnifPre.gFK (R := V) (G := G) F) y J =
          cst (𝟙 _) y (jetCoef (algebraMap V F) κ n (ψ (a i))) *
            (val (τ n) (spMap (jetCoef (algebraMap V F) κ n)) y J ^ q).val :=
        (congrArg (fun w => sval (σ i) w y J) (e₂.trans ((congrArg (_ ≫ ·) hψ).trans (Category.assoc _ _ _).symm))).trans
          (k₂.trans (congrArg (· * _) ((cst_spMap _ _ y _).trans (H1.gs_spec _ y _))))
      rw [k₁, k₃, map_smul, jetCoef_smul, ← _root_.mul_assoc, ← H1.cst_mul, map_mul, _root_.mul_assoc (algebraMap F (Jet F κ n) lam)]
    rw [Finset.sum_congr rfl fun i _ => h₂ i, ← Finset.sum_mul, ← cst_sum, ← Finset.mul_sum, ← map_sum, ← map_sum, hc,
      ψ.apply_symm_apply] at h₁
    exact (Units.mul_left_inj _).1 h₁
end GlobalTheory.UnifJets
