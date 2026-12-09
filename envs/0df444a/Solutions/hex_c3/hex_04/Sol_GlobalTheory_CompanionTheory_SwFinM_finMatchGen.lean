-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwFinM.finMatchGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:42:21.682495+00:00
-- url     : https://prove2.me/submissions/6baa99b5-b195-46ae-be3d-d76bc275033f

import Definitions.hex_e2.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_MemLatVIff
import Definitions.hex_98.hex_d3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_FinMatchGen
import Theorems.hex_36.hex_f6.Thm_GlobalTheory_CompanionTheory_SwFinM_isCO_map
import Theorems.hex_f9.hex_30.Thm_GlobalTheory_CompanionTheory_SwFinM_matV_mul
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_CompanionTheory_SwFinM_matV_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0c.hex_63.Thm_GlobalTheory_CompanionTheory_SiegLoc_NuIndex_secondCountable_tens
import Theorems.hex_f1.hex_d5.Thm_GlobalTheory_CompanionTheory_SwFinM_finPart_mul
import Theorems.hex_8c.hex_42.Thm_GlobalTheory_CompanionTheory_SwFinM_image_latO
import Theorems.hex_24.hex_52.Thm_GlobalTheory_CompanionTheory_SwFinM_intAt_eventually
import Theorems.hex_d5.hex_95.Thm_GlobalTheory_CompanionTheory_SwFinM_lattice_norm_matrix_conj
import Theorems.hex_89.hex_af.Thm_GlobalTheory_CompanionTheory_SwFinM_matV_mem_Rv
import Theorems.hex_18.hex_91.Thm_GlobalTheory_CompanionTheory_SwFinM_mul_mem_latV
import Theorems.hex_f6.hex_56.Thm_GlobalTheory_CompanionTheory_SwFinM_projV_lmul
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwFinM
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SwFinM
theorem _root_.solution {M : ℕ} (a ai a' ai' : Matrix (Fin n) (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.AF F ⊗[F] E))
    (ha1 : a * ai = 1) (ha2 : ai * a = 1) (hc1 : a' * ai' = 1) (hc2 : ai' * a' = 1) {d : ℕ}
    (bs : Module.Basis (Fin d) F E) (g : (Fin M → Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Af F ⊗[F] E) → ℂ)
    (gv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin n → Fin M → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E) → ℂ)
    (hP : HeckeCharacterZeroLocus.SiegelWeilU.IsPureFin bs (fun X => g fun i j => X j i) gv)
    (lam : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E))
    (L : ∀ v : HeightOneSpectrum (𝓞 F), AddSubgroup (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E))
    (hlam : ∀ v, (lam v).IsAddHaarMeasure) (hL : ∀ v, PositivityTheory.SiegelWeilFormula.Gen.IsCO (L v))
    (hstd : ∀ᶠ v in Filter.cofinite, (L v : Set (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) = PositivityTheory.PfSWUS.Loc.latO bs v) :
    ∃ (L₁ L₂ : ∀ v : HeightOneSpectrum (𝓞 F), AddSubgroup (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E))
      (Φf : (Fin n → Fin M → HeckeCharacterZeroLocus.SiegelWeilU.Af F ⊗[F] E) → ℂ)
      (Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin n → Fin M → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E) → ℂ),
      (∀ v, PositivityTheory.SiegelWeilFormula.Gen.IsCO (L₁ v) ∧ PositivityTheory.SiegelWeilFormula.Gen.IsCO (L₂ v)) ∧
      (∀ᶠ v in Filter.cofinite,
        (L₁ v : Set (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) = PositivityTheory.PfSWUS.Loc.latO bs v ∧
        (L₂ v : Set (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) = PositivityTheory.PfSWUS.Loc.latO bs v) ∧
      HeckeCharacterZeroLocus.SiegelWeilU.IsPureFin bs Φf Φv ∧
      (∀ x : Matrix (Fin M) (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.AF F ⊗[F] E),
        g (fun i j => Algebra.TensorProduct.map (HeckeCharacterZeroLocus.SiegelWeilU.sndA F) (AlgHom.id F E) ((x * a) i j)) =
          Φf (fun c i => Algebra.TensorProduct.map (HeckeCharacterZeroLocus.SiegelWeilU.sndA F) (AlgHom.id F E) (x i c))) ∧
      ∀ v (B : Matrix (Fin n) (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.AF F ⊗[F] E)),
        PositivityTheory.SiegelWeilFormula.Gen.nu2 (lam v) (L₁ v) (L₂ v) (PositivityTheory.SiegelWeilFormula.Gen.matV v (a * B * a')) =
          PositivityTheory.SiegelWeilFormula.Gen.nu2 (lam v) (L v) (L v) (PositivityTheory.SiegelWeilFormula.Gen.matV v B) := by
  have hA1 : ∀ v, PositivityTheory.SiegelWeilFormula.Gen.matV v a * PositivityTheory.SiegelWeilFormula.Gen.matV v ai = 1 := fun v => by
    rw [← matV_mul, ha1, matV_one]
  have hA2 : ∀ v, PositivityTheory.SiegelWeilFormula.Gen.matV v ai * PositivityTheory.SiegelWeilFormula.Gen.matV v a = 1 := fun v => by
    rw [← matV_mul, ha2, matV_one]
  have hC1 : ∀ v, PositivityTheory.SiegelWeilFormula.Gen.matV v a' * PositivityTheory.SiegelWeilFormula.Gen.matV v ai' = 1 := fun v => by
    rw [← matV_mul, hc1, matV_one]
  have hC2 : ∀ v, PositivityTheory.SiegelWeilFormula.Gen.matV v ai' * PositivityTheory.SiegelWeilFormula.Gen.matV v a' = 1 := fun v => by
    rw [← matV_mul, hc2, matV_one]
  have hT1 : ∀ v, (PositivityTheory.SiegelWeilFormula.Gen.matV v a)ᵀ * (PositivityTheory.SiegelWeilFormula.Gen.matV v ai)ᵀ = 1 := fun v => by
    rw [← Matrix.transpose_mul, hA2 v, Matrix.transpose_one]
  have hT2 : ∀ v, (PositivityTheory.SiegelWeilFormula.Gen.matV v ai)ᵀ * (PositivityTheory.SiegelWeilFormula.Gen.matV v a)ᵀ = 1 := fun v => by
    rw [← Matrix.transpose_mul, hA1 v, Matrix.transpose_one]
  refine ⟨fun v => (L v).map (Matrix.mulVecLin (PositivityTheory.SiegelWeilFormula.Gen.matV v a)).toAddMonoidHom,
    fun v => (L v).map (Matrix.mulVecLin (PositivityTheory.SiegelWeilFormula.Gen.matV v ai')).toAddMonoidHom,
    fun X => g (fun i j => ∑ c, Algebra.TensorProduct.map (HeckeCharacterZeroLocus.SiegelWeilU.sndA F) (AlgHom.id F E) (a c j) * X c i),
    fun v Y => gv v (fun j i => ∑ c, PositivityTheory.SiegelWeilFormula.Gen.matV v a c j * Y c i),
    ?_, ?_, ⟨fun v => ?_, ?_, fun X => ?_⟩, fun x => ?_, fun v B => ?_⟩
  ·
    intro v
    have := GlobalTheory.CompanionTheory.SiegLoc.NuIndex.secondCountable_tens bs v
    exact ⟨isCO_map (L v) (hL v) _ _ (hA1 v) (hA2 v), isCO_map (L v) (hL v) _ _ (hC2 v) (hC1 v)⟩
  ·
    filter_upwards [hstd, intAt_eventually bs, matV_mem_Rv bs a, matV_mem_Rv bs ai,
      matV_mem_Rv bs a', matV_mem_Rv bs ai'] with v hLv hI h1 h2 h3 h4
    constructor
    · refine (AddSubgroup.coe_map _ _).trans ?_
      show (fun y => PositivityTheory.SiegelWeilFormula.Gen.matV v a *ᵥ y) '' (L v : Set _) = _
      rw [hLv]
      exact image_latO hI _ _ h1 h2 (hA1 v)
    · refine (AddSubgroup.coe_map _ _).trans ?_
      show (fun y => PositivityTheory.SiegelWeilFormula.Gen.matV v ai' *ᵥ y) '' (L v : Set _) = _
      rw [hLv]
      exact image_latO hI _ _ h4 h3 (hC2 v)
  ·
    have := GlobalTheory.CompanionTheory.SiegLoc.NuIndex.secondCountable_tens bs v
    let T := lmulHomeo (M := M) (v := v) _ _ (hT1 v) (hT2 v)
    exact ⟨(hP.1 v).1.comp_continuous T.continuous, (hP.1 v).2.comp_homeomorph T⟩
  ·
    filter_upwards [hP.2.1, intAt_eventually bs, matV_mem_Rv bs a, matV_mem_Rv bs ai] with v hg hI h1 h2
    funext Y
    let T := lmulHomeo (M := M) (v := v) _ _ (hT1 v) (hT2 v)
    have hiff : T Y ∈ HeckeCharacterZeroLocus.SiegelWeilU.latV (M := M) (n := n) bs v ↔ Y ∈ HeckeCharacterZeroLocus.SiegelWeilU.latV (M := M) (n := n) bs v := by
      constructor
      · intro hy
        have := mul_mem_latV hI (PositivityTheory.SiegelWeilFormula.Gen.matV v ai)ᵀ (fun i j => h2 j i) (T Y) hy
        rwa [show (HMul.hMul (α := Matrix (Fin n) (Fin n) _) (β := Matrix (Fin n) (Fin M) _)
          (PositivityTheory.SiegelWeilFormula.Gen.matV v ai)ᵀ (T Y) : Fin n → Fin M → _) = Y from T.left_inv Y] at this
      · intro hy
        exact mul_mem_latV hI (PositivityTheory.SiegelWeilFormula.Gen.matV v a)ᵀ (fun i j => h1 j i) Y hy
    show gv v (T Y) = _
    rw [hg]
    by_cases hy : Y ∈ HeckeCharacterZeroLocus.SiegelWeilU.latV (M := M) (n := n) bs v
    · rw [Set.indicator_of_mem (hiff.2 hy), Set.indicator_of_mem hy]
      rfl
    · rw [Set.indicator_of_notMem (fun h => hy (hiff.1 h)), Set.indicator_of_notMem hy]
  ·
    refine (hP.2.2 (fun j i => ∑ c, Algebra.TensorProduct.map (HeckeCharacterZeroLocus.SiegelWeilU.sndA F) (AlgHom.id F E) (a c j) * X c i)).trans
      (finprod_congr fun v => ?_)
    exact congrArg (gv v) (projV_lmul v a X)
  ·
    exact congrArg g (finPart_mul x a)
  ·
    have := hlam v
    have := GlobalTheory.CompanionTheory.SiegLoc.NuIndex.secondCountable_tens bs v
    rw [matV_mul, matV_mul]
    exact lattice_norm_matrix_conj (lam v) (L v) _ _ _ _ _ (hA1 v) (hA2 v) (hC1 v)
end GlobalTheory.CompanionTheory.SwFinM
