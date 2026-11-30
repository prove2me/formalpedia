-- Prove2me | solution 1 for GlobalTheory.DualFrame.exists_dual_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:31:49.010172+00:00
-- url     : https://prove2.me/submissions/ee64bb4f-eb26-4dd4-8d5b-72c60c18a0d7

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemLocLatIffOfFrame
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemDualSetOfMemSpan
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_DualFrame_hform_mulVec
import Theorems.hex_35.hex_cd.Thm_GlobalTheory_DualFrame_mem_dualSet_of_mem_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_97.hex_fd.Thm_GlobalTheory_OverCompare_exists_intV_mul_inclE_eq_one
import Theorems.hex_94.hex_ce.Thm_GlobalTheory_SemiLocalFrame_exists_frame_denominator
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
open scoped TensorProduct
namespace GlobalTheory.DualFrame
open NumberField IsDedekindDomain Matrix in
open scoped TensorProduct in
private theorem mulVec_mem_latticeCompletion_iff {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) {k : ℕ}
    (L : Submodule (𝓞 E) (Fin k → E)) (P : GL (Fin k) E) (c : 𝓞 F) (hc : c ∉ v.asIdeal)
    (hint : ∀ x ∈ L, ∀ i, algebraMap F E c * (((P⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E) *ᵥ x) i ∈
      (algebraMap (𝓞 E) E).range)
    (hcol : ∀ j, (fun i => algebraMap F E c * (P : Matrix (Fin k) (Fin k) E) i j) ∈ L)
    (y : Fin k → E ⊗[F] v.adicCompletion F) :
    (P : Matrix (Fin k) (Fin k) E).map (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)) *ᵥ y ∈
        _root_.GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.locLat v L ↔ ∀ i, y i ∈ _root_.Formalism.BasicNotions.intV E v := by
  obtain ⟨u, hu, huc⟩ := _root_.GlobalTheory.OverCompare.exists_intV_mul_inclE_eq_one (E := E) v c hc
  have hgen : ∀ x ∈ L, (fun i => _root_.Formalism.UG.inclE (F := F) (v.adicCompletion F) (x i)) ∈
      _root_.GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.locLat v L := by
    intro x hx
    unfold _root_.GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.locLat _root_.Formalism.UG.latS
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  have hsmul : ∀ s ∈ _root_.Formalism.BasicNotions.intV E v, ∀ z ∈ _root_.GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.locLat v L,
      (fun i => s * z i) ∈ _root_.GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.locLat v L :=
    fun s hs z hz => Submodule.smul_mem _ (⟨s, hs⟩ : _root_.Formalism.BasicNotions.intV E v) hz
  constructor
  · intro h
    have key : ∀ z ∈ _root_.GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.locLat v L, ∀ i,
        (((P⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E).map
          (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)) *ᵥ z) i ∈ _root_.Formalism.BasicNotions.intV E v := by
      intro z hz
      unfold _root_.GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.locLat _root_.Formalism.UG.latS at hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨x, hx, rfl⟩ := hw
        intro i
        obtain ⟨a, ha⟩ := hint x hx i
        have hmap := RingHom.map_mulVec (_root_.Formalism.UG.inclE (F := F) (E := E) (v.adicCompletion F))
          ((P⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E) x i
        simp only [Function.comp_def] at hmap
        rw [← hmap]
        have : _root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)
            ((((P⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E) *ᵥ x) i) =
            u * _root_.Formalism.UG.inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E a) := by
          rw [ha, map_mul]
          linear_combination (-(_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)
            ((((P⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E) *ᵥ x) i))) * huc
        rw [this]
        refine mul_mem hu ?_
        unfold _root_.Formalism.UG.inclE
        rw [Algebra.TensorProduct.includeLeftRingHom_apply]
        exact _root_.GlobalTheory.OverCompare.tmul_mem_intV a
      | zero =>
        intro i
        rw [mulVec_zero]
        exact zero_mem _
      | add a b _ _ ha hb =>
        intro i
        rw [mulVec_add]
        exact add_mem (ha i) (hb i)
      | smul s z _ hz =>
        intro i
        rw [mulVec_smul]
        exact mul_mem s.2 (hz i)
    intro i
    have hy : y = ((P⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E).map
        (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)) *ᵥ
        ((P : Matrix (Fin k) (Fin k) E).map (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)) *ᵥ y) := by
      rw [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
        one_mulVec]
    rw [hy]
    exact key _ h i
  · intro hy
    have hsum : (P : Matrix (Fin k) (Fin k) E).map (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)) *ᵥ y =
        ∑ j, fun i => (y j * u) * _root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)
          (algebraMap F E c * (P : Matrix (Fin k) (Fin k) E) i j) := by
      funext i
      simp only [mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply, map_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      linear_combination (-(y j * _root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)
        ((P : Matrix (Fin k) (Fin k) E) i j))) * huc
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ => ?_
    exact hsmul _ (mul_mem (hy j) hu) _ (hgen _ (hcol j))
end GlobalTheory.DualFrame
end

set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualFrame
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace GlobalTheory.DualFrame
namespace _root_.GlobalTheory.DualFrame
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E) (k : ℕ) (J : Matrix (Fin k) (Fin k) E) (hJ : IsUnit J.det)
    (Λ : Submodule (𝓞 E) (Fin k → E)) (hfin : Module.Finite (𝓞 E) Λ)
    (hsp : Submodule.span E (Λ : Set (Fin k → E)) = ⊤) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ B C : GL (Fin k) (E ⊗[F] v.adicCompletion F),
      _root_.Formalism.UG.cT (_root_.Formalism.UG.sigR σ (v.adicCompletion F)) (B : Matrix (Fin k) (Fin k) (E ⊗[F] v.adicCompletion F)) *
        J.map (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)) *
        (C : Matrix (Fin k) (Fin k) (E ⊗[F] v.adicCompletion F)) = 1 ∧
      (∀ y : Fin k → E ⊗[F] v.adicCompletion F,
        (B : Matrix (Fin k) (Fin k) (E ⊗[F] v.adicCompletion F)) *ᵥ y ∈ _root_.GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.locLat v Λ ↔
          ∀ i, y i ∈ _root_.Formalism.BasicNotions.intV E v) ∧
      ∀ y : Fin k → E ⊗[F] v.adicCompletion F,
        (C : Matrix (Fin k) (Fin k) (E ⊗[F] v.adicCompletion F)) *ᵥ y ∈
          _root_.GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.locLat v (Submodule.span (𝓞 E) (_root_.Formalism.BasicNotions.dualSet (σ : E →+* E) J Λ)) ↔ ∀ i, y i ∈ _root_.Formalism.BasicNotions.intV E v := by
  obtain ⟨B₀, c, hc, hint, hcol⟩ := _root_.GlobalTheory.SemiLocalFrame.exists_frame_denominator F E k Λ hfin hsp v
  set σ' : E →+* E := (σ : E →+* E) with hσ'
  have hσc : σ' (algebraMap F E c) = algebraMap F E c := σ.commutes _
  have hdet : (_root_.Formalism.UG.cT σ' (B₀ : Matrix (Fin k) (Fin k) E) * J).det ≠ 0 := by
    rw [det_mul, _root_.Formalism.UG.cT, det_transpose,
      show ((B₀ : Matrix (Fin k) (Fin k) E).map σ').det = σ' (B₀ : Matrix (Fin k) (Fin k) E).det from
        (RingHom.map_det σ' _).symm]
    exact mul_ne_zero ((map_ne_zero σ').mpr (B₀.isUnit.map Matrix.detMonoidHom).ne_zero) hJ.ne_zero
  set M : GL (Fin k) E := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet with hM
  have hMcoe : (M : Matrix (Fin k) (Fin k) E) = _root_.Formalism.UG.cT σ' (B₀ : Matrix (Fin k) (Fin k) E) * J := rfl
  have hconj : ∀ e : E, _root_.Formalism.UG.sigR σ (v.adicCompletion F) (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F) e) =
      _root_.Formalism.UG.inclE (F := F) (v.adicCompletion F) (σ' e) := by
    intro e
    simp [_root_.Formalism.UG.sigR, _root_.Formalism.UG.inclE, hσ']
  refine ⟨Matrix.GeneralLinearGroup.map (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)) B₀,
    Matrix.GeneralLinearGroup.map (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)) M⁻¹, ?_, ?_, ?_⟩
  · change _root_.Formalism.UG.cT (_root_.Formalism.UG.sigR σ (v.adicCompletion F))
        ((B₀ : Matrix (Fin k) (Fin k) E).map (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F))) *
        J.map (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)) *
        (((M⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E)).map (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)) = 1
    have hT : _root_.Formalism.UG.cT (_root_.Formalism.UG.sigR σ (v.adicCompletion F))
        ((B₀ : Matrix (Fin k) (Fin k) E).map (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F))) =
        (_root_.Formalism.UG.cT σ' (B₀ : Matrix (Fin k) (Fin k) E)).map (_root_.Formalism.UG.inclE (F := F) (v.adicCompletion F)) := by
      simp only [_root_.Formalism.UG.cT, transpose_map, Matrix.map_map]
      congr 2
    rw [hT, ← Matrix.map_mul, ← Matrix.map_mul, ← hMcoe, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · exact mulVec_mem_latticeCompletion_iff v Λ B₀ c hc hint hcol
  · refine mulVec_mem_latticeCompletion_iff v _ M⁻¹ c hc ?_ ?_
    · intro y hy i
      have hyd := _root_.GlobalTheory.DualFrame.mem_dualSet_of_mem_span σ' J Λ hy
      have hx : (fun l => algebraMap F E c * (B₀ : Matrix (Fin k) (Fin k) E) l i) =
          (B₀ : Matrix (Fin k) (Fin k) E) *ᵥ Pi.single i (algebraMap F E c) := by
        funext l
        simp [mulVec_single, mul_comm]
      have hval := hyd _ (hcol i)
      rw [hx, _root_.GlobalTheory.DualFrame.hform_mulVec] at hval
      have hfun : (fun l => σ' ((Pi.single i (algebraMap F E c) : Fin k → E) l)) =
          (Pi.single i (algebraMap F E c) : Fin k → E) := by
        funext l
        by_cases hl : l = i
        · subst hl
          simp [hσc]
        · simp [hl]
      rw [hfun, single_dotProduct, ← hMcoe] at hval
      rwa [inv_inv]
    · intro j
      refine Submodule.subset_span ?_
      intro x hx
      set u := ((B₀⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E) *ᵥ x with hu
      have hxu : x = (B₀ : Matrix (Fin k) (Fin k) E) *ᵥ u := by
        rw [hu, mulVec_mulVec, Units.mul_inv, one_mulVec]
      have hw : (fun i => algebraMap F E c * ((M⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E) i j) =
          ((M⁻¹ : GL (Fin k) E) : Matrix (Fin k) (Fin k) E) *ᵥ Pi.single j (algebraMap F E c) := by
        funext l
        simp [mulVec_single, mul_comm]
      obtain ⟨a, ha⟩ := hint x hx j
      rw [hxu, hw, _root_.GlobalTheory.DualFrame.hform_mulVec, ← hMcoe, mulVec_mulVec, Units.mul_inv, one_mulVec,
        dotProduct_single, ← hσc, ← map_mul, mul_comm, ← ha]
      exact ⟨⟨σ' a, (RingOfIntegers.isIntegral_coe a).map σ'.toIntAlgHom⟩, rfl⟩
end _root_.GlobalTheory.DualFrame
end GlobalTheory.DualFrame
