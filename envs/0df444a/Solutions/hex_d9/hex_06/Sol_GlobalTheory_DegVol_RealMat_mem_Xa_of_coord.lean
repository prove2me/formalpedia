-- Prove2me | solution 1 for GlobalTheory.DegVol.RealMat.mem_Xa_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:40:56.068411+00:00
-- url     : https://prove2.me/submissions/23f5d6c9-7238-4e49-b61d-eb5d5b2c71ee

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Theorems.hex_4f.hex_0c.Thm_GlobalTheory_DegVol_RealMat_herm_smul_left
import Theorems.hex_be.hex_af.Thm_GlobalTheory_DegVol_RealMat_phi_sum
import Theorems.hex_04.hex_ef.Thm_GlobalTheory_DegVol_RealMat_phi_inj
import Theorems.hex_aa.hex_ac.Thm_GlobalTheory_DegVol_RealMat_exists_dual
import Theorems.hex_08.hex_e1.Thm_GlobalTheory_DegVol_RealMat_herm_sum_left
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.RealMat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {k r : ℕ} {σ : K →+* ℂ} {Φ : V → Fin (2 * r + k + 1) → ℂ}
variable {F : FlagD H r} {t : Fin r → ℂ}
namespace GlobalTheory.DegVol.RealMat
theorem _root_.solution (h : IsReal H k r σ Φ) (ht : ∀ a, t a ≠ 0)
    (he : ∀ a, Φ (F.e a.castSucc) = t a • bvec (eI k r a)) {a : ℕ} (har : a ≤ r) {y : V}
    (hy : ∀ i : Fin (2 * r + k + 1), a ≤ i.val → Φ y i = 0) : y ∈ F.Xa a := by
  obtain ⟨f, hf⟩ := exists_dual F
  have hf' : ∀ a b, H.B (F.e b.castSucc) (f a) = if a = b then 1 else 0 := fun a b => by
    rw [← H.herm, hf]; split_ifs <;> simp
  have h1 : Φ y = ∑ b : Fin r, (Φ y (eI k r b) / t b) • Φ (F.e b.castSucc) := by
    funext i
    simp only [he, smul_smul, div_mul_cancel₀ _ (ht _), Finset.sum_apply, Pi.smul_apply, bvec, smul_eq_mul]
    by_cases hi : i.val < r
    · have e : eI k r ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · rw [e]; simp
      · intro b _ hb
        have : i ≠ eI k r b := fun e' => hb (Fin.ext (congrArg Fin.val e').symm)
        simp [this]
      · simp
    · rw [hy i (by omega)]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      have : i ≠ eI k r b := fun e' => hi (by rw [e']; exact b.2)
      simp [this]
  have h2 : ∀ b, σ (H.B y (f b)) = Φ y (eI k r b) / t b := fun b => by
    rw [← h.2.2.1]
    conv_lhs => rw [h1]
    rw [herm_sum_left]
    simp [herm_smul_left, h.2.2.1, hf', apply_ite σ]
  have h3 : y = ∑ b : Fin r, H.B y (f b) • F.e b.castSucc := by
    apply phi_inj h
    rw [phi_sum h, h1]
    exact Finset.sum_congr rfl fun b _ => by rw [h.2.1, h2]
  rw [h3]
  refine Submodule.sum_mem _ fun b _ => ?_
  by_cases hb : b.val < a
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  · have : H.B y (f b) = 0 := σ.injective (by rw [h2, hy _ (by simp only [eI]; omega)]; simp)
    rw [this, zero_smul]; exact Submodule.zero_mem _
end GlobalTheory.DegVol.RealMat
