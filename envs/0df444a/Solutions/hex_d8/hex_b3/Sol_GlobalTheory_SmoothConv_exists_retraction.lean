-- Prove2me | solution 1 for GlobalTheory.SmoothConv.exists_retraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:44:37.986344+00:00
-- url     : https://prove2.me/submissions/5b536439-0c04-4754-8cef-227a99e3133d

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
import Theorems.hex_9d.hex_2a.Thm_GlobalTheory_SmoothConv_EntrySmoothAt_add
import Theorems.hex_4b.hex_7a.Thm_GlobalTheory_SmoothConv_adj_skew
import Theorems.hex_c6.hex_01.Thm_GlobalTheory_SmoothConv_inUJ_cay
import Theorems.hex_d0.hex_87.Thm_GlobalTheory_SmoothConv_skew_cay
import Theorems.hex_70.hex_11.Thm_GlobalTheory_SmoothConv_cay_cay
import Theorems.hex_65.hex_8e.Thm_GlobalTheory_SmoothConv_EntrySmoothAt_skew
import Theorems.hex_42.hex_26.Thm_GlobalTheory_SmoothConv_EntrySmoothAt_cay
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ca.hex_71.Thm_Formalism_REAL_uJEmb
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SmoothConv
namespace GlobalTheory.SmoothConv
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (x : UJ ε) :
    ∃ ρ : (Fin n → Fin n → ℂ) → UJ ε, ∀ᶠ Y in 𝓝 (fun i j => uMat x i j),
      EntrySmoothAt (fun Z => uMat (ρ Z)) Y ∧ ∀ g : UJ ε, (fun i j => uMat g i j) = Y → ρ Y = g := by
  classical
  obtain ⟨hemb, hrange⟩ := uJEmb n ε
  let t : (Fin n → Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun Y => uMat x⁻¹ * Matrix.of Y
  have ht : ∀ Y, EntrySmoothAt t Y := fun Y =>
    (EntrySmoothAt.const _).mul fun i j => by simp only [Matrix.of_apply]; fun_prop
  have htg : ∀ g : UJ ε, t (fun i j => uMat g i j) = uMat (x⁻¹ * g) := fun g => rfl
  have htx : t (fun i j => uMat x i j) = 1 := by rw [htg, inv_mul_cancel]; rfl
  have hx1 : (1 + t (fun i j => uMat x i j)).det ≠ 0 := by
    rw [htx, ← two_smul ℂ, Matrix.det_smul]; simp
  have hx2 : (1 + skew ε (cay (t (fun i j => uMat x i j)))).det ≠ 0 := by
    rw [htx]; simp [cay, skew, adj]
  have hev : ∀ᶠ Y in 𝓝 (fun i j => uMat x i j), (1 + t Y).det ≠ 0 ∧ (1 + skew ε (cay (t Y))).det ≠ 0 :=
    (((EntrySmoothAt.const 1).add (ht _)).det.continuousAt.eventually_ne hx1).and
      (((EntrySmoothAt.const 1).add (((ht _).cay hx1).skew ε)).det.continuousAt.eventually_ne hx2)
  have hex : ∀ Y, (1 + skew ε (cay (t Y))).det ≠ 0 → ∃ u : UJ ε, uMat u = cay (skew ε (cay (t Y))) := by
    intro Y hY
    have : cay (skew ε (cay (t Y))) ∈ {g | inUJ ε g} := inUJ_cay ε (adj_skew ε _) hY
    rw [← hrange] at this
    exact this
  let r : (Fin n → Fin n → ℂ) → UJ ε := fun Y =>
    if h : (1 + skew ε (cay (t Y))).det ≠ 0 then (hex Y h).choose else 1
  have hr : ∀ Y, (1 + skew ε (cay (t Y))).det ≠ 0 → uMat (r Y) = cay (skew ε (cay (t Y))) := by
    intro Y hY
    simp only [r, dif_pos hY]
    exact (hex Y hY).choose_spec
  refine ⟨fun Y => x * r Y, ?_⟩
  filter_upwards [hev.eventually_nhds] with Y hY
  have hY0 := hY.self_of_nhds
  constructor
  · have h1 : EntrySmoothAt (fun Z => uMat x * cay (skew ε (cay (t Z)))) Y :=
      (EntrySmoothAt.const _).mul (((((ht Y).cay hY0.1).skew ε)).cay hY0.2)
    intro i j
    refine (h1 i j).congr_of_eventuallyEq ?_
    filter_upwards [hY] with Z hZ
    rw [← hr Z hZ.2]; rfl
  · rintro g rfl
    have h1 := hr _ hY0.2
    have h2 := hY0.1
    rw [htg] at h1 h2
    rw [skew_cay ε (x⁻¹ * g).2 h2, cay_cay h2] at h1
    have h3 : r (fun i j => uMat g i j) = x⁻¹ * g := hemb.injective h1
    rw [h3, mul_inv_cancel_left]
end GlobalTheory.SmoothConv
