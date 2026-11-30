-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.le_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:34.148337+00:00
-- url     : https://prove2.me/submissions/c5ca3b16-3634-48c7-b9cb-89eda47b06eb

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Theorems.hex_cb.hex_53.Thm_GlobalTheory_Amp_StabHaar_map_conj_conj
import Theorems.hex_e5.hex_93.Thm_GlobalTheory_Amp_StabHaar_haar_conj
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_Amp_StabHaar_matGroup
import Theorems.hex_ec.hex_a0.Thm_GlobalTheory_Amp_StabHaar_le_of_tendsto_conj
import Theorems.hex_0e.hex_4c.Thm_GlobalTheory_Amp_StabHaar_DD_unit
import Theorems.hex_99.hex_0f.Thm_GlobalTheory_Amp_StabHaar_DD_inv
import Theorems.hex_2c.hex_b1.Thm_GlobalTheory_Amp_StabHaar_ep_ne
import Theorems.hex_c2.hex_76.Thm_GlobalTheory_Amp_StabHaar_tendsto_DD
import Theorems.hex_7f.hex_58.Thm_GlobalTheory_Amp_StabHaar_DD_iff
import Theorems.hex_fc.hex_d4.Thm_GlobalTheory_Amp_StabHaar_tendsto_DD_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bf.hex_49.Thm_GlobalTheory_MatHaar_haar_unique_locFinite_openPos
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


section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
private theorem map_conjM_conj_smul_eq_of_map_conjM_smul_eq {R : Set (Mat k r)} (hGm : PI.IsMatGroup R) (ν : Measure (Mt k r))
    (hν : IsHaarOn R ν) {D n : Mat k r} (hD : IsUnit D.det) (hR : ∀ x, x ∈ R ↔ D⁻¹ * x * D⁻¹⁻¹ ∈ R)
    (s s' : ℝ≥0∞) (h : (s • ν).map (conjM n) = s' • ν) : (s • ν).map (conjM (D * n * D⁻¹)) = s' • ν := by
  obtain ⟨huniq, -, -⟩ := GlobalTheory.MatHaar.haar_unique_locFinite_openPos _ R ν hGm hν
  obtain ⟨c, -, -, hc⟩ := huniq _ (haar_conj D⁻¹ (Matrix.isUnit_nonsing_inv_det D hD) hR hν)
  have hback : (ν.map (conjM D⁻¹)).map (conjM D) = ν := by
    rw [map_conj_conj, Matrix.mul_nonsing_inv D hD, conj_one, Measure.map_id]
  calc (s • ν).map (conjM (D * n * D⁻¹))
      = (((s • ν).map (conjM D⁻¹)).map (conjM n)).map (conjM D) := by
        rw [map_conj_conj, map_conj_conj]
    _ = ((c • (s • ν)).map (conjM n)).map (conjM D) := by
        rw [Measure.map_smul s ν (conjM D⁻¹), hc, smul_comm s c ν]
    _ = (c • (s' • ν)).map (conjM D) := by
        rw [Measure.map_smul c (s • ν) (conjM n), h]
    _ = s' • (c • ν).map (conjM D) := by
        rw [Measure.map_smul c (s' • ν), Measure.map_smul s' ν, Measure.map_smul c ν, smul_comm c s']
    _ = s' • ν := by
        rw [← hc, hback]
end GlobalTheory.Amp.StabHaar
end

set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution (j : ℕ) {β : Fin r → ℕ} {n : Mat k r} (hn : n ∈ Nset k r) (ν : Measure (Mt k r))
    (hG : IsClosedSub k r (Set.range (rEl k r j β))) (hν : IsHaarOn (Set.range (rEl k r j β)) ν) (s s' : ℝ≥0∞)
    (h : (s • ν).map (conjM n) = s' • ν) : s ≤ s' := by
  have hGm := matGroup hG
  obtain ⟨-, hfin, hpos⟩ := GlobalTheory.MatHaar.haar_unique_locFinite_openPos _ _ ν hGm hν
  have hnull : ν {x | Matrix.of x ∉ Set.range (rEl k r j β)} = 0 := hν.2.2.1
  let U : Set (Mt k r) := Metric.ball (fun a b => (1 : Mat k r) a b) 1
  have hUo : IsOpen U := Metric.isOpen_ball
  have hUpos : 0 < ν U := hpos U hUo ⟨fun a b => (1 : Mat k r) a b, Metric.mem_ball_self one_pos, hG.2.2.1⟩
  have hRc : IsClosed {x : Mt k r | Matrix.of x ∈ Set.range (rEl k r j β)} := hG.2.1
  have hK : IsCompact (Metric.closedBall (fun a b => (1 : Mat k r) a b) 1 ∩
      {x : Mt k r | Matrix.of x ∈ Set.range (rEl k r j β)}) :=
    (isCompact_closedBall _ _).inter_right hRc
  have hUfin : ν U < ⊤ := by
    calc ν U ≤ ν (U ∩ {x : Mt k r | Matrix.of x ∈ Set.range (rEl k r j β)}) +
          ν (U \ {x : Mt k r | Matrix.of x ∈ Set.range (rEl k r j β)}) := measure_le_inter_add_sdiff _ _ _
      _ ≤ ν (Metric.closedBall (fun a b => (1 : Mat k r) a b) 1 ∩
            {x : Mt k r | Matrix.of x ∈ Set.range (rEl k r j β)}) + 0 :=
          add_le_add (measure_mono (Set.inter_subset_inter_left _ Metric.ball_subset_closedBall))
            (le_of_eq (measure_mono_null (fun x hx => hx.2) hnull))
      _ < ⊤ := by
          rw [add_zero]
          exact hfin _ hK (fun x hx => hx.2)
  have key : ∀ m, (s • ν).map (conjM (DD k r (ep m) * n * (DD k r (ep m))⁻¹)) = s' • ν := by
    intro m
    have hε := ep_ne m
    refine map_conjM_conj_smul_eq_of_map_conjM_smul_eq hGm ν hν (DD_unit hε) ?_ s s' h
    intro x
    rw [DD_inv hε]
    exact DD_iff (inv_ne_zero hε) j β x
  have hle := le_of_tendsto_conj (s • ν) U hUo (fun m => DD k r (ep m) * n * (DD k r (ep m))⁻¹)
    (tendsto_DD hn) (tendsto_DD_inv hn) ((s' • ν) U)
    (fun i => le_of_eq (congrArg (fun μ : Measure (Mt k r) => μ U) (key i)))
  simp only [Measure.smul_apply, smul_eq_mul] at hle
  first
  | exact (ENNReal.mul_le_mul_right hUpos.ne' hUfin.ne).mp hle
  | exact (ENNReal.mul_le_mul_iff_left hUpos.ne' hUfin.ne).mp hle
  | exact le_of_mul_le_mul_right hle hUpos
end GlobalTheory.Amp.StabHaar
