-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.range_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:15:31.19084+00:00
-- url     : https://prove2.me/submissions/2f2b055d-4016-4eac-80e1-f48bf29d0dc3

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Theorems.hex_0e.hex_4c.Thm_GlobalTheory_Amp_StabHaar_DD_unit
import Theorems.hex_2c.hex_b1.Thm_GlobalTheory_Amp_StabHaar_ep_ne
import Theorems.hex_c2.hex_76.Thm_GlobalTheory_Amp_StabHaar_tendsto_DD
import Theorems.hex_7f.hex_58.Thm_GlobalTheory_Amp_StabHaar_DD_iff
import Theorems.hex_fc.hex_d4.Thm_GlobalTheory_Amp_StabHaar_tendsto_DD_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
private theorem DD_conj_conj_mem_range_rEl_of_conj_mem (j : ℕ) {β β' : Fin r → ℕ} {n : Mat k r}
    (h : ∀ x ∈ Set.range (rEl k r j β), n * x * n⁻¹ ∈ Set.range (rEl k r j β')) {ε : ℝ} (hε : ε ≠ 0)
    {x : Mat k r} (hx : x ∈ Set.range (rEl k r j β)) :
    DD k r ε * n * (DD k r ε)⁻¹ * x * (DD k r ε * n * (DD k r ε)⁻¹)⁻¹ ∈ Set.range (rEl k r j β') := by
  have hu : IsUnit (DD k r ε).det := DD_unit hε
  have hy : (DD k r ε)⁻¹ * x * DD k r ε ∈ Set.range (rEl k r j β) := by
    rw [DD_iff hε j β]
    have e : DD k r ε * ((DD k r ε)⁻¹ * x * DD k r ε) * (DD k r ε)⁻¹ = x := by
      simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    rw [e]; exact hx
  have h2 := (DD_iff hε j β' _).mp (h _ hy)
  have e2 : DD k r ε * (n * ((DD k r ε)⁻¹ * x * DD k r ε) * n⁻¹) * (DD k r ε)⁻¹ =
      DD k r ε * n * (DD k r ε)⁻¹ * x * (DD k r ε * n * (DD k r ε)⁻¹)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu]
    simp only [Matrix.mul_assoc]
  rw [← e2]; exact h2
end GlobalTheory.Amp.StabHaar
end

set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution (j : ℕ) {β β' : Fin r → ℕ} {n : Mat k r} (hn : n ∈ Nset k r)
    (hcl : IsClosed (Set.range (rEl k r j β')))
    (h : ∀ x ∈ Set.range (rEl k r j β), n * x * n⁻¹ ∈ Set.range (rEl k r j β')) :
    Set.range (rEl k r j β) ⊆ Set.range (rEl k r j β') := by
  intro x hx
  have hmem : ∀ m, DD k r (ep m) * n * (DD k r (ep m))⁻¹ * x * (DD k r (ep m) * n * (DD k r (ep m))⁻¹)⁻¹ ∈
      Set.range (rEl k r j β') := fun m => DD_conj_conj_mem_range_rEl_of_conj_mem j h (ep_ne m) hx
  have ht : Tendsto (fun m => DD k r (ep m) * n * (DD k r (ep m))⁻¹ * x *
      (DD k r (ep m) * n * (DD k r (ep m))⁻¹)⁻¹) atTop (𝓝 (1 * x * 1)) :=
    ((tendsto_DD hn).mul tendsto_const_nhds).mul (tendsto_DD_inv hn)
  rw [Matrix.one_mul, Matrix.mul_one] at ht
  exact hcl.mem_of_tendsto ht (Filter.Eventually.of_forall hmem)
end GlobalTheory.Amp.StabHaar
