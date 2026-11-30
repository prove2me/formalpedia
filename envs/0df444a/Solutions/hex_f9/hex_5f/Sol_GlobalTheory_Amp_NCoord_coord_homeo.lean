-- Prove2me | solution 1 for GlobalTheory.Amp.NCoord.coord_homeo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:26:21.765954+00:00
-- url     : https://prove2.me/submissions/4e07895c-af4b-465b-9245-eea38971407e

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Theorems.hex_ef.hex_bf.Thm_GlobalTheory_Amp_NCoord_cOf_coord
import Theorems.hex_82.hex_b3.Thm_GlobalTheory_Amp_NCoord_exists_coord
import Theorems.hex_33.hex_bc.Thm_GlobalTheory_Amp_NCoord_cont_uEmb
import Theorems.hex_7f.hex_10.Thm_GlobalTheory_Amp_NCoord_cont_pOf
import Theorems.hex_03.hex_05.Thm_GlobalTheory_Amp_NCoord_cont_cOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d8.hex_a3.Thm_GlobalTheory_Amp_Rad_radical
import Theorems.hex_74.hex_08.Thm_GlobalTheory_Amp_Rad_skewM_skew
import Theorems.hex_d6.hex_1f.Thm_GlobalTheory_Amp_UEmb_upper_mem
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
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.NCoord
variable {k r : ℕ}
private theorem eI_val_flag_measures (a : Fin r) : (eI k r a).val = a.val := by
  simp [eI]
private theorem mul_mem_Nset {a b : Mat k r} (ha : a ∈ Nset k r) (hb : b ∈ Nset k r) :
    a * b ∈ Nset k r := by
  obtain ⟨ha0, ha1, ha2⟩ := ha
  obtain ⟨hb0, hb1, hb2⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · show (a * b)ᴴ * Hpk k r * (a * b) = Hpk k r
    have ha0' : aᴴ * Hpk k r * a = Hpk k r := ha0
    have hb0' : bᴴ * Hpk k r * b = Hpk k r := hb0
    rw [conjTranspose_mul]
    calc bᴴ * aᴴ * Hpk k r * (a * b) = bᴴ * (aᴴ * Hpk k r * a) * b := by simp only [Matrix.mul_assoc]
      _ = Hpk k r := by rw [ha0', hb0']
  · intro c i hci
    rw [Matrix.mul_apply, Finset.sum_eq_single (eI k r c)]
    · rw [hb1 c _ (by rw [eI_val_flag_measures]), if_pos rfl, mul_one]
      exact ha1 c i hci
    · intro l _ hl
      by_cases hlc : c.val ≤ l.val
      · rw [hb1 c l hlc, if_neg hl, mul_zero]
      · have hlr : l.val < r := by have := c.2; omega
        have hle : eI k r ⟨l.val, hlr⟩ = l := Fin.ext (eI_val_flag_measures _)
        have hx := ha1 ⟨l.val, hlr⟩ i (by show l.val ≤ i.val; omega)
        rw [hle] at hx
        rw [hx, if_neg (by intro h; rw [h] at hci; omega), zero_mul]
    · simp
  · intro i j hj1 hj2 hi
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [hb2 j j hj1 hj2 hj1, if_pos rfl, mul_one]
      exact ha2 i j hj1 hj2 hi
    · intro l _ hl
      by_cases hlr : r ≤ l.val
      · rw [hb2 l j hj1 hj2 hlr, if_neg hl, mul_zero]
      · have hlr' : l.val < r := by omega
        have hle : eI k r ⟨l.val, hlr'⟩ = l := Fin.ext (eI_val_flag_measures _)
        have hx := ha1 ⟨l.val, hlr'⟩ i (by show l.val ≤ i.val; omega)
        rw [hle] at hx
        rw [hx, if_neg (by intro h; rw [h] at hi; omega), zero_mul]
    · simp
private theorem pOf_mem_Nset (q : PPar k r) : pOf k r q ∈ Nset k r :=
  (((Rad.radical k r).1 q.1 (skewM q.2.1 q.2.2)).2.2.2 (Rad.skewM_skew _ _)).1
end GlobalTheory.Amp.NCoord
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NCoord
variable {k r : ℕ}
namespace GlobalTheory.Amp.NCoord
theorem _root_.solution : ∀ k r : ℕ, Set.BijOn (fun q : (UT r → ℂ) × PPar k r => uEmb k r (upper q.1) * pOf k r q.2) Set.univ (Nset k r) ∧ Continuous (fun q : (UT r → ℂ) × PPar k r => uEmb k r (upper q.1) * pOf k r q.2) ∧ ∃ c : Mat k r → (UT r → ℂ) × PPar k r, Continuous c ∧ ∀ q : (UT r → ℂ) × PPar k r, c (uEmb k r (upper q.1) * pOf k r q.2) = q := by
  intro k r
  refine ⟨⟨fun q _ => ?_, fun q _ q' _ h => ?_, fun n hn => ?_⟩, ?_, cOf, cont_cOf k r, cOf_coord⟩
  · exact mul_mem_Nset (UEmb.upper_mem q.1) (pOf_mem_Nset q.2)
  · calc q = cOf (uEmb k r (upper q.1) * pOf k r q.2) := (cOf_coord q).symm
      _ = cOf (uEmb k r (upper q'.1) * pOf k r q'.2) := congrArg cOf h
      _ = q' := cOf_coord q'
  · obtain ⟨q, hq⟩ := exists_coord hn
    exact ⟨q, Set.mem_univ _, hq⟩
  · exact ((cont_uEmb k r).comp continuous_fst).mul ((cont_pOf k r).comp continuous_snd)
end GlobalTheory.Amp.NCoord
