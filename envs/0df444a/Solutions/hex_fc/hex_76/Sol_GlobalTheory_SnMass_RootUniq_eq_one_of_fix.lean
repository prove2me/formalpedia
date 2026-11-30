-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.eq_one_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:13.799539+00:00
-- url     : https://prove2.me/submissions/a6e80edc-191d-4e4f-8990-2d533eda80da

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_f7.hex_53.Thm_GlobalTheory_SnMass_RootUniq_F_row
import Theorems.hex_4a.hex_bc.Thm_GlobalTheory_SnMass_RootUniq_FH_row
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_76.hex_0d.Thm_Formalism_QuantumDeterminants_fvec_apply_ge
import Theorems.hex_86.hex_64.Thm_Formalism_QuantumDeterminants_gGram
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
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
variable {k r : ℕ}
namespace GlobalTheory.SnMass.RootUniq
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {g c : Mat k r}
    (hg : g ∈ GG k r) (hG : Gf k r z z' g ≠ 0) (hc : c ∈ Nset k r) (h1 : c * Fm k r z = Fm k r z)
    (h2 : c * (g * Fm k r z') = g * Fm k r z') : c = 1 := by
  set A := Matrix.fromCols (Fm k r z) (g * Fm k r z') with hA
  have hgram : gramM k r z z' g = Aᴴ * Hpk k r * A := by
    have hv : ∀ j, gramVec k r z z' g j = fun i => A i j := by
      rintro (j | j) <;> rfl
    ext i j
    unfold gramM herm
    rw [hv, hv, Matrix.mul_assoc]
    rfl
  have hdet : IsUnit (Aᴴ * Hpk k r * A).det := by
    rw [← hgram]
    refine Ne.isUnit fun h => hG ?_
    have := gGram k r z z' hz hz' g hg
    rw [h, mul_zero] at this
    exact_mod_cast this
  have hcA : c * A = A := by rw [hA, Matrix.mul_fromCols, h1, h2]
  have hcU : cᴴ * Hpk k r * c = Hpk k r := hc.1
  have h3 : Aᴴ * Hpk k r * (c - 1) = 0 := by
    have : Aᴴ * Hpk k r * c = Aᴴ * Hpk k r := by
      calc Aᴴ * Hpk k r * c = (c * A)ᴴ * Hpk k r * c := by rw [hcA]
        _ = Aᴴ * (cᴴ * Hpk k r * c) := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hcU]
    rw [Matrix.mul_sub, this, Matrix.mul_one, sub_self]
  set Q : Mat k r := 1 - A * ((Aᴴ * Hpk k r * A)⁻¹ * (Aᴴ * Hpk k r)) with hQ
  have h4 : Aᴴ * Hpk k r * Q = 0 := by
    rw [hQ, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hdet, Matrix.mul_one, sub_self]
  have h5 : (c - 1) * Q = c - 1 := by
    rw [hQ, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.sub_mul c 1 A, hcA]
    simp
  have h6 : ∀ i j, r + k < i.val → Q i j = 0 := fun i j hi => by
    have hi2 := i.2
    have := congrFun (congrFun h4 (Sum.inl (Fin.castSucc ⟨2 * r + k - i.val, by omega⟩))) j
    rw [hA, conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul, Matrix.fromRows_mul,
      Matrix.fromRows_apply_inl, FH_row] at this
    rw [← show esI k r ⟨2 * r + k - i.val, by omega⟩ = i from Fin.ext (by simp only [esI]; omega)]
    exact this
  have h7 : ∀ i j, r ≤ i.val → (c - 1) i j = 0 := fun i j hi => by
    rw [← h5, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : r + k < l.val
    · rw [h6 l j hl, mul_zero]
    · have : (c - 1) i l = 0 := by
        rw [Matrix.sub_apply, Matrix.one_apply, sub_eq_zero]
        by_cases hl2 : l.val < r
        · exact hc.2.1 ⟨l.val, hl2⟩ i (by simp only; omega)
        · exact hc.2.2 i l (by omega) (by omega) hi
      rw [this, zero_mul]
  let T : Matrix (Fin (r + 1)) (Fin (2 * r + k + 1)) ℂ := Matrix.of fun a j =>
    if h : a.val < r then (c - 1) (eI k r ⟨a.val, h⟩) j else 0
  have h8 : c - 1 = A * Matrix.fromRows T (0 : Matrix (Fin (r + 1)) (Fin (2 * r + k + 1)) ℂ) := by
    rw [hA, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
    ext i j
    by_cases hi : i.val < r
    · rw [F_row hz _ _ hi]
      simp only [T, Matrix.of_apply, dif_pos hi]
      rfl
    · rw [h7 i j (by omega), Matrix.mul_apply]
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      simp only [Fm, Matrix.of_apply]
      rw [fvec_apply_ge z _ i (by omega)]
      split_ifs with hl
      · simp only [T, Matrix.of_apply]
        rw [dif_neg (by omega), mul_zero]
      · rw [zero_mul]
  rw [h8, ← Matrix.mul_assoc] at h3
  have h9 : Matrix.fromRows T (0 : Matrix (Fin (r + 1)) (Fin (2 * r + k + 1)) ℂ) = 0 := by
    rw [← Matrix.nonsing_inv_mul_cancel_left _ (Matrix.fromRows T 0) hdet, h3, Matrix.mul_zero]
  rw [h9, Matrix.mul_zero, sub_eq_zero] at h8
  exact h8
end GlobalTheory.SnMass.RootUniq
