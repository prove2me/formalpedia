-- Prove2me | solution 1 for GlobalTheory.TwistDet.det_eq_mul_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:48:34.654823+00:00
-- url     : https://prove2.me/submissions/a4a3026d-154f-406b-8d6d-4a851639ddc5

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_2b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DvdTraceOfBalancedTensor
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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



set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.IntegralHeckeForms Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
open Polynomial
namespace GlobalTheory.TwistDet
theorem _root_.solution {k ι : Type} [Field k] (n r e : ℕ) (t : ℕ → Matrix (Fin n) (Fin n) k) (q : ι)
    (he : (e : k) ≠ 0) :
    ∃ (w : MvPolynomial ι k) (ν : ℕ), w.coeff 0 ≠ 0 ∧ ν ≤ r * n ∧
      (1 + ∑ m ∈ Finset.Icc 1 r, ((1 + MvPolynomial.X q : MvPolynomial ι k) ^ e) ^ m •
        (t m).map MvPolynomial.C).det = w * MvPolynomial.X q ^ ν := by
  let A : Matrix (Fin n) (Fin n) k[X] := 1 + ∑ m ∈ Finset.Icc 1 r, (X : k[X]) ^ m • (t m).map C
  have hA : ∀ (S : Type) [CommRing S] [Algebra k S] (y : S), aeval y A.det =
      (1 + ∑ m ∈ Finset.Icc 1 r, y ^ m • (t m).map (algebraMap k S)).det := by
    intro S _ _ y
    rw [AlgHom.map_det]
    congr 1
    ext a c
    simp [A, Matrix.one_apply, Matrix.sum_apply, apply_ite]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h0 : A.det ≠ 0 := by
    intro h
    have := hA k 0
    rw [h, map_zero, Finset.sum_eq_zero (fun m hm => by
      rw [zero_pow (by have := (Finset.mem_Icc.1 hm).1; omega), zero_smul])] at this
    simp at this
  have hd : A.det.natDegree ≤ r * n := by
    have hent : ∀ a c, (A a c).natDegree ≤ r := by
      intro a c
      simp only [A, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [Matrix.one_apply]; split_ifs <;> simp
      · refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_mul_C_le _ _).trans ?_
        rw [natDegree_X_pow]; exact (Finset.mem_Icc.1 hm).2
    rw [Matrix.det_apply']
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
    rw [natDegree_intCast, zero_add]
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun a _ => hent _ _).trans ?_)
    simp [mul_comm]
  obtain ⟨p, hp, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.det h0 1
  set ν := rootMultiplicity 1 A.det
  have hν : ν ≤ r * n := by
    refine le_trans ?_ hd
    have := natDegree_le_of_dvd (pow_rootMultiplicity_dvd A.det 1) h0
    rwa [natDegree_pow, natDegree_X_sub_C, mul_one] at this
  let s : MvPolynomial ι k := ∑ i ∈ Finset.range e, (1 + MvPolynomial.X q) ^ i
  have hs : (1 + MvPolynomial.X q : MvPolynomial ι k) ^ e - 1 = s * MvPolynomial.X q := by
    rw [← geom_sum_mul]; simp [s]
  refine ⟨s ^ ν * aeval ((1 + MvPolynomial.X q : MvPolynomial ι k) ^ e) p, ν, ?_, hν, ?_⟩
  · rw [← MvPolynomial.constantCoeff_eq, map_mul, map_pow]
    refine mul_ne_zero (pow_ne_zero _ (by simpa [s] using he)) ?_
    have : MvPolynomial.constantCoeff (aeval ((1 + MvPolynomial.X q : MvPolynomial ι k) ^ e) p) = p.eval 1 := by
      have := aeval_algHom_apply (MvPolynomial.aeval (R := k) (fun _ : ι => (0 : k)))
        ((1 + MvPolynomial.X q : MvPolynomial ι k) ^ e) p
      simpa using this.symm
    rw [this]
    exact fun h => hnd (dvd_iff_isRoot.2 h)
  · have := hA _ ((1 + MvPolynomial.X q : MvPolynomial ι k) ^ e)
    rw [MvPolynomial.algebraMap_eq] at this
    rw [← this, hp, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_one, hs]
    ring
end GlobalTheory.TwistDet
