-- Prove2me | solution 1 for GlobalTheory.detfix_unitary_transvection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:24:11.446708+00:00
-- url     : https://prove2.me/submissions/2cec158c-0884-4248-a461-7201c89401b7

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_8e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruencePrescribedDet
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
    (τ : R →+* R) (H : Matrix n n R) (e : n → R) (p u s : R) (k : ℕ)
    (hτ : ∀ a, τ (τ a) = a) (hH : Formalism.UG.cT τ H = H) (ha : IsUnit (Formalism.UG.hform τ H e e))
    (hu : u * τ u = 1) (hu1 : u = 1 + p ^ (k + 1) * s) :
    ∃ g M : Matrix n n R, Formalism.UG.cT τ g * H * g = H ∧ g.det = u ∧ g = 1 + p ^ (k + 1) • M := by
  have hHij : ∀ i j, τ (H j i) = H i j := fun i j => by
    have := congrFun (congrFun hH i) j
    simpa [Formalism.UG.cT] using this
  set a := Formalism.UG.hform τ H e e with ha_def
  obtain ⟨b, hab⟩ : ∃ b, a * b = 1 := ⟨ha.unit⁻¹.1, ha.mul_val_inv⟩
  have hτa : τ a = a := by
    simp only [ha_def, Formalism.UG.hform, map_sum, map_mul, hτ, hHij]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hτb : τ b = b := by
    have h1 : a * τ b = 1 := by rw [← hτa, ← map_mul, hab, map_one]
    calc τ b = (b * a) * τ b := by rw [mul_comm b a, hab, one_mul]
      _ = b := by rw [mul_assoc, h1, mul_one]
  set r : n → R := fun j => ∑ i, τ (e i) * H i j with hr
  have hre : r ⬝ᵥ e = a := by
    simp only [dotProduct, hr, ha_def, Formalism.UG.hform, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hτr : ∀ i, τ (r i) = ∑ l, H i l * e l := fun i => by
    simp only [hr, map_sum, map_mul, hτ, hHij]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  set X : Matrix n n R := vecMulVec e r with hX
  have hXH : Formalism.UG.cT τ X * H = H * X := by
    ext i j
    simp only [Formalism.UG.cT, mul_apply, transpose_apply, map_apply, hX, vecMulVec_apply, map_mul]
    rw [hτr i]
    simp only [hr, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have hXX : X * X = a • X := by
    rw [hX, vecMulVec_mul_vecMulVec, hre]
    ext i j; simp [vecMulVec_apply]; ring
  set c := (u - 1) * b with hc
  have hcT : Formalism.UG.cT τ (1 + c • X) = 1 + τ c • Formalism.UG.cT τ X := by
    ext i j
    simp [Formalism.UG.cT, one_apply, eq_comm]
  have hkey : c + τ c + τ c * c * a = 0 := by
    have hτu : τ u - 1 = τ (u - 1) := by simp
    rw [hc, map_mul, hτb]
    have : (u - 1) * b + (τ u - 1) * b + (τ u - 1) * b * ((u - 1) * b) * a
        = b * (u * τ u - 1) + (τ u - 1) * (u - 1) * b * (a * b - 1) := by ring
    rw [map_sub, map_one, this, hu, hab]; ring
  refine ⟨1 + c • X, (s * b) • X, ?_, ?_, ?_⟩
  · rw [hcT]
    have : (1 + τ c • Formalism.UG.cT τ X) * H * (1 + c • X)
        = H + (c + τ c + τ c * c * a) • (H * X) := by
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        hXH, smul_smul, add_smul]
      rw [Matrix.mul_assoc H X X, hXX, Matrix.mul_smul, smul_smul]
      rw [mul_comm c (τ c)]; abel
    rw [this, hkey, zero_smul, add_zero]
  · rw [hX, ← vecMulVec_smul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
      smul_dotProduct, hre, smul_eq_mul, hc]
    calc 1 + (u - 1) * b * a = 1 + (u - 1) * (a * b) := by ring
      _ = u := by rw [hab]; ring
  · rw [smul_smul, hc, hu1]; congr 2; ring
end GlobalTheory
