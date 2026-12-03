-- Prove2me | solution 1 for GlobalTheory.AlgFormsFin.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:05:47.447997+00:00
-- url     : https://prove2.me/submissions/a005ff2d-47c0-4634-8b2d-655a491c2506

import Mathlib
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Theorems.hex_ab.hex_f9.Thm_GlobalTheory_AlgFormsFin_exists_class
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
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AlgFormsFin
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
local notation3 "L⁺" => NumberField.maximalRealSubfield L
namespace GlobalTheory.AlgFormsFin
theorem _root_.solution {N : ℕ} (hN : 0 < N) : ∃ J : Finset (GAf L n), ∀ u ∈ ReciprocityTheory.Aut.Umax L n,
    ∃ j ∈ J, ∃ κ, Formalism.L2.NG.Cong L n N κ ∧ u = j * κ := by
  classical
  obtain ⟨Q, hQ, c, hc⟩ := exists_class L hN
  let φ : GAf L n → Fin n → Fin n → Q := fun g i j => c ((g.1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL L)) i j)
  let rep : (Fin n → Fin n → Q) → GAf L n := fun q =>
    if h : ∃ u ∈ ReciprocityTheory.Aut.Umax L n, φ u = q then h.choose else 1
  have hfin : Fintype (Fin n → Fin n → Q) := Fintype.ofFinite _
  refine ⟨Finset.univ.image rep, fun u hu => ?_⟩
  have hex : ∃ w ∈ ReciprocityTheory.Aut.Umax L n, φ w = φ u := ⟨u, hu, rfl⟩
  have hrep : rep (φ u) = hex.choose := dif_pos hex
  obtain ⟨hj, hφ⟩ := hex.choose_spec
  rw [← hrep] at hj hφ
  set j := rep (φ u) with hjdef
  refine ⟨j, Finset.mem_image.2 ⟨φ u, Finset.mem_univ _, rfl⟩, j⁻¹ * u, ⟨mul_mem (inv_mem hj) hu, ?_⟩, by simp⟩
  intro a b
  have hdiff : ∀ k, ∃ r ∈ ReciprocityTheory.Aut.ALint L, (u.1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL L)) k b -
      (j.1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL L)) k b = (N : ReciprocityTheory.Aut.AL L) * r := fun k =>
    hc _ (hu k b) _ (hj k b) (congrFun (congrFun hφ k) b).symm
  choose r hr e using hdiff
  have hinv : (((j⁻¹ : GAf L n)).1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL L)) * (j.1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL L)) = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  have hmat : (((j⁻¹ * u : GAf L n)).1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL L)) - 1 =
      (((j⁻¹ : GAf L n)).1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL L)) *
        ((u.1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL L)) - (j.1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL L))) := by
    rw [Matrix.mul_sub, hinv, Subgroup.coe_mul, Units.val_mul]
  refine ⟨∑ k, (((j⁻¹ : GAf L n)).1 : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL L)) a k * r k,
    sum_mem fun k _ => mul_mem (inv_mem hj a k) (hr k), ?_⟩
  have := congrFun (congrFun hmat a) b
  rw [Matrix.sub_apply, Matrix.mul_apply] at this
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.sub_apply, e k]
  ring
end GlobalTheory.AlgFormsFin
