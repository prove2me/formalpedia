-- Prove2me | solution 1 for GlobalTheory.GLm.indV_indR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:53.487233+00:00
-- url     : https://prove2.me/submissions/13c5adb4-7297-438c-92dd-be4ac3b1f391

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
import Theorems.hex_82.hex_4b.Thm_P2M_GlobalTheory_GLm_Stages_sum_fibres__c3d7ef34ab5d
import Theorems.hex_65.hex_05.Thm_GlobalTheory_GLm_Stages_stages
import Theorems.hex_1a.hex_23.Thm_GlobalTheory_GLm_Stages_mem_mir
import Theorems.hex_de.hex_7d.Thm_GlobalTheory_GLm_Stages_tl_one
import Theorems.hex_06.hex_ec.Thm_GlobalTheory_GLm_Stages_coe_toG_tl
import Theorems.hex_0e.hex_e3.Thm_GlobalTheory_GLm_Stages_toG_tl_mul
import Theorems.hex_10.hex_92.Thm_GlobalTheory_GLm_Stages_toG_tl_surj
import Theorems.hex_2f.hex_49.Thm_GlobalTheory_GLm_Stages_tl_tl
import Theorems.hex_cb.hex_ed.Thm_GlobalTheory_GLm_Stages_supFrom_succ
import Theorems.hex_9e.hex_ff.Thm_GlobalTheory_GLm_Stages_inR_succ
import Theorems.hex_50.hex_a4.Thm_GlobalTheory_GLm_Stages_inMir_of_inR
import Theorems.hex_39.hex_a6.Thm_GlobalTheory_GLm_Stages_corner_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_0a.Thm_GlobalTheory_GLm_inMir_one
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
open GlobalTheory GlobalTheory.GLm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm.Stages
open scoped Classical
namespace GlobalTheory.GLm
theorem _root_.solution (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) (i m : ℕ) (ρ : Gn g i → ℂ) (him : i < m)
    (x : Gn g (m + 1)) (hx : InMir (x : Mt g (m + 1))) :
    indV ψ m (indR ψ i m ρ) x = indR ψ i (m + 1) ρ x := by
  obtain ⟨N, hN, fib⟩ := sum_fibres' (mir g (m + 1)) (fun p => toG (tl m (p : Mt g (m + 1)))) toG_tl_mul
    toG_tl_surj
  have key := stages (mir g (m + 1)) (mir g m) (fun p => toG (tl m (p : Mt g (m + 1)))) toG_tl_mul N fib
    (fun w => ψ (entN (w : Mt g (m + 1)) (m - 1) m))
    (fun q hq hq' z hz hz' => congrArg ψ (corner_conj (by omega) q hq hq' z hz hz'))
    (fun w => if InR i (w : Mt g (m + 1)) then ρ (toG (tl i (w : Mt g (m + 1)))) * ψ (supFrom i (w : Mt g (m + 1)))
      else 0)
    (fun w => if InR i (w : Mt g m) then ρ (toG (tl i (w : Mt g m))) * ψ (supFrom i (w : Mt g m)) else 0)
    (fun w hw => by
      simp only [mem_mir (toG _), coe_toG_tl hw, ← inR_succ hw, tl_tl him.le]
      by_cases h : InR i (w : Mt g (m + 1))
      · rw [if_pos h, if_pos h, if_pos (inMir_of_inR him ((inR_succ hw).1 h)), supFrom_succ him,
          AddChar.map_add_eq_mul, mul_assoc]
      · simp [h]) x hx
  have hR := fib fun y => if InR i (y : Mt g m) then 1 else 0
  have hR' : ((Finset.univ.filter fun p : Gn g (m + 1) => InR i (p : Mt g (m + 1))).card : ℂ) =
      N * ((Finset.univ.filter fun p : Gn g m => InR i (p : Mt g m)).card : ℂ) := by
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← hR]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ mir g (m + 1)
    · simp only [hp, if_true, coe_toG_tl hp, ← inR_succ hp]
    · rw [if_neg hp, if_neg fun h => hp (inMir_of_inR (by omega) h)]
  have hQ : (Finset.univ.filter fun p : Gn g (m + 1) =>
      p ∈ mir g (m + 1) ∧ toG (tl m (p : Mt g (m + 1))) ∈ mir g m) = Finset.univ.filter fun p : Gn g (m + 1) =>
      InMir (p : Mt g (m + 1)) ∧ InMir (tl m (p : Mt g (m + 1))) := by
    refine Finset.filter_congr fun p _ => and_congr_right fun hp => ?_
    rw [mem_mir, coe_toG_tl hp]
  have hQ0 : ((Finset.univ.filter fun p : Gn g (m + 1) =>
      InMir (p : Mt g (m + 1)) ∧ InMir (tl m (p : Mt g (m + 1)))).card : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, inMir_one _, ?_⟩⟩)
    rw [Units.val_one, tl_one]; exact inMir_one _
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [hQ] at key
  have e1 : indR ψ i (m + 1) ρ x =
      ((Finset.univ.filter fun p : Gn g (m + 1) => InR i (p : Mt g (m + 1))).card : ℂ)⁻¹ *
      ∑ y : Gn g (m + 1), if y ∈ mir g (m + 1) then
        (if InR i ((y⁻¹ * x * y : Gn g (m + 1)) : Mt g (m + 1)) then
          ρ (toG (tl i ((y⁻¹ * x * y : Gn g (m + 1)) : Mt g (m + 1)))) *
            ψ (supFrom i ((y⁻¹ * x * y : Gn g (m + 1)) : Mt g (m + 1))) else 0) else 0 := by
    simp only [indR, ite_and, mem_mir]
  rw [e1, hR', (eq_inv_mul_iff_mul_eq₀ hQ0).2 key, mul_inv, mul_left_comm, mul_mul_mul_comm,
    inv_mul_cancel₀ hN', one_mul, Finset.mul_sum]
  unfold indV
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ mir g (m + 1)
  · have hz : y⁻¹ * x * y ∈ mir g (m + 1) := (mir g _).mul_mem ((mir g _).mul_mem ((mir g _).inv_mem hy) hx) hy
    generalize y⁻¹ * x * y = z at hz
    simp only [mem_mir (toG _), coe_toG_tl hz, hy, (mem_mir _).1 hy, (mem_mir _).1 hz, true_and]
    split_ifs
    · simp only [indR, ite_and, mem_mir, mul_assoc]
    · simp
  · have hy' : ¬ InMir (y : Mt g (m + 1)) := hy
    simp [hy, hy']
end GlobalTheory.GLm
