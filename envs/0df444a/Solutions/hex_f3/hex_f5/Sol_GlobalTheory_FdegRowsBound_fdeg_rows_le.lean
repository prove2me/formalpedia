-- Prove2me | solution 1 for GlobalTheory.FdegRowsBound.fdeg_rows_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:14:44.869796+00:00
-- url     : https://prove2.me/submissions/22eb26c9-a1a0-4695-baba-e4cf3b722948

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_30.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FdegHCRowsMulSuperfactorialLeVandermonde
import Theorems.hex_63.hex_1c.Thm_GlobalTheory_FdegRowsBound_pairs_append
import Theorems.hex_c7.hex_84.Thm_GlobalTheory_FdegRowsBound_pairs_cast
import Theorems.hex_8b.hex_28.Thm_GlobalTheory_FdegRowsBound_den_eq
import Theorems.hex_34.hex_ff.Thm_GlobalTheory_FdegRowsBound_facProd_pos
import Theorems.hex_11.hex_a7.Thm_GlobalTheory_FdegRowsBound_anti_of
import Theorems.hex_2c.hex_87.Thm_GlobalTheory_FdegRowsBound_mono_of
import Theorems.hex_e8.hex_51.Thm_GlobalTheory_FdegRowsBound_interlace_bound
import Theorems.hex_06.hex_7a.Thm_GlobalTheory_FdegRowsBound_lamSH_congr
import Theorems.hex_f9.hex_7d.Thm_GlobalTheory_FdegRowsBound_lamS_left
import Theorems.hex_94.hex_26.Thm_GlobalTheory_FdegRowsBound_lamS_right
import Theorems.hex_7b.hex_45.Thm_GlobalTheory_FdegRowsBound_count_pairs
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
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.FdegRowsBound
open Finset
namespace GlobalTheory.FdegRowsBound
theorem _root_.solution : ∀ (R : Ranks) (P Q : HCParam R), Q.v = P.v → Q.b = P.b → ∀ B : ℝ, 1 ≤ B →
    (∀ i j, ((P.v i : ℚ) : ℝ) + ((P.b j : ℚ) : ℝ) ≤ B) →
    (∀ j j', ((P.b j' : ℚ) : ℝ) - ((P.b j : ℚ) : ℝ) ≤ B) →
    Formalism.QuantumDeterminants.fdegHC (Formalism.MainNotions.S.lamSH R P) * Formalism.MainNotions.StandardLattice.facProd R.r ≤
      B ^ ((R.k - 1) * R.m + R.m * (R.m - 1) / 2) * Formalism.MainNotions.StandardLattice.vand (fun i => ((Q.u i : ℚ) : ℝ)) := by
  intro R P Q hv hb B hB1 hvb hbb
  rw [lamSH_congr R P Q hv hb]
  rw [← hv, ← hb] at hvb
  rw [← hb] at hbb
  have hk := R.m_add_three_le_k
  have hm2 := R.two_le_m
  have hr : (R.k - 1) + R.m = R.r := by simp only [Ranks.r]; omega
  have huanti : StrictAnti Q.u := anti_of (by omega : R.k - 1 + 1 = R.k) Q.u Q.v Q.u_gt_v Q.v_gt_u
  have hbmono : StrictMono Q.b := mono_of Q.b fun j hj => by
    have a1 := Q.gap_be j
    have a2 := Q.gap_eb j hj
    have : (0:ℚ) ≤ R.t := by positivity
    linarith
  have hpos : ∀ i j, 0 < ((Q.v i : ℚ) : ℝ) + ((Q.b j : ℚ) : ℝ) := by
    intro i j
    have a1 := Q.v_gt_u i
    have a2 : Q.u ⟨R.k - 1, by omega⟩ ≤ Q.u ⟨i.1 + 1, by omega⟩ :=
      huanti.antitone (by rw [Fin.le_def]; simp only; omega)
    have a3 := Q.u_last_gt (by omega) (by omega)
    have a4 : Q.b ⟨0, by omega⟩ ≤ Q.b j := hbmono.monotone (by rw [Fin.le_def]; simp)
    have : (0:ℚ) < Q.v i + Q.b j := by linarith
    exact_mod_cast this
  have h3 : ∀ i : Fin (R.k - 1), (1:ℝ) ≤ ((Q.u ⟨i.1, by omega⟩ : ℚ) : ℝ) - ((Q.u ⟨i.1 + 1, by omega⟩ : ℚ) : ℝ) := by
    intro i
    obtain ⟨z, hz⟩ := Q.u_half ⟨i.1, by omega⟩
    obtain ⟨z', hz'⟩ := Q.u_half ⟨i.1 + 1, by omega⟩
    have a := (Q.v_gt_u i).trans (Q.u_gt_v i)
    rw [hz, hz'] at a
    have b1 : z' < z := by exact_mod_cast (by linarith : (z':ℚ) < z)
    have b2 : (z':ℚ) + 1 ≤ z := by exact_mod_cast b1
    have : (1:ℚ) ≤ Q.u ⟨i.1, by omega⟩ - Q.u ⟨i.1 + 1, by omega⟩ := by rw [hz, hz']; linarith
    exact_mod_cast this
  have hden := den_eq (2 * R.rS + R.k + 1)
  have hfp : Formalism.MainNotions.StandardLattice.facProd (2 * R.rS + R.k + 1) = Formalism.MainNotions.StandardLattice.facProd R.r := by rw [Formalism.MainNotions.S.dimS_eq]
  unfold Formalism.QuantumDeterminants.fdegHC
  rw [hden, hfp, div_mul_cancel₀ _ (facProd_pos _).ne']
  unfold Formalism.MainNotions.S.lamSH
  have e1 := pairs_cast (Formalism.MainNotions.S.dimS_eq R) (fun a b => |Formalism.MainNotions.S.lamS R Q a - Formalism.MainNotions.S.lamS R Q b|)
  have e2 := pairs_cast hr (fun a b => |Formalism.MainNotions.S.lamS R Q a - Formalism.MainNotions.S.lamS R Q b|)
  beta_reduce at e1 e2
  rw [e1, ← e2, pairs_append]
  simp only [lamS_left, lamS_right]
  have hA : ∏ i : Fin (R.k - 1), ∏ j ∈ univ.filter (fun j => i < j),
      |((Q.v i : ℚ) : ℝ) - ((Q.v j : ℚ) : ℝ)| ≤ Formalism.MainNotions.StandardLattice.vand (fun i => ((Q.u i : ℚ) : ℝ)) :=
    interlace_bound (by omega : R.k - 1 + 1 = R.k) (fun i => ((Q.u i : ℚ) : ℝ)) (fun i => ((Q.v i : ℚ) : ℝ))
      (fun i => by exact_mod_cast Q.u_gt_v i) (fun i => by exact_mod_cast Q.v_gt_u i) h3
  have hC : ∏ i : Fin (R.k - 1), ∏ j : Fin R.m, |((Q.v i : ℚ) : ℝ) - -((Q.b j : ℚ) : ℝ)| ≤
      B ^ ((R.k - 1) * R.m) := by
    calc _ ≤ ∏ i : Fin (R.k - 1), ∏ j : Fin R.m, B :=
          Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _)
            (fun i _ => Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => by
              rw [sub_neg_eq_add, abs_of_pos (hpos i j)]; exact hvb i j))
      _ = B ^ ((R.k - 1) * R.m) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  have hD : ∏ i : Fin R.m, ∏ j ∈ univ.filter (fun j => i < j),
      |-((Q.b i : ℚ) : ℝ) - -((Q.b j : ℚ) : ℝ)| ≤ B ^ (R.m * (R.m - 1) / 2) := by
    calc _ ≤ ∏ i : Fin R.m, ∏ j ∈ univ.filter (fun j => i < j), B :=
          Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _)
            (fun i _ => Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have c1 : ((Q.b i : ℚ) : ℝ) < ((Q.b j : ℚ) : ℝ) := by exact_mod_cast hbmono hj
              have c2 := hbb i j
              rw [abs_le]; constructor <;> linarith))
      _ = ∏ i : Fin R.m, B ^ (univ.filter (fun j => i < j)).card := by
          simp only [Finset.prod_const]
      _ = B ^ (∑ i : Fin R.m, (univ.filter (fun j => i < j)).card) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = B ^ (R.m * (R.m - 1) / 2) := by rw [count_pairs]
  have nA : 0 ≤ ∏ i : Fin (R.k - 1), ∏ j ∈ univ.filter (fun j => i < j),
      |((Q.v i : ℚ) : ℝ) - ((Q.v j : ℚ) : ℝ)| :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _
  have nC : 0 ≤ ∏ i : Fin (R.k - 1), ∏ j : Fin R.m, |((Q.v i : ℚ) : ℝ) - -((Q.b j : ℚ) : ℝ)| :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _
  have nD : 0 ≤ ∏ i : Fin R.m, ∏ j ∈ univ.filter (fun j => i < j),
      |-((Q.b i : ℚ) : ℝ) - -((Q.b j : ℚ) : ℝ)| :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _
  have hB0 : (0:ℝ) ≤ B := by linarith
  calc _ ≤ Formalism.MainNotions.StandardLattice.vand (fun i => ((Q.u i : ℚ) : ℝ)) * B ^ ((R.k - 1) * R.m) * B ^ (R.m * (R.m - 1) / 2) :=
        mul_le_mul (mul_le_mul hA hC nC (nA.trans hA)) hD nD
          (mul_nonneg (nA.trans hA) (pow_nonneg hB0 _))
    _ = _ := by rw [pow_add]; ring
end GlobalTheory.FdegRowsBound
