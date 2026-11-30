-- Prove2me | solution 1 for GlobalTheory.FockDegreeGap.letters_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:23:15.668223+00:00
-- url     : https://prove2.me/submissions/bd1327c2-fd20-4f9d-b6e6-7d99862c0c2e

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Theorems.hex_63.hex_ff.Thm_GlobalTheory_FockDegreeGap_abs_sum_range_sub
import Theorems.hex_81.hex_b7.Thm_GlobalTheory_FockDegreeGap_wj_succ
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_FockDegreeGap_eQ_succ
import Theorems.hex_8e.hex_bb.Thm_GlobalTheory_FockDegreeGap_ranks_le
import Theorems.hex_ec.hex_6a.Thm_Formalism_BasicNotions_DV_aPlusQ_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.FockDegreeGap
theorem _root_.solution (L : SizeData₂ D) (hK : KapDef D) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau)
    (hw : 0 ≤ wj D (i + 1) τ) :
    |((((∑ a, |D.what₂.kaBig (i + 1) τ a|) + ∑ a, |D.what₂.kaSmall (i + 1) τ a| : ℤ)) : ℝ) -
        ((D.R.k : ℝ) - 1) * wj D (i + 1) τ| ≤
      D.R.k * (L.Sc + 2 * D.R.N D.R.m) + 2 * D.R.m * (L.etaSz + 2 * D.R.N D.R.m) := by
  obtain ⟨k1, k2⟩ := hK (i + 1) (by omega) hi τ
  obtain ⟨n, hn⟩ : ∃ n, D.R.k = n + 1 := ⟨D.R.k - 1, by have := D.R.m_add_three_le_k; omega⟩
  have hkn : (D.R.k : ℝ) = n + 1 := by exact_mod_cast hn
  obtain ⟨r1, r2⟩ := ranks_le D
  have hS := L.Sc_pos
  have he := L.etaSz_pos
  have hNm : (0 : ℝ) ≤ D.R.N D.R.m := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  have hi' : (i : ℝ) + 1 ≤ D.R.m := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have e1 : ((∑ a, |D.what₂.kaBig (i + 1) τ a| : ℤ) : ℝ) =
      ∑ r ∈ Finset.range (n + (i + 1)), |aPlus D (i + 1) τ r| := by
    rw [show n + (i + 1) = (D.R.sigW (i + 1)).1 by unfold Ranks.sigW; simp only; omega,
      ← Fin.sum_univ_eq_sum_range (fun r => |aPlus D (i + 1) τ r|)]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold aPlus
    rw [← k1 a, Rat.cast_intCast]
  have e2 : ((∑ a, |D.what₂.kaSmall (i + 1) τ a| : ℤ) : ℝ) =
      ∑ r ∈ Finset.range (D.R.m - (i + 1)), |aMinus D (i + 1) τ r| := by
    rw [show D.R.m - (i + 1) = (D.R.sigW (i + 1)).2 from rfl,
      ← Fin.sum_univ_eq_sum_range (fun r => |aMinus D (i + 1) τ r|)]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold aMinus
    rw [← abs_neg ((aMinusQ D (i + 1) τ a : ℚ) : ℝ), ← Rat.cast_neg, ← k2 a, Rat.cast_intCast]
  rw [Int.cast_add, e1, e2, Finset.sum_range_add]
  have s1 := abs_le.1 (abs_sum_range_sub (fun r => |aPlus D (i + 1) τ r|) n (wj D (i + 1) τ)
    (L.Sc + 2 * D.R.N D.R.m) (fun r hr => by
      have hr' : r < D.R.k - 1 := by omega
      have hr2 : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      obtain ⟨c1, c2⟩ := L.cloud_v τ ⟨r, hr'⟩
      have h1 : |aPlus D (i + 1) τ r - wj D (i + 1) τ| ≤ L.Sc + 2 * D.R.N D.R.m := by
        unfold aPlus
        rw [aPlusQ_eq, eQ_succ D i hi, wj_succ D i hi]
        unfold sigPar
        rw [dif_pos hr', abs_le]
        push_cast
        constructor <;> linarith
      refine le_trans ?_ h1
      have h2 := abs_abs_sub_abs_le_abs_sub (aPlus D (i + 1) τ r) (wj D (i + 1) τ)
      rwa [abs_of_nonneg hw] at h2))
  have s2 := abs_le.1 (abs_sum_range_sub (fun r => |aPlus D (i + 1) τ (n + r)|) (i + 1) 0
    (L.etaSz + 2 * D.R.N D.R.m) (fun r hr => by
      have hr2 : (r : ℝ) ≤ i := by exact_mod_cast Nat.lt_succ_iff.1 hr
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have hb : n + r - (D.R.k - 1) < D.R.m := by omega
      have c := abs_le.1 (L.be_close τ ⟨_, hb⟩ ⟨i, hi⟩)
      simp only [sub_zero, abs_abs]
      unfold aPlus
      rw [aPlusQ_eq, eQ_succ D i hi]
      unfold sigPar
      rw [dif_neg (by omega), dif_pos hb, abs_le]
      push_cast at c ⊢
      constructor <;> linarith [c.1, c.2]))
  have s3 := abs_le.1 (abs_sum_range_sub (fun r => |aMinus D (i + 1) τ r|) (D.R.m - (i + 1)) 0
    (L.etaSz + 2 * D.R.N D.R.m) (fun r hr => by
      have hb : i + 1 + r < D.R.m := by omega
      have hr2 : (r : ℝ) ≤ D.R.m := by exact_mod_cast (by omega : r ≤ D.R.m)
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have c := abs_le.1 (L.be_close τ ⟨_, hb⟩ ⟨i, hi⟩)
      simp only [sub_zero, abs_abs]
      unfold aMinus aMinusQ
      rw [eQ_succ D i hi, dif_pos hb, abs_le]
      push_cast at c ⊢
      constructor <;> linarith [c.1, c.2]))
  have b1 : ((i + 1 : ℕ) : ℝ) * (L.etaSz + 2 * D.R.N D.R.m) ≤ D.R.m * (L.etaSz + 2 * D.R.N D.R.m) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  have b2 : ((D.R.m - (i + 1) : ℕ) : ℝ) * (L.etaSz + 2 * D.R.N D.R.m) ≤ D.R.m * (L.etaSz + 2 * D.R.N D.R.m) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (by positivity)
  rw [mul_zero] at s2 s3
  rw [hkn, abs_le]
  constructor <;> nlinarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2]
end GlobalTheory.FockDegreeGap
