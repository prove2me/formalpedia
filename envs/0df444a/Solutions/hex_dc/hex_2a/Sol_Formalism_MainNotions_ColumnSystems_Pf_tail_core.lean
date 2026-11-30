-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tail_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:52:42.882137+00:00
-- url     : https://prove2.me/submissions/97fba41a-66c2-43ee-9bdb-dcde8b87bdb5

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Theorems.hex_50.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_sum
import Theorems.hex_85.hex_96.Thm_Formalism_MainNotions_ColumnSystems_Pf_kept_sum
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
open Classical
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hCD : ChainDimAt) (hNB : NumBranchAt) (p : ℕ) (La : ℝ) {s : ℕ} (r : ℕ) [NeZero r] (A : ℕ)
    (Ai Ci : Fin s → ℕ) (Np W e : ℝ) (hW : 0 ≤ W)
    (hN : ((pairSet r A Ai Ci).ncard : ℝ) ≤ Np)
    (hwt : ∀ (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ),
      IsPair A Ai Ci mu lam → ¬ KeptPair p La Ai Ci mu lam →
      ((wdim lam : ℚ) : ℝ) ≤ W * (dimMM (r + 1) (A : ℤ) Ai Ci : ℝ))
    (he : Np * W ≤ e) :
    (1 - e) * (dimMM (r + 1) (A : ℤ) Ai Ci : ℝ) ≤ ((keptPairSum p La (r := r) A Ai Ci : ℚ) : ℝ) := by
  set F := (pairSet_finite hCD r A Ai Ci).toFinset with hF
  set M : ℝ := (dimMM (r + 1) (A : ℤ) Ai Ci : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have h1 : (∑ x ∈ F, ((wdim x.2 : ℚ) : ℝ)) = M := by
    have := pair_sum hCD hNB r A Ai Ci
    have h2 : ((∑ x ∈ F, wdim x.2 : ℚ) : ℝ) = ((dimMM (r + 1) (A : ℤ) Ai Ci : ℚ) : ℝ) := by rw [hF, this]
    push_cast at h2
    exact h2
  have h2 : ((keptPairSum p La (r := r) A Ai Ci : ℚ) : ℝ) =
      ∑ x ∈ F, if KeptPair p La Ai Ci x.1 x.2 then ((wdim x.2 : ℚ) : ℝ) else 0 := by
    rw [kept_sum hCD]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have h3 : ∀ x ∈ F, ((wdim x.2 : ℚ) : ℝ) - W * M ≤ if KeptPair p La Ai Ci x.1 x.2 then ((wdim x.2 : ℚ) : ℝ) else 0 := by
    intro x hx
    have hp : IsPair A Ai Ci x.1 x.2 := by simpa [hF, pairSet] using hx
    have hWM : 0 ≤ W * M := mul_nonneg hW hM0
    split_ifs with hk
    · linarith
    · have := hwt x.1 x.2 hp hk
      linarith
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_sub_distrib, h1, Finset.sum_const, nsmul_eq_mul, ← h2] at h4
  have h5 : (F.card : ℝ) ≤ Np := by
    rw [hF, ← Set.ncard_eq_toFinset_card _ (pairSet_finite hCD r A Ai Ci)]
    exact hN
  have h6 : (F.card : ℝ) * (W * M) ≤ e * M := by
    have : (F.card : ℝ) * W ≤ e := le_trans (mul_le_mul_of_nonneg_right h5 hW) he
    calc (F.card : ℝ) * (W * M) = ((F.card : ℝ) * W) * M := by ring
      _ ≤ e * M := mul_le_mul_of_nonneg_right this hM0
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
