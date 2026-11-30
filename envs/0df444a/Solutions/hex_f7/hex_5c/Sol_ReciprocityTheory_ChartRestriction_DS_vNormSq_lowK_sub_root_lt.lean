-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.vNormSq_lowK_sub_root_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T14:34:38.709774+00:00
-- url     : https://prove2.me/submissions/8874b3d9-05f6-4e8a-a68d-af3bae0e5f02

import Definitions.hex_d1.hex_96.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeKType
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_39.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCoreA
import Definitions.hex_b1.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_VogDrop
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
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
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hmono : StrictAnti lam) {a b : Fin n}
    (hab : a < b) (hne : ε a ≠ ε b) :
    Formalism.MainNotions.S.vNormSq ε (Formalism.QuantumDeterminants.lowK ε lam - root a b) < Formalism.MainNotions.S.vNormSq ε (Formalism.QuantumDeterminants.lowK ε lam) := by
  have hab' : a ≠ b := hab.ne
  have hba : ¬ b < a := not_lt.mpr hab.le
  have hrho : ∀ x : Fin n, Formalism.REAL.rhoN ε x + Formalism.REAL.rhoC ε x =
      (∑ c : Fin n, ((if x < c then (1:ℝ) else 0) - (if c < x then 1 else 0))) / 2 := by
    intro x
    have e1 : (∑ c : Fin n, if x < c then (1:ℝ) else 0) =
        (∑ c : Fin n, if x < c ∧ ε c ≠ ε x then (1:ℝ) else 0) +
          ∑ c : Fin n, if x < c ∧ ε c = ε x then (1:ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h1 : x < c <;> by_cases h2 : ε c = ε x <;> simp [h1, h2]
    have e2 : (∑ c : Fin n, if c < x then (1:ℝ) else 0) =
        (∑ c : Fin n, if c < x ∧ ε c ≠ ε x then (1:ℝ) else 0) +
          ∑ c : Fin n, if c < x ∧ ε c = ε x then (1:ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h1 : c < x <;> by_cases h2 : ε c = ε x <;> simp [h1, h2]
    unfold Formalism.REAL.rhoN Formalism.REAL.rhoC
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_sub_distrib, e1, e2]
    ring
  have i1 : ∀ c : Fin n, (if b < c then (1:ℝ) else 0) ≤ if a < c then 1 else 0 := by
    intro c
    split_ifs <;> first | exact absurd (lt_trans hab ‹b < c›) ‹¬a < c› | norm_num
  have i2 : ∀ c : Fin n, (if c < a then (1:ℝ) else 0) ≤ if c < b then 1 else 0 := by
    intro c
    split_ifs <;> first | exact absurd (lt_trans ‹c < a› hab) ‹¬c < b› | norm_num
  have hS : 2 ≤ ∑ c : Fin n, (((if a < c then (1:ℝ) else 0) - (if c < a then 1 else 0)) -
      ((if b < c then 1 else 0) - (if c < b then 1 else 0))) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b} : Finset (Fin n)))
      (f := fun c : Fin n => ((if a < c then (1:ℝ) else 0) - (if c < a then 1 else 0)) -
        ((if b < c then 1 else 0) - (if c < b then 1 else 0)))
      (fun c _ _ => by
        try dsimp only
        linarith [i1 c, i2 c])
    rw [Finset.sum_pair hab'] at hsub
    have fa : ((if a < a then (1:ℝ) else 0) - (if a < a then 1 else 0)) -
        ((if b < a then 1 else 0) - (if a < b then 1 else 0)) = 1 := by
      simp [hab, hba]
    have fb : ((if a < b then (1:ℝ) else 0) - (if b < a then 1 else 0)) -
        ((if b < b then 1 else 0) - (if b < b then 1 else 0)) = 1 := by
      simp [hab, hba]
    linarith
  set w : Fin n → ℝ := Formalism.QuantumDeterminants.lowK ε lam + (2:ℝ) • Formalism.REAL.rhoC ε with hw
  have hwx : ∀ x, w x = lam x + (Formalism.REAL.rhoN ε x + Formalism.REAL.rhoC ε x) := by
    intro x
    simp only [hw, Formalism.QuantumDeterminants.lowK, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hgap : 1 < w a - w b := by
    rw [hwx a, hwx b, hrho a, hrho b]
    have hl : lam b < lam a := hmono hab
    rw [Finset.sum_sub_distrib] at hS
    linarith
  have hr : ∀ c, root a b c = (if c = a then (1:ℝ) else 0) - (if c = b then 1 else 0) := by
    intro c
    simp [root, Pi.single_apply]
  have hsum : ∑ c, (root a b c * root a b c - 2 * (w c * root a b c)) = 2 - 2 * (w a - w b) := by
    rw [Fintype.sum_eq_add a b hab']
    · rw [hr a, hr b]
      simp only [if_neg hab', if_neg hab'.symm, eq_self_iff_true, ↓reduceIte]
      ring
    · intro c hc
      rw [hr c]
      simp [hc.1, hc.2]
  have hL : Formalism.MainNotions.S.vNormSq ε (Formalism.QuantumDeterminants.lowK ε lam - root a b) =
      ∑ c, (w c - root a b c) * (w c - root a b c) := by
    unfold Formalism.MainNotions.S.vNormSq Formalism.REAL.nsq Formalism.REAL.dot
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hw, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hR : Formalism.MainNotions.S.vNormSq ε (Formalism.QuantumDeterminants.lowK ε lam) = ∑ c, w c * w c := by
    unfold Formalism.MainNotions.S.vNormSq Formalism.REAL.nsq Formalism.REAL.dot
    rfl
  have hexp : ∑ c, (w c - root a b c) * (w c - root a b c) =
      ∑ c, w c * w c + (2 - 2 * (w a - w b)) := by
    rw [← hsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hL, hR, hexp]
  linarith
end ReciprocityTheory.ChartRestriction.DS
