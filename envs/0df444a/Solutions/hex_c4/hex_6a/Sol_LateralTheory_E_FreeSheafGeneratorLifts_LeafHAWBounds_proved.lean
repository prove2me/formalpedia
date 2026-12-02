-- Prove2me | solution 1 for LateralTheory.E.FreeSheafGeneratorLifts.LeafHAWBounds_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T15:40:54.270023+00:00
-- url     : https://prove2.me/submissions/48a1e1da-5474-42e5-8706-ed79dd3110ae

import Definitions.hex_3a.hex_84.Def_Development_EtaleCohomology_EtaleSheaves_LeafHAWBounds
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_2d.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_WeightBoundsExistence
import Theorems.hex_88.hex_6d.Thm_P2M_LateralTheory_E_FreeSheafGeneratorLifts_htpy__977259cf8f62
import Theorems.hex_ee.hex_50.Thm_LateralTheory_E_FreeSheafGeneratorLifts_hmul_bd_left
import Theorems.hex_fa.hex_dc.Thm_LateralTheory_E_FreeSheafGeneratorLifts_hmul_bd_right
import Theorems.hex_43.hex_93.Thm_LateralTheory_E_FreeSheafGeneratorLifts_hmul_congr
import Theorems.hex_fc.hex_77.Thm_P2M_LateralTheory_E_FreeSheafGeneratorLifts_ev_sub__0db27164595a
import Theorems.hex_82.hex_63.Thm_LateralTheory_E_FreeSheafGeneratorLifts_d_cocycle
import Theorems.hex_4d.hex_d0.Thm_LateralTheory_E_FreeSheafGeneratorLifts_recH
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_79.hex_a3.Thm_LateralTheory_EtaleFoundations_AWLeib_ev_delta_bd
import Theorems.hex_cc.hex_a2.Thm_LateralTheory_EtaleFoundations_AWLeib_secmap_sum
import Theorems.hex_b1.hex_7c.Thm_LateralTheory_EtaleFoundations_AWLeib_secmap_zsmul
import Theorems.hex_c5.hex_dd.Thm_LateralTheory_EtaleFoundations_AWLeib_sign_nat
import Theorems.hex_b3.hex_53.Thm_LateralTheory_KummerTheory_AW_bd_aw
import Theorems.hex_20.hex_5c.Thm_LateralTheory_KummerTheory_AW_bd_congr
import Theorems.hex_15.hex_6f.Thm_LateralTheory_KummerTheory_AW_ev_ext
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib LateralTheory.E.LeafHtpyAWPf
open LateralTheory LateralTheory.E LateralTheory.E.FreeSheafGeneratorLifts
namespace LateralTheory.E.FreeSheafGeneratorLifts
theorem _root_.solution : LeafHAWBounds := by
  intro R _ I J K μ μ' H hH E n m k hk α β γ₁ γ₂ h1 h2 c hc
  apply ev_ext
  intro N w hw U x
  rw [ev_sub', ev_delta_bd (by omega : k - 1 + 1 = k) c N (-(N : ℤ) + (k - 1)) w rfl hw U x, hc N _ rfl U x, h1 N w hw U x, h2 N w hw U x]
  rw [bd_congr (g := fun N' y => ∑ p : Fin (N' + 1), ((m * (p : ℕ)).negOnePow : ℤ) •
      Fh H α.1 β.1 U w p (N' - p) (y.sub 0 p (by omega)) (y.sub p (N' - p) (by omega))) ?_ x]
  swap
  · intro N' y hN
    rw [dif_pos (by omega), hc N' w _ U y]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Units.smul_def]
    unfold Fh
    rw [dif_pos (by omega)]
  rw [bd_aw (Fh H α.1 β.1 U w) (fun p : ℕ => ((m * (p : ℤ)).negOnePow : ℤ)) (fun p : ℕ => ((m * ((p : ℤ) - 1)).negOnePow : ℤ))
    (fun p => by congr 2; push_cast; ring) N x]
  rw [secmap_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := p.2
  rw [Units.smul_def, secmap_zsmul, htpy' μ μ' H hH U _ _ _ w (-((p : ℕ) : ℤ) + (n + 1)) (-((N - p : ℕ) : ℤ) + (m + 1)) (by omega) (by omega) (by omega) (by omega)]
  rw [d_cocycle α p (-((p : ℕ) : ℤ) + n) _ rfl (by omega) U, d_cocycle β (N - p) (-((N - p : ℕ) : ℤ) + m) _ rfl (by omega) U]
  simp only [map_neg, map_zsmul, LinearMap.neg_apply, LinearMap.smul_apply, Units.smul_def, hmul_bd_left, hmul_bd_right]
  refine recH _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · refine bd_congr (fun q z hq => ?_) _
    unfold Fh
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact hmul_congr H U α.1 β.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · refine bd_congr (fun q z hq => ?_) _
    unfold Fh
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact hmul_congr H U α.1 β.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · subst hk
    simp only [← Units.val_mul, ← Int.negOnePow_add, ← Units.val_neg, ← Int.negOnePow_succ]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨-1, by ring⟩
  · subst hk
    rw [sign_nat]
    simp only [← Units.val_mul, ← Int.negOnePow_add, ← Units.val_neg, ← Int.negOnePow_succ]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨(p : ℤ) - 1, by ring⟩
end LateralTheory.E.FreeSheafGeneratorLifts
