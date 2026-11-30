-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.chainChecks_data_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:49:32.985079+00:00
-- url     : https://prove2.me/submissions/222ea539-db42-43f7-ad37-9a3712800a97

import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
import Theorems.hex_bf.hex_d2.Thm_V7_Stage3BelowTwoS3F_chainChecks_length
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt


attribute [local simp] V7.Stage3BelowTwoS3F.chainChecks_length

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (cached : CachedPair d) (oracle : PairOracle d)
    (trace : List (Observation d))
    (hcached : cached.observation = oracle.observe cached.observation.point)
    (htrace : TraceExact oracle trace) :
    GuardDataExact cached oracle
      ⟨trace, chainChecks cached.observation trace, .radius cached.observation⟩ := by
  refine ⟨hcached, ?_⟩
  induction trace generalizing cached with
  | nil => simp [chainChecks]
  | cons obs rest ih =>
      intro check hcheck
      simp only [chainChecks, List.mem_cons] at hcheck
      have hobs : obs = oracle.observe obs.point := htrace obs (by simp)
      rcases hcheck with rfl | hrest
      · refine ⟨Or.inl (by simp [cocoCheck]), Or.inr (by simp [cocoCheck]),
          by simpa [cocoCheck] using hcached, by simpa [cocoCheck] using hobs⟩
      · have htail : TraceExact oracle rest := by
          intro o ho
          exact htrace o (by simp [ho])
        have hr := ih ⟨obs⟩ hobs htail check hrest
        rcases hr with ⟨hx, hy, hex, hey⟩
        refine ⟨?_, ?_, hex, hey⟩
        · rcases hx with hx | hx
          · exact Or.inr (by simp [hx])
          · exact Or.inr (by simp [hx])
        · rcases hy with hy | hy
          · exact Or.inr (by simp [hy])
          · exact Or.inr (by simp [hy])
end V7.Stage3BelowTwoS3F
