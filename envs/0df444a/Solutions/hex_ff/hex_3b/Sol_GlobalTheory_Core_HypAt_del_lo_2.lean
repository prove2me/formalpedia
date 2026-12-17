-- Prove2me | solution 2 for GlobalTheory.Core.HypAt.del_lo
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:25:33.78136+00:00
-- url     : https://prove2.me/submissions/6f656023-b4e0-440c-8a9a-70e5b5d9bcbf

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_79.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobalRowsOfSizeParameters
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NodesOfSizeData
import Definitions.hex_c2.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HypothesesOfGlobalRowsAndNodesStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
import Definitions.hex_8d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EventuallyConstructedPointHostSizeNumerical
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceLowerBoundAllMembersStatement
import Definitions.hex_72.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TraceUpperBoundAllMembersStatement
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DegreeHypothesisAllMembers
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.HypAt
theorem _root_.solution {x eps k f CD cD : ℝ} (hx : 1 ≤ x) (he : eps ≤ 1) (hk0 : 0 ≤ f) (hfk : f ≤ k)
    (hk : k ≤ x ^ (5 : ℝ)) (hCD : 0 ≤ CD) (hc : 11 * CD ≤ cD) :
    (k * f * x ^ eps) ^ CD ≤ ((⌈x ^ cD⌉₊ : ℕ) : ℝ) := by
  have hx0 : (0:ℝ) < x := by linarith
  have h1 : x ^ eps ≤ x := by simpa using Real.rpow_le_rpow_of_exponent_le hx he
  have hk0' : 0 ≤ k := le_trans hk0 hfk
  have hf5 : f ≤ x ^ (5:ℝ) := le_trans hfk hk
  have hxe : 0 ≤ x ^ eps := Real.rpow_nonneg hx0.le _
  have h5 : 0 ≤ x ^ (5:ℝ) := Real.rpow_nonneg hx0.le _
  have hb : k * f * x ^ eps ≤ x ^ (11:ℝ) := by
    have e : x ^ (11:ℝ) = x ^ (5:ℝ) * x ^ (5:ℝ) * x := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add_one (ne_of_gt hx0)]; norm_num
    rw [e]
    exact mul_le_mul (mul_le_mul hk hf5 hk0 h5) h1 hxe (mul_nonneg h5 h5)
  have hnn : 0 ≤ k * f * x ^ eps := mul_nonneg (mul_nonneg hk0' hk0) hxe
  calc (k * f * x ^ eps) ^ CD ≤ (x ^ (11:ℝ)) ^ CD := Real.rpow_le_rpow hnn hb hCD
    _ = x ^ (11 * CD) := by rw [← Real.rpow_mul hx0.le]
    _ ≤ x ^ cD := Real.rpow_le_rpow_of_exponent_le hx hc
    _ ≤ _ := Nat.le_ceil _
