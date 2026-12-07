-- Prove2me | solution 1 for GlobalTheory.HeckeSplitAll.Fin.local_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:17:31.913908+00:00
-- url     : https://prove2.me/submissions/e4fddc26-ace5-4fb5-877b-31c983beeaa0

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Fin
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.HeckeSplitAll.Fin
theorem _root_.solution {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {s y n m : K}
    (hs : s ≠ 0) (hm : v m ≤ v s) (hm1 : v m ≤ 1) (hlt : v (n * m) < 1) (hy : v (y - s) ≤ v (n * m * m)) :
    v (s * y⁻¹) = 1 ∧ v (s * y⁻¹ - 1) ≤ v n := by
  have hs' : 0 < v s := zero_lt_iff.2 (v.ne_zero_iff.2 hs)
  have h1 : v (y - s) ≤ v (n * m) * v s := hy.trans (by rw [v.map_mul]; gcongr)
  have h2 : v y = v s := v.map_eq_of_sub_lt (h1.trans_lt (mul_lt_of_lt_one_left hs' hlt))
  have hy0 : y ≠ 0 := v.ne_zero_iff.1 (h2 ▸ hs'.ne')
  refine ⟨by rw [v.map_mul, map_inv₀, h2, mul_inv_cancel₀ hs'.ne'], ?_⟩
  have e : s * y⁻¹ - 1 = -(y - s) * y⁻¹ := by field_simp; ring
  rw [e, v.map_mul, v.map_neg, map_inv₀, h2, mul_inv_le_iff₀ hs']
  refine h1.trans ?_
  rw [v.map_mul]
  gcongr
  exact mul_le_of_le_one_right' hm1
end GlobalTheory.HeckeSplitAll.Fin
