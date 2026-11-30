-- Prove2me | solution 1 for GlobalTheory.PhiGam.TwistShift.zpow_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:38.396859+00:00
-- url     : https://prove2.me/submissions/d5155118-03b7-4f1b-b2a5-9cb979295417

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_18.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SubIdBijOfContracting
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.TwistShift
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
namespace GlobalTheory.PhiGam.TwistShift
theorem _root_.solution (c : k⟦X⟧) (s : ℤ) :
    ∃ d : k⟦X⟧, (1 + (c : k⸨X⸩) * vv k ^ 2) ^ s = 1 + (d : k⸨X⸩) * vv k ^ 2 := by
  have hw : (1 + c * PowerSeries.X ^ 2) * PowerSeries.invOfUnit (1 + c * PowerSeries.X ^ 2) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp)
  set w := PowerSeries.invOfUnit (1 + c * PowerSeries.X ^ 2) 1
  have hw' := congrArg (fun a : k⟦X⟧ => (a : k⸨X⸩)) hw
  simp only [map_mul, map_add, map_one, map_pow, ← vv_eq_coe_X] at hw'
  have hne : 1 + (c : k⸨X⸩) * vv k ^ 2 ≠ 0 := left_ne_zero_of_mul_eq_one hw'
  induction s using Int.induction_on with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + c + d * c * PowerSeries.X ^ 2, ?_⟩
    rw [zpow_add_one₀ hne, hd]
    simp only [map_mul, map_add, map_pow, ← vv_eq_coe_X]
    ring
  | pred n ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨(d - c) * w, ?_⟩
    rw [zpow_sub_one₀ hne, hd, ← eq_inv_of_mul_eq_one_right hw']
    simp only [map_mul, map_sub]
    linear_combination hw'
end GlobalTheory.PhiGam.TwistShift
