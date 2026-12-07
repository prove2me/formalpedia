-- Prove2me | solution 1 for GlobalTheory.AinfK.summ_haus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:37:24.37918+00:00
-- url     : https://prove2.me/submissions/edf7383d-95fc-4608-8548-1787ab8c8548

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Theorems.hex_72.hex_dd.Thm_GlobalTheory_AinfK_red_surjective
import Theorems.hex_31.hex_56.Thm_GlobalTheory_AinfK_red_eq_iff
import Theorems.hex_51.hex_17.Thm_GlobalTheory_Per_AinfComplete_hausdorff_pair
import Theorems.hex_45.hex_ec.Thm_GlobalTheory_Per_AinfComplete_nilpotent_of_not_isUnit
import Theorems.hex_d7.hex_d3.Thm_GlobalTheory_Per_AinfComplete_perfection_haus
import Theorems.hex_d1.hex_fb.Thm_GlobalTheory_Per_AinfComplete_perfection_isUnit
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_Per_AinfComplete_perfection_tails
import Theorems.hex_b9.hex_4d.Thm_GlobalTheory_Per_AinfComplete_summ_of_tails
import Theorems.hex_2a.hex_fa.Thm_GlobalTheory_Per_AinfComplete_tails_of_mod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable {π : ↥(OL K)} (hπ : Irreducible π)
include hπ
open GlobalTheory.Per.AinfComplete
namespace GlobalTheory.AinfK
theorem _root_.solution {y : AK K} (hy : ¬ IsUnit (red K y)) :
    Summ y ∧ IsHausdorff (Ideal.span {inO K π, y}) (AK K) := by
  have := complete_pi hπ
  have h1 : IsNilpotent (Perfection.coeff (ModP (OC l) l) l 0 (red K y)) :=
    nilpotent_of_not_isUnit l _ fun h => hy (perfection_isUnit _ h)
  refine ⟨summ_of_tails (tails_of_mod (inO K π) y fun b => ?_),
    hausdorff_pair (red K) _ y (ker_red hπ) (eq_zero_of_mul_pi hπ) (perfection_haus h1)⟩
  obtain ⟨t, ht⟩ := perfection_tails h1 fun n => red K (b n)
  choose s hs using fun n => red_surjective K (t n)
  have : ∀ n, ∃ c, b n - (s n - y * s (n + 1)) = inO K π * c := fun n =>
    (red_eq_iff hπ _ _).1 (by rw [map_sub, map_mul, hs, hs]; exact ht n)
  choose c hc using this
  exact ⟨s, c, fun n => by linear_combination hc n⟩
end GlobalTheory.AinfK
