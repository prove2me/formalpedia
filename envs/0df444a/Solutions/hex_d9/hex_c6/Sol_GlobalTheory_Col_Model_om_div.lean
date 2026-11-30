-- Prove2me | solution 1 for GlobalTheory.Col.Model.om_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:07:36.967176+00:00
-- url     : https://prove2.me/submissions/ffbf9843-baaa-46ad-a6e7-c9b4a0479a82

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure
import Theorems.hex_88.hex_b6.Thm_GlobalTheory_Col_Model_om_order

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
namespace GlobalTheory.Col.Model
theorem _root_.solution (hu : (p : R) ∈ nonunits R) : (om p : PowerSeries R).IsWeierstrassDivisorAt (Ideal.span {(p : R)}) := by
  unfold IsWeierstrassDivisorAt
  rw [om_order p hu]
  have h : ((1 + X) ^ p : PowerSeries R) = (((1 + Polynomial.X) ^ p : Polynomial R) : PowerSeries R) := by simp
  have : coeff p (om p : PowerSeries R) = 1 := by
    rw [om, map_sub, h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, coeff_one, if_neg hp.out.ne_zero]; simp
  rw [this]; exact isUnit_one
end GlobalTheory.Col.Model
