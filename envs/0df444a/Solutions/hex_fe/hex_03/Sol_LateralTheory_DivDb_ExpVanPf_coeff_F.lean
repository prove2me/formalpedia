-- Prove2me | solution 1 for LateralTheory.DivDb.ExpVanPf.coeff_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:55:41.415828+00:00
-- url     : https://prove2.me/submissions/e87fe9ba-603b-463b-b7bf-74380fa89262

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ea.hex_e2.Def_Development_EtaleCohomology_DivisorCycles_ExpVanPf
import Theorems.hex_95.hex_d4.Thm_LateralTheory_DivDb_ExpVanPf_cc_F
import Theorems.hex_2d.hex_dc.Thm_LateralTheory_DivDb_ExpVanPf_deriv_F

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ExpVanPf
open LateralTheory.DivDb
variable {C : Type} [Field C] [CharZero C] {N : ℕ}
namespace LateralTheory.DivDb.ExpVanPf
theorem _root_.solution (hT : TanField) (S : Submonoid (Mat C N)) (Y : Mat C N) (hY : Y ∈ Tan (S : Set (Mat C N))) :
    ∀ k, ∀ f ∈ Van (S : Set (Mat C N)), PowerSeries.coeff k (F Y f) = 0 := by
  intro k
  induction k with
  | zero =>
    intro f hf
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, cc_F]
    exact hf 1 S.one_mem
  | succ k ih =>
    intro f hf
    have h := ih _ ((hT C N S Y).1 hY f hf)
    rw [← deriv_F, PowerSeries.coeff_derivative] at h
    have : ((k:C) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact (mul_eq_zero.mp h).resolve_right this
end LateralTheory.DivDb.ExpVanPf
