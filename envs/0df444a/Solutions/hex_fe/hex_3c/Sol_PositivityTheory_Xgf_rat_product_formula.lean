-- Prove2me | solution 1 for PositivityTheory.Xgf.rat_product_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:08:25.44206+00:00
-- url     : https://prove2.me/submissions/ad4a828d-868c-44bd-b3fb-07173de2e6e2

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9b.hex_02.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RatProductFormula
import Theorems.hex_37.hex_b7.Thm_PositivityTheory_Xgf_NR_good_mul
import Theorems.hex_99.hex_2d.Thm_PositivityTheory_Xgf_NR_good_inv
import Theorems.hex_db.hex_ee.Thm_PositivityTheory_Xgf_NR_good_nat
import Theorems.hex_42.hex_81.Thm_PositivityTheory_Xgf_NR_good_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
namespace PositivityTheory.Xgf
theorem _root_.solution : ∀ r : ℚ, r ≠ 0 → {p : Nat.Primes | Real.log ‖(r : ℂ_[p])‖ ≠ 0}.Finite ∧ Real.log ‖(r : ℂ)‖ + ∑ᶠ p : Nat.Primes, Real.log ‖(r : ℂ_[p])‖ = 0 := by
  intro r hr
  have hnum : r.num ≠ 0 := Rat.num_ne_zero.2 hr
  have h := NR.good_mul (by exact_mod_cast hnum) (inv_ne_zero (by exact_mod_cast r.den_nz))
    (NR.good_int r.num hnum) (NR.good_inv (NR.good_nat r.den r.den_nz))
  rw [← div_eq_mul_inv, Rat.num_div_den] at h
  exact h
end PositivityTheory.Xgf
