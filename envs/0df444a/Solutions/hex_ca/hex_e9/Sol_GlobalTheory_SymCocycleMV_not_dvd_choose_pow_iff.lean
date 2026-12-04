-- Prove2me | solution 1 for GlobalTheory.SymCocycleMV.not_dvd_choose_pow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:29:20.509492+00:00
-- url     : https://prove2.me/submissions/6b886ad1-b7c7-4703-8952-3494d7026ef7

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulProdChoose
import Theorems.hex_f3.hex_de.Thm_GlobalTheory_SymCocycleMV_choose_pow_modEq
import Theorems.hex_4b.hex_c7.Thm_GlobalTheory_PrincipalCompletion_dvd_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
open GlobalTheory GlobalTheory.SymCocycleMV
namespace GlobalTheory.SymCocycleMV
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] (j x : ℕ) :
    ¬ p ∣ x.choose (p ^ j) ↔ ¬ p ∣ x / p ^ j :=
  not_congr ((choose_pow_modEq p j x).dvd_iff dvd_rfl)
end GlobalTheory.SymCocycleMV
