-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_lin_zero_cob1_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:45.471172+00:00
-- url     : https://prove2.me/submissions/f9671476-ddc8-4efa-ae84-945402c20c7d

import Mathlib
import Definitions.hex_6b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfLinearZeroCoboundaryZeroFractions
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_c5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfLinearZeroCoboundaryZeroFractionsStatement
import Theorems.hex_da.hex_b9.Thm_GlobalTheory_LogUniq_eq_zero_of_linear_zero_coboundary_zero_fractions


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [CommRing E] [Algebra O E], IsFrame p E (RingHom.id O) → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O), IsLaw μ → ∀ R : MvPowerSeries (Fin d) E, lin R = 0 → cob1 (up E μ) R = 0 → R = 0 := by
  first | exact @GlobalTheory.LogUniq.eq_zero_of_linear_zero_coboundary_zero_fractions | exact GlobalTheory.LogUniq.eq_zero_of_linear_zero_coboundary_zero_fractions | (intros; apply GlobalTheory.LogUniq.eq_zero_of_linear_zero_coboundary_zero_fractions <;> assumption)
end _root_.GlobalTheory.T
