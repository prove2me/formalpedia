-- Prove2me | solution 2 for GlobalTheory.T.constantCoeff_iterate_p_invariantDerivation_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:24.239749+00:00
-- url     : https://prove2.me/submissions/b40b2d48-b827-4385-8c1c-000d5587ce41

import Mathlib
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIteratePInvariantDerivationMul
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_bf.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIteratePInvariantDerivationMulStatement
import Theorems.hex_2f.hex_a4.Thm_GlobalTheory_LawDer_constantCoeff_iterate_invDer_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → op μ (fun i => (X i : MvPowerSeries (Fin d) R)) (fun _ => 0) = (fun i => X i) → ∀ (u : Fin d → R) (F G : MvPowerSeries (Fin d) R), constantCoeff F = 0 → constantCoeff G = 0 → ∃ r : R, constantCoeff ((invDer μ u)^[p] (F * G)) = p * r := by
  first | exact @GlobalTheory.LawDer.constantCoeff_iterate_invDer_mul | exact GlobalTheory.LawDer.constantCoeff_iterate_invDer_mul | (intros; apply GlobalTheory.LawDer.constantCoeff_iterate_invDer_mul <;> assumption)
end _root_.GlobalTheory.T
