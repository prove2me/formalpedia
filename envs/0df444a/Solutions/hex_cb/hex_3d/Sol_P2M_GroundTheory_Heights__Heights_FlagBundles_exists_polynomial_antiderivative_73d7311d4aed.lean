-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_exists_polynomial_antiderivative_73d7311d4aed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:04:24.394249+00:00
-- url     : https://prove2.me/submissions/21312fb7-5e49-48d4-81db-3c6e3fffd27f

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_24.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_ZonalPairingCalculus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Polynomial MeasureTheory Set
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (p : ℝ[X]) : ∃ q : ℝ[X], derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [derivative_add, ha, hb]⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel]
    congr 1
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
end GroundTheory.Heights₂.Heights.FlagBundles
