-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.mem_span_of_levelCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:12:04.584718+00:00
-- url     : https://prove2.me/submissions/96c93979-2435-4717-b15b-57a2dcd4c9ec

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution (ϖ : O) (P : PowerSeries O) (H b : ℕ) (k : Kind)
    (hk : k ≠ Kind.up) (V : Submodule O (Fin r → O)) (w : Fin r → PowerSeries O)
    (h : LevelCond ϖ P H b k V w) : ∃ N, ∀ i, C (ϖ ^ N) * w i ∈ Ideal.span {P ^ H} := by
  cases k with
  | thin =>
    obtain ⟨N, z, hz⟩ := h
    refine ⟨N, fun i => ?_⟩
    have := congrFun hz i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  | up => exact absurd rfl hk
  | down =>
    obtain ⟨N, c, z, -, hz⟩ := h
    refine ⟨N, fun i => ?_⟩
    have := congrFun hz i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this
    rw [this, Ideal.mem_span_singleton]
    exact ⟨c i + P ^ b * z i, by rw [pow_add]; ring⟩
end Formalism.ExponentWindows.TwoDown
