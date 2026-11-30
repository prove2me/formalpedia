-- Prove2me | solution 1 for GlobalTheory.T.exists_sum_characters_finsum_zeros_rpow_re_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:30:28.717534+00:00
-- url     : https://prove2.me/submissions/c160af17-3165-4fab-91bb-7e7c761782cd

import Mathlib
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRpowZerosLe
import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_a4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRpowZerosLeStatement
import Theorems.hex_e3.hex_f6.Thm_GlobalTheory_Lin_ZeroSum_sum_rpow_zeros_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∃ A C η₀ : ℝ, 0 < A ∧ 0 < C ∧ 0 < η₀ ∧ ∀ (q : ℕ) [NeZero q] (T u η : ℝ), 2 ≤ T → ((q : ℝ) * T) ^ A ≤ u → 0 ≤ η → ∑ χ : DirichletCharacter ℂ q, (∑ᶠ ρ ∈ zerosBox χ (1 / 2) T ∩ {ρ | ρ.re ≤ 1 - η}, (ord χ ρ : ℝ) * u ^ (ρ.re - 1)) ≤ C * (u ^ (-η / 2) + u ^ (-η₀)) := by
  first | exact @GlobalTheory.Lin.ZeroSum.sum_rpow_zeros_le | exact GlobalTheory.Lin.ZeroSum.sum_rpow_zeros_le | (intros; apply GlobalTheory.Lin.ZeroSum.sum_rpow_zeros_le <;> assumption)
end _root_.GlobalTheory.T
