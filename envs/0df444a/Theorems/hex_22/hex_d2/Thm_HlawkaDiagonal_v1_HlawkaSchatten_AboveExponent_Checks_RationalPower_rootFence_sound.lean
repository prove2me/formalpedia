-- Prove2me | Theorems.hex_22.hex_d2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rootFence_sound
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.rootFence_sound
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T08:57:17.368485+00:00
-- url     : https://prove2.me/theorems/22d2bd39-35b1-5eb2-b18e-dda36629a506
-- title:
--   rootFence_sound
-- statement:
--   The unchanged pinned rational-power lemma rootFence_sound.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/Powers.lean; Git blob f72ab059a3da71039168cbc53949507e99096b7c; source SHA-256 0af78c1f90ebf7607f77015c1a6075afd88369f18753568bfe08cbfd113e4463; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original statement and proof; namespace and import qualification only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Theorems.hex_2e.hex_97.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rpow_natFraction_le_iff
import Theorems.hex_54.hex_40.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_le_rpow_natFraction_iff
import Theorems.hex_ae.hex_df.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rootFence_eq_true
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower

/-- A true rational fence contains the rational power of every actual real input. -/
theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.rootFence_sound {I : RatBounds} {m n : ℕ} {L U : ℚ}
    (h : rootFence I m n L U = true) {x : ℝ} (hx : Contains I x) :
    Contains (⟨L, U⟩ : RatBounds) (x ^ ((m : ℝ) / (n : ℝ))) := by sorry
