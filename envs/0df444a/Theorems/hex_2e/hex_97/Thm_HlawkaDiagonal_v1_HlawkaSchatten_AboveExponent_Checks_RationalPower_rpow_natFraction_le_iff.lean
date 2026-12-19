-- Prove2me | Theorems.hex_2e.hex_97.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rpow_natFraction_le_iff
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.rpow_natFraction_le_iff
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T08:56:27.775077+00:00
-- url     : https://prove2.me/theorems/2e97b16c-f17e-5c41-8980-54d209184e77
-- title:
--   rpow_natFraction_le_iff
-- statement:
--   The unchanged pinned rational-power lemma rpow_natFraction_le_iff.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/Powers.lean; Git blob f72ab059a3da71039168cbc53949507e99096b7c; source SHA-256 0af78c1f90ebf7607f77015c1a6075afd88369f18753568bfe08cbfd113e4463; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original statement and proof; namespace and import qualification only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Theorems.hex_87.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalPower_rpow_natFraction_pow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower

/-- Upper rational-power comparison, including zero base and zero numerator. -/
theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower.rpow_natFraction_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {m n : ℕ} (hn : 0 < n) :
    x ^ ((m : ℝ) / (n : ℝ)) ≤ y ↔ x ^ m ≤ y ^ n := by sorry
