-- Prove2me | Theorems.hex_2d.hex_4d.Thm_GlobalTheory_T_flag_height_I9_properties
-- name    : GlobalTheory.T.flag_height_I9_properties
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:30:27.41741+00:00
-- url     : https://prove2.me/theorems/2d4d6df5-7810-5dda-be47-2c61693414a2
-- title:
--   T: flag height I9 properties
-- statement:
--   The T construction uses the flag height I9 properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagHeightI9PropertiesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagHeightI9PropertiesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c1.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightI9Properties
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_00.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightI9PropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flag_height_I9_properties : PB.FlagHeight → PB.Inputs → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) [Nonempty Ψ], 2 ≤ N → I9 (Ψ := Ψ) (N := N) (hhFl Ψ N II) := by sorry
