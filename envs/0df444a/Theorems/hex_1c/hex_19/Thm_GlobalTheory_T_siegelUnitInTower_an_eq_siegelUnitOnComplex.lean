-- Prove2me | Theorems.hex_1c.hex_19.Thm_GlobalTheory_T_siegelUnitInTower_an_eq_siegelUnitOnComplex
-- name    : GlobalTheory.T.siegelUnitInTower_an_eq_siegelUnitOnComplex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:14:59.471838+00:00
-- url     : https://prove2.me/theorems/1c19f370-abd3-44ad-a2f0-18a107f566da
-- title:
--   T: siegel Unit In Tower an eq siegel Unit On Complex
-- statement:
--   The T construction uses the siegel Unit In Tower an eq siegel Unit On Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitInTowerAnEqSiegelUnitOnComplexStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitInTowerAnEqSiegelUnitOnComplexStatement.lean#L8-L9

import Mathlib
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.KZ GlobalTheory.Sieg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegelUnitInTower_an_eq_siegelUnitOnComplex : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Tower Ω ε) (c : ℕ) (x : Fin 2 → ℚ), admitted c x → T.an (siegel T c x) = ((sgC c x : ℂ → ℂ) : Mero) := by sorry
