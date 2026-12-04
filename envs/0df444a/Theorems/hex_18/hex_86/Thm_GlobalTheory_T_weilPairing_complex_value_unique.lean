-- Prove2me | Theorems.hex_18.hex_86.Thm_GlobalTheory_T_weilPairing_complex_value_unique
-- name    : GlobalTheory.T.weilPairing_complex_value_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:01:49.819818+00:00
-- url     : https://prove2.me/theorems/188667f3-22dc-51c4-a0ff-dbba0b44ab25
-- title:
--   T: weil Pairing complex value unique
-- statement:
--   The T construction uses the weil Pairing complex value unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingComplexValueUniqueStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingComplexValueUniqueStatement.lean#L8-L9

import Mathlib
import Definitions.hex_10.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUnique
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weilPairing_complex_value_unique : ∀ (X : Scheme.{0}) (G : Over X) [GrpObj G] [IsCommMonObj G] (g : ℕ), IsAbelianScheme G → SmoothOfRelativeDimension g G.hom → ∀ (L : LB G.left), L.IsLB → ∀ (y : Sp ℂ ⟶ X) (k : ℤ) (x x' : Over.mk y ⟶ G) (c c' : ℂˣ), Out.WeilIs G L k x x' (unitOn c) → Out.WeilIs G L k x x' (unitOn c') → c = c' := by sorry
