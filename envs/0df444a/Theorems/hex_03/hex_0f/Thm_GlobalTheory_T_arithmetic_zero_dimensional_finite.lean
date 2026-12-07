-- Prove2me | Theorems.hex_03.hex_0f.Thm_GlobalTheory_T_arithmetic_zero_dimensional_finite
-- name    : GlobalTheory.T.arithmetic_zero_dimensional_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:01:34.338475+00:00
-- url     : https://prove2.me/theorems/030f20d5-93de-5a53-ae55-f49a62dedf45
-- title:
--   T: arithmetic zero dimensional finite
-- statement:
--   The T construction uses the arithmetic zero dimensional finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticZeroDimensionalFiniteStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticZeroDimensionalFiniteStatement.lean#L8-L10

import Mathlib
import Definitions.hex_36.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticZeroDimensionalFinite
import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_d2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticZeroDimensionalFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.arithmetic_zero_dimensional_finite : ∀ (k : Type) [CommRing k] (k' : Type) [CommRing k'] [IsDomain k'] [Algebra k k'],
    IsArithVar (spMap (algebraMap k k')) 0 → Module.Finite ℤ k' := by sorry
