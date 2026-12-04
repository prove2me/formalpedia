-- Prove2me | Theorems.hex_37.hex_1f.Thm_GlobalTheory_T_hasRationalResidueField_pointLocalRing_closedPoint
-- name    : GlobalTheory.T.hasRationalResidueField_pointLocalRing_closedPoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:06:17.556417+00:00
-- url     : https://prove2.me/theorems/371f4040-d376-5262-aeb4-0c6e91b67b0b
-- title:
--   T: has Rational Residue Field point Local Ring closed Point
-- statement:
--   The T construction uses the has Rational Residue Field point Local Ring closed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasRationalResidueFieldPointLocalRingClosedPointStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasRationalResidueFieldPointLocalRingClosedPointStatement.lean#L9-L10

import Mathlib
import Definitions.hex_df.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRationalResidueFieldPointLocalRingClosedPoint
import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_be.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRationalResidueFieldPointLocalRingClosedPointStatement
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldPair
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasRationalResidueField_pointLocalRing_closedPoint : ∀ (Z : Scheme.{0}) [IsIntegral Z] (q : Z ⟶ Sp ℂ) [LocallyOfFiniteType q] (y : Z), IsClosed ({y} : Set Z) → RatRes (GlobalTheory.Cartier.constFn q) (locRing y) := by sorry
