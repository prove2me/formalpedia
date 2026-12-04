-- Prove2me | Theorems.hex_04.hex_d8.Thm_GlobalTheory_T_specializes_of_pointLocalRing_le_separated
-- name    : GlobalTheory.T.specializes_of_pointLocalRing_le_separated
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:03:38.173571+00:00
-- url     : https://prove2.me/theorems/04d88b87-0afe-59a1-abb9-ea955f43a67f
-- title:
--   T: specializes of point Local Ring le separated
-- statement:
--   The T construction uses the specializes of point Local Ring le separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializesOfPointLocalRingLeSeparatedStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecializesOfPointLocalRingLeSeparatedStatement.lean#L9-L10

import Mathlib
import Definitions.hex_1b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializesOfPointLocalRingLeSeparated
import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_0f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializesOfPointLocalRingLeSeparatedStatement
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

theorem GlobalTheory.T.specializes_of_pointLocalRing_le_separated : ∀ (X : Scheme.{0}) [IsIntegral X] [X.IsSeparated] (x z : X), locRing x ≤ locRing z → z ⤳ x := by sorry
