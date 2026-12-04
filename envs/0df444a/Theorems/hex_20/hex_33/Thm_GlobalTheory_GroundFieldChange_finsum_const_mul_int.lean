-- Prove2me | Theorems.hex_20.hex_33.Thm_GlobalTheory_GroundFieldChange_finsum_const_mul_int
-- name    : GlobalTheory.GroundFieldChange.finsum_const_mul_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:50:48.63566+00:00
-- url     : https://prove2.me/theorems/2033f73c-d2a9-5dbe-b65d-1a4b9e654156
-- title:
--   Ground Field Change: finsum const mul int
-- statement:
--   The Ground Field Change construction uses the finsum const mul int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LineBundleIntersectionNumberGroundFieldChange.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LineBundleIntersectionNumberGroundFieldChange.lean#L9-L10

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_de.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineBundleIntersectionNumberGroundFieldChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
open GlobalTheory
open GlobalTheory.GroundFieldChange

theorem GlobalTheory.GroundFieldChange.finsum_const_mul_int (c : ℤ) (f : ℕ → ℤ) : ∑ᶠ n, c * f n = c * ∑ᶠ n, f n := by sorry
