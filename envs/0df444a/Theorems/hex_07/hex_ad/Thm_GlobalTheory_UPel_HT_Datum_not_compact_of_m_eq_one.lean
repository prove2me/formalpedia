-- Prove2me | Theorems.hex_07.hex_ad.Thm_GlobalTheory_UPel_HT_Datum_not_compact_of_m_eq_one
-- name    : GlobalTheory.UPel.HT.Datum.not_compact_of_m_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:13:52.175334+00:00
-- url     : https://prove2.me/theorems/07ad307b-fe76-5f4c-8f13-751433b869d0
-- title:
--   Datum: not compact of m eq one
-- statement:
--   The Datum construction uses the not compact of m eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCompactOfMEqOne.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCompactOfMEqOne.lean#L91-L93

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
attribute [instance] Datum.fld Datum.nf Datum.cm Datum.rng Datum.alg _root_.GlobalTheory.UPel.HT.Datum.acg Datum.modO
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.UPel.HT.Datum.not_compact_of_m_eq_one (D : Datum p) (hm : D.m = 1) (hn : 2 ≤ D.n)
    (ha : Module.finrank ℚ D.F ≤ 2 * D.a) : ¬ D.Compact := by sorry
