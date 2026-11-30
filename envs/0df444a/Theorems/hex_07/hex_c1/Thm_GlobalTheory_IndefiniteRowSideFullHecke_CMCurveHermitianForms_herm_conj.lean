-- Prove2me | Theorems.hex_07.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMCurveHermitianForms_herm_conj
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms.herm_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:23:57.70434+00:00
-- url     : https://prove2.me/theorems/07c1c9bd-9771-4e47-bb7e-46104a874829
-- title:
--   CMCurve Hermitian Forms: herm conj
-- statement:
--   The CMCurve Hermitian Forms construction uses the herm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/CMCurveHermitianForms.lean#L125-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/CMCurveHermitianForms.lean#L125-L135

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_65.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CMCurveHermitianForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E}

theorem GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms.herm_conj (D : Datum H) (x y : D.La) : (herm D y x : 𝓞 E) = H.bar (herm D x y : 𝓞 E) := by sorry
