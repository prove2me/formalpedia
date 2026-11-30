-- Prove2me | Theorems.hex_1c.hex_4d.Thm_GlobalTheory_ProperLimit_isOpen_diff_range
-- name    : GlobalTheory.ProperLimit.isOpen_diff_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:27:06.481132+00:00
-- url     : https://prove2.me/theorems/1c4d3c5f-60ef-5e66-a8f3-25a1bd27f0a9
-- title:
--   Proper Limit: is Open diff range
-- statement:
--   The Proper Limit construction uses the is Open diff range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean#L125-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversallyClosedOfIsClosedRange.lean#L125-L138

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ProperLimit

theorem GlobalTheory.ProperLimit.isOpen_diff_range {X U P S Z : Scheme.{0}} {p : X ⟶ S} {t : P ⟶ S} [IsSeparated t] {a : Z ⟶ X} {b : Z ⟶ P}
    (h : IsPullback a b p t) (i : U ⟶ X) [IsOpenImmersion i] (δ : U ⟶ Z) (hδ : δ ≫ a = i) :
    IsOpen (a ⁻¹' Set.range i \ Set.range δ) := by sorry
