-- Prove2me | Theorems.hex_00.hex_18.Thm_GlobalTheory_Published_ArExists_arFormExists
-- name    : GlobalTheory.Published.ArExists.arFormExists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:08:38.493302+00:00
-- url     : https://prove2.me/theorems/0018b457-78a3-5eba-b4a8-55b04f193101
-- title:
--   Ar Exists: ar Form Exists
-- statement:
--   The Ar Exists construction uses the ar Form Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ArFormExists.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ArFormExists.lean#L15-L15

import Mathlib
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.ArExists.arFormExists (h : ArExists) : ArFormExists := by sorry
