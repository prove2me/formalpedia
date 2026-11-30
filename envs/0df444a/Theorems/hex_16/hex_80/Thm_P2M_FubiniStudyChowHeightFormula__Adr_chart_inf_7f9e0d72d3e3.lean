-- Prove2me | Theorems.hex_16.hex_80.Thm_P2M_FubiniStudyChowHeightFormula__Adr_chart_inf_7f9e0d72d3e3
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_chart_inf_7f9e0d72d3e3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:33.183373+00:00
-- url     : https://prove2.me/theorems/16802d39-eaa8-5936-8f97-ea4270039eec
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr chart inf 7f9e0d72d3e3: P2 M Fubini Study Chow Height Formula  Adr chart inf 7f9e0d72d3e3
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr chart inf 7f9e0d72d3e3 construction uses the P2 M Fubini Study Chow Height Formula  Adr chart inf 7f9e0d72d3e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L208-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L208-L219

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}

theorem P2M_FubiniStudyChowHeightFormula__Adr_chart_inf_7f9e0d72d3e3 (hs : IsSeparated s) (U V : Chart s) : ∃ W : Chart s, W.1.1 = U.1.1 ⊓ V.1.1 := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«chart_inf» := P2M_FubiniStudyChowHeightFormula__Adr_chart_inf_7f9e0d72d3e3
