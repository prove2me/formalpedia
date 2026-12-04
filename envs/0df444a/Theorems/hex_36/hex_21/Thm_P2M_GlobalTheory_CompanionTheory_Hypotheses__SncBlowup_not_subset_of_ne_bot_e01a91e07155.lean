-- Prove2me | Theorems.hex_36.hex_21.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__SncBlowup_not_subset_of_ne_bot_e01a91e07155
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__SncBlowup_not_subset_of_ne_bot_e01a91e07155
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:52:11.765219+00:00
-- url     : https://prove2.me/theorems/3621b2af-910c-5fac-af3a-1aaa5695f22f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Snc Blowup not subset of ne bot e01a91e07155: P2 M Global Theory Companion Theory Hypotheses  Snc Blowup not subset of ne bot e01a91e07155
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Snc Blowup not subset of ne bot e01a91e07155 construction uses the P2 M Global Theory Companion Theory Hypotheses  Snc Blowup not subset of ne bot e01a91e07155 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Geometry₂/NotSubsetOfDenseCompl.lean#L76-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Geometry₂/NotSubsetOfDenseCompl.lean#L76-L85

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_50.hex_aa.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsEmptyOfEffCartierBot_aede151d28a98fb7
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂
open SncBlowup
open GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__SncBlowup_not_subset_of_ne_bot_e01a91e07155 {X : Scheme.{0}} [IsIntegral X] {I : X.IdealSheafData} (hI : I ≠ ⊥) :
    ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (I.support : Set X) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«SncBlowup».«not_subset_of_ne_bot» := P2M_GlobalTheory_CompanionTheory_Hypotheses__SncBlowup_not_subset_of_ne_bot_e01a91e07155
