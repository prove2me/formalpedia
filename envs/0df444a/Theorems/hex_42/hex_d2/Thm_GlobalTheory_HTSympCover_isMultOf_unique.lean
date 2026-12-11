-- Prove2me | Theorems.hex_42.hex_d2.Thm_GlobalTheory_HTSympCover_isMultOf_unique
-- name    : GlobalTheory.HTSympCover.isMultOf_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:23:58.296683+00:00
-- url     : https://prove2.me/theorems/42d2d558-86d0-5c82-b88a-817f86feb1fd
-- title:
--   HTSymp Cover: is Mult Of unique
-- statement:
--   The HTSymp Cover construction uses the is Mult Of unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaAwayPowSelf.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaAwayPowSelf.lean#L34-L42

import Mathlib
import Definitions.hex_93.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorSymplecticLevelFamilyUniversalProper
import Definitions.hex_d1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaAwayPowSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTSympCover
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R]

theorem GlobalTheory.HTSympCover.isMultOf_unique {h M : ℕ} (hh : 1 ≤ h) {a : sympSimGrp h M} {n n' : ℕ} (hn : IsMultOf a n)
    (hn' : IsMultOf a n') : (n : ZMod M) = n' := by sorry
