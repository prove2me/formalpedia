-- Prove2me | Theorems.hex_13.hex_c0.Thm_GlobalTheory_ZarhinFam_LevCoord_sig_eq_inl
-- name    : GlobalTheory.ZarhinFam.LevCoord.sig_eq_inl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:12:04.761691+00:00
-- url     : https://prove2.me/theorems/13c02303-c16c-58d8-a407-b2a8ff89220d
-- title:
--   Lev Coord: sig eq inl
-- statement:
--   The Lev Coord construction uses the sig eq inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinProductLevelStructureEqMkPoint.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinProductLevelStructureEqMkPoint.lean#L46-L47

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtale
import Definitions.hex_c1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinProductLevelStructureEqMkPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.LevCoord

theorem GlobalTheory.ZarhinFam.LevCoord.sig_eq_inl (k : Fin 8) (i : Fin 4) : sig k = Sum.inl i ↔ Fin.castAdd 4 i = k := by sorry
