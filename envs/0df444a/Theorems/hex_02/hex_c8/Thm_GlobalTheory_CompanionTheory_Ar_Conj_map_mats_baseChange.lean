-- Prove2me | Theorems.hex_02.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_Conj_map_mats_baseChange
-- name    : GlobalTheory.CompanionTheory.Ar.Conj.map_mats_baseChange
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:50:42.201637+00:00
-- url     : https://prove2.me/theorems/02c87ec0-f698-5447-9148-4305e7e2c0e2
-- title:
--   Conj: map mats base Change
-- statement:
--   The Conj construction uses the map mats base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FormalDataBaseChange.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FormalDataBaseChange.lean#L9-L10

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_56.hex_9e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MapFirstPower
import Definitions.hex_8d.hex_de.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalDataBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj

theorem GlobalTheory.CompanionTheory.Ar.Conj.map_mats_baseChange : ∀ (R R₂ : Type) [CommRing R] [CommRing R₂] (f : R →+* R₂) (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (B₂ : FB R₂ d O), IsMapOf f B B₂ → (∀ a, rho B₂ a = (rho B a).map f ∧ bil (B₂.ad a) 1 1 = (bil (B.ad a) 1 1).map f) ∧ bil B₂.sy 1 1 = (bil B.sy 1 1).map f ∧ ∀ p, hw B₂ p = (hw B p).map f ∧ am B₂ p = (am B p).map f := by sorry
