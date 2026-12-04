-- Prove2me | Theorems.hex_38.hex_e4.Thm_GlobalTheory_InertiaEigenvalues_UnramPlace_exists_place_below
-- name    : GlobalTheory.InertiaEigenvalues.UnramPlace.exists_place_below
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:23:01.208822+00:00
-- url     : https://prove2.me/theorems/38e4bf50-4fae-5ff3-af90-d3e8c47c2065
-- title:
--   Unram Place: exists place below
-- statement:
--   The Unram Place construction uses the exists place below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniquePlaceBelowOfUnramifiedPlaceOverPrime.lean#L7-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniquePlaceBelowOfUnramifiedPlaceOverPrime.lean#L7-L30

import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_6f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniquePlaceBelowOfUnramifiedPlaceOverPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.InertiaEigenvalues GlobalTheory.InertiaEigenvalues.UnramPlace

theorem GlobalTheory.InertiaEigenvalues.UnramPlace.exists_place_below : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L) (l : ℕ), l.Prime → ∀ la : HeightOneSpectrum (𝓞 L), ((l : ℕ) : 𝓞 L) ∈ la.asIdeal → GlobalTheory.IndefiniteRowSideFullHecke.TwistSeries.UnramAt φ {la} → ∃ p : HeightOneSpectrum (𝓞 K), GlobalTheory.IndefiniteRowSideFullHecke.TwistSeries.below φ {la} = {p} ∧ ((l : ℕ) : 𝓞 K) ∈ p.asIdeal ∧ ∀ x : K, la.valuation L (φ x) = p.valuation K x := by sorry
