-- Prove2me | Theorems.hex_03.hex_6d.Thm_GlobalTheory_CompanionTheory_GreenbergWiles_sum_locDeg_eq_finrank
-- name    : GlobalTheory.CompanionTheory.GreenbergWiles.sum_locDeg_eq_finrank
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:59:54.909327+00:00
-- url     : https://prove2.me/theorems/036dd51e-6daa-5ddd-b4ed-52006c5c61ca
-- title:
--   Greenberg Wiles: sum loc Deg eq finrank
-- statement:
--   The Greenberg Wiles construction uses the sum loc Deg eq finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumLocalDegreesOverL.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumLocalDegreesOverL.lean#L8-L14

import Mathlib
import Definitions.hex_d5.hex_43.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PairSums_SumPair
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDegreeSum
import Definitions.hex_9a.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumLocalDegreesOverL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate PositivityTheory.S2pt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GreenbergWiles

theorem GlobalTheory.CompanionTheory.GreenbergWiles.sum_locDeg_eq_finrank : ∀ (F : Type) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime]
    (T : Finset (HeightOneSpectrum (𝓞 F))), (∀ v, v ∈ T ↔ ((l : ℕ) : 𝓞 F) ∈ v.asIdeal) →
    ∑ v ∈ T, locDeg v = Module.finrank ℚ F := by sorry
