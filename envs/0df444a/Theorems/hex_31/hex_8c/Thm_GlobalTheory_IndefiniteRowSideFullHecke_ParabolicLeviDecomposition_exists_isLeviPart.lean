-- Prove2me | Theorems.hex_31.hex_8c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ParabolicLeviDecomposition_exists_isLeviPart
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.exists_isLeviPart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:17:03.372572+00:00
-- url     : https://prove2.me/theorems/318c86c0-91e5-5273-8387-82c13308197a
-- title:
--   Parabolic Levi Decomposition: exists is Levi Part
-- statement:
--   The Parabolic Levi Decomposition construction uses the exists is Levi Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ParabolicLeviDecomposition.lean#L138-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ParabolicLeviDecomposition.lean#L138-L145

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.SmGL GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition
variable (F : Type) [Field F] [NumberField F] (r : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F)))
variable {F r S} (P : ∀ v : S, ParabLevi (Fv F v.1) r)

theorem GlobalTheory.IndefiniteRowSideFullHecke.ParabolicLeviDecomposition.exists_isLeviPart {K : Subgroup (GS F r S)} (h : ∀ x, ∃ q ∈ QS P, ∃ k ∈ K, x = q * k) :
    ∃ μ, IsLeviPart P K μ := by sorry
