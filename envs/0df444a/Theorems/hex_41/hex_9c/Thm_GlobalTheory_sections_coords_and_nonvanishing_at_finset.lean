-- Prove2me | Theorems.hex_41.hex_9c.Thm_GlobalTheory_sections_coords_and_nonvanishing_at_finset
-- name    : GlobalTheory.sections_coords_and_nonvanishing_at_finset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:24:15.620912+00:00
-- url     : https://prove2.me/theorems/419c1c27-9817-554c-9e4b-5b4a323ac344
-- title:
--   Global Theory: sections coords and nonvanishing at finset
-- statement:
--   The Global Theory construction uses the sections coords and nonvanishing at finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsCoordsAndNonvanishingAtFinset.lean#L13-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsCoordsAndNonvanishingAtFinset.lean#L13-L80

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_97.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientJetsFderivDetNeZeroStatement
import Definitions.hex_4f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionsApproxFirstJetsPositiveStatement
import Definitions.hex_f0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsCoordsAndNonvanishingAtFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory

theorem GlobalTheory.sections_coords_and_nonvanishing_at_finset : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (H : La), (∀ i y, y ∈ (A.chart i).source → ∀ ξ : Fin n → ℂ, ξ ≠ 0 → 0 < A.leviAt i (A.ph H i) y ξ) → ∀ (T : Finset Y) (G : La), ∃ k0 : ℕ, ∀ k ≥ k0, ∃ (t0 : ι → Y → ℂ) (t : Fin n → ι → Y → ℂ) (a : ι → Y → ℂ), A.IsSec (A.kap + k • H) t0 ∧ (∀ j, A.IsSec (A.kap + k • H) (t j)) ∧ A.IsSec (A.kap + (G + k • H)) a ∧ ∀ P ∈ T, t0 (A.pick P) P ≠ 0 ∧ A.IsCoordAt t0 t P ∧ a (A.pick P) P ≠ 0 := by sorry
