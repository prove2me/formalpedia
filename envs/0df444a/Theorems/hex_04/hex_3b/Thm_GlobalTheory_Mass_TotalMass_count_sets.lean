-- Prove2me | Theorems.hex_04.hex_3b.Thm_GlobalTheory_Mass_TotalMass_count_sets
-- name    : GlobalTheory.Mass.TotalMass.count_sets
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:10:24.784885+00:00
-- url     : https://prove2.me/theorems/043be63b-3052-5965-a71f-5d0c8c0e535f
-- title:
--   Total Mass: count sets
-- statement:
--   The Total Mass construction uses the count sets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TotalMassLatticesOrbitsSubspacesSharpExponent.lean#L13-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TotalMassLatticesOrbitsSubspacesSharpExponent.lean#L13-L82

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FewOrbitsSubspacesHermitianLatticeDiscriminant
import Definitions.hex_9f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassIntegralLatticesDiscriminantOrderLe
import Definitions.hex_ef.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassLatticesOrbitsSubspacesSharpExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.TotalMass

theorem GlobalTheory.Mass.TotalMass.count_sets (K : Type) [Field K] [NumberField K] (d : ℕ) : 1 ≤ d →
    ∃ T : Finset (Finset (Ideal (𝓞 K))), (T.card : ℝ) ≤ (d : ℝ) ^ Real.logb 2 (Module.finrank ℚ K) ∧
      ∀ S : Finset (Ideal (𝓞 K)), (∀ P ∈ S, P.IsMaximal ∧ 2 ≤ qIn P ∧ Ideal.absNorm P = qIn P ^ 2) →
        ∏ P ∈ S, qIn P = d → S ∈ T := by sorry
