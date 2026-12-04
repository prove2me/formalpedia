-- Prove2me | Theorems.hex_16.hex_ca.Thm_CrystallineSemistableComparison_Onto_chartLaws_A
-- name    : CrystallineSemistableComparison.Onto.chartLaws_A
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:55:38.621689+00:00
-- url     : https://prove2.me/theorems/16ca8834-1e35-5c2a-8eac-6d6b399699af
-- title:
--   Onto: chart Laws A
-- statement:
--   The Onto construction uses the chart Laws A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/ChartLawsA.lean#L268-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/ChartLawsA.lean#L268-L273

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_f1.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_ChartLawsA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT

theorem CrystallineSemistableComparison.Onto.chartLaws_A (K : Type) [Field K] (W Z Y : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K)) (i : W ⟶ Z)
    [IsClosedImmersion i] (π : Y ⟶ Z) (d : ℕ) (V : Z.Opens) (c : BChart q i π d V) :
    (∀ V' : Z.Opens, ∀ h : V' ≤ V, IsAffineOpen V' → ∃ c' : BChart q i π d V', (∀ j, c'.t j = rs h (c.t j)) ∧
      ∀ k, c'.C k = c.C k ⊓ π ⁻¹ᵁ V') ∧
    Nonempty (Coord q V (c.n + d)) ∧ Nonempty (Coord (i ≫ q) (i ⁻¹ᵁ V) c.n) := by sorry
