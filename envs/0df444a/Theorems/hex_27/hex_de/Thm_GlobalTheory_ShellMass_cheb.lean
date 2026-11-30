-- Prove2me | Theorems.hex_27.hex_de.Thm_GlobalTheory_ShellMass_cheb
-- name    : GlobalTheory.ShellMass.cheb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:53:00.118798+00:00
-- url     : https://prove2.me/theorems/27deba6f-9a4d-5b4d-971c-5059516d8f82
-- title:
--   Shell Mass: cheb
-- statement:
--   The Shell Mass construction uses the cheb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L267-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L267-L368

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem GlobalTheory.ShellMass.cheb {Z : Set X} {r : X → ℝ} {Om : LocPot X} (hB : IsBd A Z r Om) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Fin e → X → ℝ) (M R : ℝ), 1 ≤ M → 0 < R →
      (∀ i, A.Smooth (v i) ∧ (∀ x, -M ≤ v i x ∧ v i x ≤ 0) ∧ IsPsh A (Om.rsmul K + LocPot.ofFun (v i))) →
      maMeasure A (fun i => Om.rsmul K + LocPot.ofFun (v i)) {x | x ∉ Z ∧ r x < R}ᶜ ≤
        ENNReal.ofReal (C * M ^ e / R) := by sorry
