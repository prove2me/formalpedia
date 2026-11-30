-- Prove2me | Theorems.hex_16.hex_50.Thm_GlobalTheory_ShellMass_locDens_contOn
-- name    : GlobalTheory.ShellMass.locDens_contOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:53:03.201229+00:00
-- url     : https://prove2.me/theorems/1650c566-9f7e-5c90-96d0-287affdef893
-- title:
--   Shell Mass: loc Dens cont On
-- statement:
--   The Shell Mass construction uses the loc Dens cont On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L376-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L376-L409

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

theorem GlobalTheory.ShellMass.locDens_contOn {Z : Set X} (hZ : IsClosed Z) {θ : Fin e → LocPot X} {u : Fin e → X → ℝ}
    (hθ : ∀ i, IsPotential A (θ i)) (hu : ∀ i, A.SmoothOn Zᶜ (u i))
    (hp : ∀ i, PshOff A Z (θ i + LocPot.ofFun (u i))) (j : Fin A.n) :
    ContinuousOn (locDens A (fun i => θ i + LocPot.ofFun (u i)) j)
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ) := by sorry
