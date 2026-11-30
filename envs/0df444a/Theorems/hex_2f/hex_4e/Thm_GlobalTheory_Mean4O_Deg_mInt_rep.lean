-- Prove2me | Theorems.hex_2f.hex_4e.Thm_GlobalTheory_Mean4O_Deg_mInt_rep
-- name    : GlobalTheory.Mean4O.Deg.mInt_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:44:40.623047+00:00
-- url     : https://prove2.me/theorems/2f4e89b0-e292-53e0-bf1b-bc21bce06ca0
-- title:
--   Deg: m Int rep
-- statement:
--   The Deg construction uses the m Int rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChartContDiffAtTwo.lean#L161-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChartContDiffAtTwo.lean#L161-L166

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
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
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Deg
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [CompactSpace X] [T2Space X]
variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem GlobalTheory.Mean4O.Deg.mInt_rep (A : FinHolAtlas e X) {Q P : Fin e → LocPot X} (hQ : ∀ i, IsPotential A (Q i))
    (h : ∀ i, Rep A (Q i) (P i)) : mInt A Q (fun _ => 1) = mInt A P fun _ => 1 := by sorry
