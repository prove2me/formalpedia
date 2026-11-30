-- Prove2me | Theorems.hex_1c.hex_42.Thm_GlobalTheory_Mean4O_LogTail_PotOff_smoothAt
-- name    : GlobalTheory.Mean4O.LogTail.PotOff.smoothAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:13:56.960063+00:00
-- url     : https://prove2.me/theorems/1c421b7b-ce50-464e-97c3-27b69fec27d2
-- title:
--   Pot Off: smooth At
-- statement:
--   The Pot Off construction uses the smooth At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralTailBoundExists.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralTailBoundExists.lean#L35-L40

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_6b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecayStatement
import Definitions.hex_cf.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailLogIntegralBoundOfDistributionStatement
import Definitions.hex_4d.hex_c2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntA
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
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
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.LogTail
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.Mean4O.LogTail.PotOff.smoothAt {A : FinHolAtlas e X} {Z : Set X} (hZ : IsClosed Z) {P : LocPot X} (hP : PotOff A Z P)
    (x : X) (j : Fin A.n) {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) (hU : (A.chart j).symm y ∈ P.U x)
    (hyZ : (A.chart j).symm y ∉ Z) : ContDiffAt ℝ 2 (P.φ x ∘ (A.chart j).symm) y := by sorry
