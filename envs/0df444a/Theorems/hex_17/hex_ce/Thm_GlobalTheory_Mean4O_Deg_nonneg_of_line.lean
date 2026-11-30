-- Prove2me | Theorems.hex_17.hex_ce.Thm_GlobalTheory_Mean4O_Deg_nonneg_of_line
-- name    : GlobalTheory.Mean4O.Deg.nonneg_of_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:44:42.205927+00:00
-- url     : https://prove2.me/theorems/17ce565d-97d8-533e-8e0c-8ba210c3092f
-- title:
--   Deg: nonneg of line
-- statement:
--   The Deg construction uses the nonneg of line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChartContDiffAtTwo.lean#L210-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChartContDiffAtTwo.lean#L210-L215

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

theorem GlobalTheory.Mean4O.Deg.nonneg_of_line {e : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V] (I : MultilinearMap ℝ (fun _ : Fin e => V) ℝ)
    (x y : Fin e → V) (h : ∀ t : ℝ, 0 < t → 0 ≤ I fun i => x i + t • y i) : 0 ≤ I x := by sorry
