-- Prove2me | Theorems.hex_30.hex_fc.Thm_GlobalTheory_Mean4O_Deg_mInt_update
-- name    : GlobalTheory.Mean4O.Deg.mInt_update
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:56:08.192081+00:00
-- url     : https://prove2.me/theorems/30fc709e-1a08-5a0a-8046-cd80e0f4b94e
-- title:
--   Deg: m Int update
-- statement:
--   The Deg construction uses the m Int update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChartContDiffAtTwo.lean#L70-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialChartContDiffAtTwo.lean#L70-L82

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

theorem GlobalTheory.Mean4O.Deg.mInt_update {n : ℕ} (A : FinHolAtlas (n + 1) X) (Φ : Fin (n + 1) → LocPot X) (i : Fin (n + 1)) (P : LocPot X)
    (g : X → ℝ) :
    mInt A (Function.update Φ i P) g = mInt A (Fin.cons P fun k => Φ (Equiv.swap 0 i k.succ)) g := by sorry
