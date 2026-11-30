-- Prove2me | Theorems.hex_45.hex_4b.Thm_GlobalTheory_Mean4O_InterpFam_twice_differentiable_of_potential
-- name    : GlobalTheory.Mean4O.InterpFam.twice_differentiable_of_potential
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:40:57.132939+00:00
-- url     : https://prove2.me/theorems/454b001a-1ff1-5891-b93a-e46dd0f687c5
-- title:
--   Interp Fam: twice differentiable of potential
-- statement:
--   The Interp Fam construction uses the twice differentiable of potential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwiceDifferentiableOfPotential.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwiceDifferentiableOfPotential.lean#L20-L22

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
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
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InterpFam
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}

theorem GlobalTheory.Mean4O.InterpFam.twice_differentiable_of_potential {P : LocPot X} (hP : IsPotential A P) {j : Fin A.n} {y : Fin e → ℂ}
    (hy : y ∈ (A.chart j).target) : TwiceDifferentiableInChart A P j y := by sorry
