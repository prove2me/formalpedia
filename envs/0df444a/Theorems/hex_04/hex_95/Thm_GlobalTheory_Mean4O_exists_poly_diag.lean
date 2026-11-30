-- Prove2me | Theorems.hex_04.hex_95.Thm_GlobalTheory_Mean4O_exists_poly_diag
-- name    : GlobalTheory.Mean4O.exists_poly_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:00:09.249299+00:00
-- url     : https://prove2.me/theorems/0495062e-6d7d-429d-99e7-e26be5e25d58
-- title:
--   Mean4 O: exists poly diag
-- statement:
--   The Mean4 O construction uses the exists poly diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitFamilyAndPolynomialsExist.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitFamilyAndPolynomialsExist.lean#L15-L26

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfEvalEqZeroOnOpen
import Definitions.hex_6e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CauchyLogSqrtTendstoStatement
import Definitions.hex_4f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyExistsOfCauchyStatement
import Definitions.hex_09.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimateStatement
import Definitions.hex_5b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyAndPolynomialsExist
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
open GlobalTheory GlobalTheory.Mean4O

theorem GlobalTheory.Mean4O.exists_poly_diag {σ V : Type} [Fintype σ] [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (f : MultilinearMap ℝ (fun _ : Fin n => V) ℝ) (l : (σ → ℝ) →ₗ[ℝ] V) :
    ∃ P : MvPolynomial σ ℝ, P.totalDegree ≤ n ∧ ∀ x, eval x P = f fun _ => l x := by sorry
