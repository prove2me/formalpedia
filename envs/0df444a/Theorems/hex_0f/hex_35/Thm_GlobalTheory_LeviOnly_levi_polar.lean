-- Prove2me | Theorems.hex_0f.hex_35.Thm_GlobalTheory_LeviOnly_levi_polar
-- name    : GlobalTheory.LeviOnly.levi_polar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:34:31.578918+00:00
-- url     : https://prove2.me/theorems/0f352416-aab0-5c79-8444-79ee427f9a8e
-- title:
--   Levi Only: levi polar
-- statement:
--   The Levi Only construction uses the levi polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MIntEqOfLeviEq.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MIntEqOfLeviEq.lean#L12-L19

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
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
open GlobalTheory GlobalTheory.LeviOnly

theorem GlobalTheory.LeviOnly.levi_polar {D : ℕ} {f : (Fin D → ℂ) → ℝ} {z : Fin D → ℂ} (hf : ContDiffAt ℝ 2 f z) (a b : Fin D → ℂ) :
    fderiv ℝ (fderiv ℝ f) z a b + fderiv ℝ (fderiv ℝ f) z (Complex.I • a) (Complex.I • b) =
      2 * (levi f z (a + b) - levi f z a - levi f z b) := by sorry
