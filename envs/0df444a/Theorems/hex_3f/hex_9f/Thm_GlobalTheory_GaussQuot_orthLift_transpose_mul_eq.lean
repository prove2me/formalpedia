-- Prove2me | Theorems.hex_3f.hex_9f.Thm_GlobalTheory_GaussQuot_orthLift_transpose_mul_eq
-- name    : GlobalTheory.GaussQuot.orthLift_transpose_mul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:57:14.468919+00:00
-- url     : https://prove2.me/theorems/3f9f527f-1065-5540-8eb9-5a3e8968215d
-- title:
--   Gauss Quot: orth Lift transpose mul eq
-- statement:
--   The Gauss Quot construction uses the orth Lift transpose mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientBundleCurvatureFormula.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientBundleCurvatureFormula.lean#L25-L27

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_50.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleCurvatureFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.GaussQuot
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]

theorem GlobalTheory.GaussQuot.orthLift_transpose_mul_eq {H : Matrix (m ⊕ l) (m ⊕ l) ℂ} (hs : IsUnit (subGram H).det) :
    (orthLift H)ᵀ * H = quotGram H * quotMap m l := by sorry
