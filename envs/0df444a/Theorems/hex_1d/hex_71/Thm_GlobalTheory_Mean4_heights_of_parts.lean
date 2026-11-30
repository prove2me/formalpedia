-- Prove2me | Theorems.hex_1d.hex_71.Thm_GlobalTheory_Mean4_heights_of_parts
-- name    : GlobalTheory.Mean4.heights_of_parts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:34.973775+00:00
-- url     : https://prove2.me/theorems/1d71fd12-9394-50bf-9eb4-e96311cfa281
-- title:
--   Mean4: heights of parts
-- statement:
--   The Mean4 construction uses the heights of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightsOfParts.lean#L12-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightsOfParts.lean#L12-L46

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioHalfStatement
import Definitions.hex_28.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioUnitStatement
import Definitions.hex_53.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightsOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.heights_of_parts : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (A : SlopeTestRemainingChoices Y), ∀ (inner : Y.Pt → Prop) (hF hA : Y.Pt → ℝ), (∀ c₀ : ℝ, 0 < c₀ → ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℝ, 2 ≤ B → ∀ (u : Wt Y) (t : ℚ), IsRat Y u → supAbs Y u ≤ 1 → 0 < t → (t : ℝ) ≤ t₀ → (∀ τ, (t : ℝ) ≤ gap Y u τ) → CptGaps Y c₀ u → (∀ y, inner y → (t : ℝ) / 4 * max (hF y) 0 - C * Real.log (2 + max (hF y) 0) - C * Real.log B - C ≤ A.ht (Y.Mbar B u (t ^ 2)) y) ∧ (∀ y, ¬ inner y → -C ≤ hA y ∧ (t : ℝ) ^ 2 * hA y - C * Real.log (2 + C + hA y) - C * Real.log (B / (t : ℝ) ^ 2) - C ≤ A.ht (Y.Mbar B u (t ^ 2)) y) ∧ ∀ c, ∃ Z, A.dense c Z ∧ ∀ y ∈ Z, A.ht (Y.Mbar B u (t ^ 2)) y ≤ C * Real.log B + C) → Heights A := by sorry
