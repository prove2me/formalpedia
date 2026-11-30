-- Prove2me | Theorems.hex_20.hex_df.Thm_GlobalTheory_interp_metric_close
-- name    : GlobalTheory.interp_metric_close
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:15:58.358913+00:00
-- url     : https://prove2.me/theorems/20df8efe-66dc-5676-90d6-671507ee3293
-- title:
--   Global Theory: interp metric close
-- statement:
--   The Global Theory construction uses the interp metric close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvexCombinationMetricSandwich.lean#L34-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConvexCombinationMetricSandwich.lean#L34-L56

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_b7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvexCombinationMetricSandwich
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
open GlobalTheory

theorem GlobalTheory.interp_metric_close : ∀ (n : ℕ) (h h₀ : Matrix (Fin n) (Fin n) ℂ) (s r R κ c : ℝ), h.PosDef → h₀.PosSemidef → 1 ≤ r → r ≤ Real.sqrt R → 1 ≤ R → 0 ≤ c → 2 * c + 2 < κ → 0 ≤ 1 - s → 1 - s ≤ (r / R) ^ κ → (((r ^ c : ℝ) : ℂ) • h - h₀).PosSemidef → ((((1 + R⁻¹ : ℝ)) : ℂ) • h - (((s : ℝ) : ℂ) • h + (((1 - s : ℝ)) : ℂ) • h₀)).PosSemidef ∧ ((((s : ℝ) : ℂ) • h + (((1 - s : ℝ)) : ℂ) • h₀) - (((1 - R⁻¹ : ℝ)) : ℂ) • h).PosSemidef := by sorry
