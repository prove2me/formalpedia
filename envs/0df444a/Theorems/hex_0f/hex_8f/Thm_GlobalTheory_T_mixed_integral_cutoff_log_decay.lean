-- Prove2me | Theorems.hex_0f.hex_8f.Thm_GlobalTheory_T_mixed_integral_cutoff_log_decay
-- name    : GlobalTheory.T.mixed_integral_cutoff_log_decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:44:02.10854+00:00
-- url     : https://prove2.me/theorems/0f8f2a32-4534-55d9-8e2a-c9cb4f0bfd2b
-- title:
--   T: mixed integral cutoff log decay
-- statement:
--   The T construction uses the mixed integral cutoff log decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecayStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecayStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_6b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecayStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mixed_integral_cutoff_log_decay : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (Z : Set X) (r : X → ℝ) (Om : LocPot X), IsBd A Z r Om → ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, ∀ T : Fin e → LocPot X, (∀ i, ListForm A Z r Om K (T i)) → MIntegrable A T (cut Z Set.univ fun _ => 1) ∧ mInt A T (cut Z Set.univ fun _ => 1) ≤ C ∧ ∀ R : ℝ, Real.exp 1 ≤ R → mInt A T (cut Z {x | R ≤ r x} fun _ => 1) ≤ C * Real.log R ^ e / R := by sorry
