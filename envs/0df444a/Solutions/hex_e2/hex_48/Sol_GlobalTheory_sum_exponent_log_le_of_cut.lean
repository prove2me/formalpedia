-- Prove2me | solution 1 for GlobalTheory.sum_exponent_log_le_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:25:31.391533+00:00
-- url     : https://prove2.me/submissions/6313bb7d-0e66-4e0a-b21f-66cc6e2b6bf2

import Mathlib
import Definitions.hex_77.hex_87.Def_Formalism_PieriBlockIdeals_StatementE
import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_14.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RecursionInclusionExceptional
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Definitions.hex_f8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExponentLogLeOfCut
import Theorems.hex_a0.hex_36.Thm_Formalism_CohomologicalDescent_E_exIntervalLt_of_exCut
import Theorems.hex_dd.hex_24.Thm_Formalism_CohomologicalDescent_E_recursion_sum_exceptional
import Theorems.hex_65.hex_61.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_large_parameter_facts_of_hyp
import Theorems.hex_12.hex_2d.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_small_term_bound_first
import Theorems.hex_46.hex_1d.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_small_term_bound_second
import Theorems.hex_fa.hex_18.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_small_term_bound_third
import Theorems.hex_d6.hex_cb.Thm_Formalism_CohomologicalDescent_Top_prime_count_bound_rs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Finset
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
theorem sum_of_small_terms_bound : SmallSum := by
  intro P X' A T hH hR hB hT
  have F := large_parameter_facts_of_hyp hH hR hB
  have hb := F.b_pos
  obtain ⟨-, -, -, a4, a5⟩ := small_term_bound_first P X' A T hH hR hB hT
  obtain ⟨b1, b2, b3⟩ := small_term_bound_second P X' A hH hR hB
  obtain ⟨-, -, -, c4, c5⟩ := small_term_bound_third P X' A hH hR hB
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left F.m2 hb.le]
end Formalism.CohomologicalDescent.LargeParameterEstimates
end
end
section
noncomputable section
open Finset
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
theorem tail_bound_holds : TailInequalitySum := by
  intro P X' A T hH hR hB hT
  have h := sum_of_small_terms_bound P X' A T hH hR hB hT
  unfold totalBound
  nlinarith [h.1, h.2]
end Formalism.CohomologicalDescent.LargeParameterEstimates
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
open GlobalTheory
theorem solution :
    Formalism.CohomologicalDescent.E.ExCut → ∀ (P : Par) (X' A : ℝ), P.Hyp → P.Large → LargeParameterEstimates.Rows P X' A → LargeParameterEstimates.Big P.L P.x X' A →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Wts ι), W.Ok P → Fintype.card ι = P.f → W.Sp.card ≤ 5 →
    ∀ T : ℕ, W.T2.card ≤ T → ∀ Q : Finset ℕ, (∀ l ∈ Q, l.Prime) →
    ∑ l ∈ Q, (W.Jrec7 P l : ℝ) * Real.log (l : ℝ) ≤
      30 * (T : ℝ) * (P.m : ℝ) * P.b * P.L ^ 2 + 2 * (P.m : ℝ) * P.b := by
  intro hC P X' A hH hL hR hB ι _ _ W hW hcard hSp T hT Q hQ
  have hs := Formalism.CohomologicalDescent.E.recursion_sum_exceptional (Formalism.CohomologicalDescent.E.exIntervalLt_of_exCut hC) hC Formalism.CohomologicalDescent.Top.prime_count_bound_rs
    P hH hL ι W hW hcard hSp Q hQ
  have hTf : W.T2.card ≤ P.f := by rw [← hcard]; exact Finset.card_le_univ _
  have ht := LargeParameterEstimates.tail_bound_holds P X' A _ hH hR hB hTf
  have F := LargeParameterEstimates.large_parameter_facts_of_hyp hH hR hB
  have hb : 0 ≤ P.b := F.b_pos.le
  have hm : (0 : ℝ) ≤ (P.m : ℝ) * P.b * P.L ^ 2 := by positivity
  have hTT : (W.T2.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have key : 30 * (W.T2.card : ℝ) * (P.m : ℝ) * P.b * P.L ^ 2 ≤ 30 * (T : ℝ) * (P.m : ℝ) * P.b * P.L ^ 2 := by
    nlinarith
  linarith
