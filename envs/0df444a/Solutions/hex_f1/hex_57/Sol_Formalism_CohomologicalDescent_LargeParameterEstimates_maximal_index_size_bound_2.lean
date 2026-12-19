-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LargeParameterEstimates.maximal_index_size_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:15:51.790156+00:00
-- url     : https://prove2.me/submissions/168a7344-c696-480e-8f03-8e250db6743d

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_65.hex_61.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_large_parameter_facts_of_hyp
import Theorems.hex_49.hex_9a.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_polynomial_inequality_large_x

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
theorem _root_.solution : KmaxSize := by
  intro P X' A hH hR hB
  have F := large_parameter_facts_of_hyp hH hR hB
  have hb := F.b_pos
  have hm : (0 : ℝ) < P.m := by linarith [F.m2]
  have hn : (0 : ℝ) < P.n := by linarith [F.n1]
  have ht : (0 : ℝ) < P.t := by linarith [F.t1]
  have hk0 : (0 : ℝ) ≤ P.k := Nat.cast_nonneg _
  have hLp : 0 < P.L := by linarith [F.L_ge]
  have hS0 : 0 ≤ P.S := by linarith [F.S1]
  have hA0 : 0 ≤ A := by linarith [F.A_ge]
  have hx0 : 0 ≤ P.x := by linarith [F.x_ge]
  have hN0 : 0 ≤ P.N := by unfold Par.N; positivity
  have hNt0 : 0 < P.N + (P.t : ℝ) := by linarith
  have hD1pos : 0 < (P.n : ℝ) * (P.t : ℝ) ^ 2 * (P.N + (P.t : ℝ)) * P.L ^ 2 :=
    mul_pos (mul_pos (mul_pos hn (pow_pos ht 2)) hNt0) (pow_pos hLp 2)
  have hD2 : 0 ≤ (P.k : ℝ) * (P.n : ℝ) ^ 2 * (P.S + (P.t : ℝ) + P.L) :=
    mul_nonneg (mul_nonneg hk0 (sq_nonneg _)) (by linarith)
  have hDpos : 0 < (P.n : ℝ) * (P.t : ℝ) ^ 2 * (P.N + (P.t : ℝ)) * P.L ^ 2
      + (P.k : ℝ) * (P.n : ℝ) ^ 2 * (P.S + (P.t : ℝ) + P.L) := by linarith
  have hbD : 2 * P.b / P.lstar = 2 * ((P.n : ℝ) * (P.t : ℝ) ^ 2 * (P.N + (P.t : ℝ)) * P.L ^ 2
      + (P.k : ℝ) * (P.n : ℝ) ^ 2 * (P.S + (P.t : ℝ) + P.L)) / (P.m : ℝ) := by
    unfold Par.lstar
    field_simp
    try ring
  have hnA := F.nA
  have hkA := F.kA
  have htA := F.tA
  have htt : (P.t : ℝ) ^ 2 ≤ A ^ 2 := by nlinarith [mul_le_mul htA htA ht.le hA0]
  have hnn : (P.n : ℝ) ^ 2 ≤ A ^ 2 := by nlinarith [mul_le_mul hnA hnA hn.le hA0]
  have hnt2 : (P.n : ℝ) * (P.t : ℝ) ^ 2 ≤ A ^ 3 := by
    nlinarith [mul_le_mul hnA htt (sq_nonneg _) hA0]
  have hkn2 : (P.k : ℝ) * (P.n : ℝ) ^ 2 ≤ A ^ 3 := by
    nlinarith [mul_le_mul hkA hnn (sq_nonneg _) hA0]
  have hNt : P.N + (P.t : ℝ) ≤ 2 * A * P.x := by
    nlinarith [hR.N_le, mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ P.x by linarith [F.x_ge]) hA0]
  have hD1 : (P.n : ℝ) * (P.t : ℝ) ^ 2 * (P.N + (P.t : ℝ)) * P.L ^ 2
      ≤ A ^ 3 * (2 * A * P.x) * P.L ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul hnt2 hNt hNt0.le (pow_nonneg hA0 3)) (sq_nonneg _)
  have hD2' : (P.k : ℝ) * (P.n : ℝ) ^ 2 * (P.S + (P.t : ℝ) + P.L)
      ≤ A ^ 3 * (P.S + (P.t : ℝ) + P.L) :=
    mul_le_mul_of_nonneg_right hkn2 (by linarith)
  have hDm : 2 * ((P.n : ℝ) * (P.t : ℝ) ^ 2 * (P.N + (P.t : ℝ)) * P.L ^ 2
      + (P.k : ℝ) * (P.n : ℝ) ^ 2 * (P.S + (P.t : ℝ) + P.L)) / (P.m : ℝ)
      ≤ (P.n : ℝ) * (P.t : ℝ) ^ 2 * (P.N + (P.t : ℝ)) * P.L ^ 2
      + (P.k : ℝ) * (P.n : ℝ) ^ 2 * (P.S + (P.t : ℝ) + P.L) := by
    rw [div_le_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left F.m2 hDpos.le]
  have q1 : 0 ≤ A ^ 4 * P.x * P.L ^ 2 := mul_nonneg (mul_nonneg (pow_nonneg hA0 4) hx0) (sq_nonneg _)
  have q2 : 0 ≤ A ^ 3 * (P.S + (P.t : ℝ) + P.L) := mul_nonneg (pow_nonneg hA0 3) (by linarith)
  have hc : 2 * P.b / P.lstar
      ≤ 4 * A ^ 4 * P.x * P.L ^ 2 + 2 * A ^ 3 * (P.S + (P.t : ℝ) + P.L) := by
    rw [hbD]; nlinarith [hD1, hD2', hDm, q1, q2]
  have hfin := polynomial_inequality_large_x A P.x P.L P.S P.t F.A_ge F.x_ge F.L_ge hS0 htA
  have h0 : 0 ≤ 2 * P.b / P.lstar := by
    rw [hbD]; exact div_nonneg (by linarith) hm.le
  have ha : (P.kmax : ℝ) ≤ 2 * P.b / P.lstar := by
    unfold Par.kmax; exact Nat.floor_le h0
  exact ⟨ha, hbD, hc, by linarith, by linarith⟩
end Formalism.CohomologicalDescent.LargeParameterEstimates
