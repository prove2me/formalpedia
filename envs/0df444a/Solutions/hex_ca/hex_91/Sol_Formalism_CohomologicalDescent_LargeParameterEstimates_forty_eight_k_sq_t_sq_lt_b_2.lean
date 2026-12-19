-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LargeParameterEstimates.forty_eight_k_sq_t_sq_lt_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:13:08.268148+00:00
-- url     : https://prove2.me/submissions/f0c8ac55-53d4-4ef8-acbc-09cfcb796e17

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_65.hex_61.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_large_parameter_facts_of_hyp
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply


section
noncomputable section
open Finset
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
private theorem pow_le_pow_add_of_one_le {A : ℝ} (hA : 1 ≤ A) (i k : ℕ) : A ^ i ≤ A ^ (i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ]
    nlinarith [mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ A) (i + k)) (sub_nonneg.2 hA)]
end Formalism.CohomologicalDescent.LargeParameterEstimates
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
theorem _root_.solution {P : Par} {X' A : ℝ} (hH : P.Hyp) (hR : Rows P X' A)
    (hB : Big P.L P.x X' A) : 48 * (P.k : ℝ) ^ 2 * (P.t : ℝ) ^ 2 < P.b := by
  have F := large_parameter_facts_of_hyp hH hR hB
  have hA0 : 0 ≤ A := by linarith [F.A_ge]
  have hk0 : (0 : ℝ) ≤ P.k := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ P.t := Nat.cast_nonneg _
  have hx0 : 0 ≤ P.x := by linarith [F.x_ge]
  have hL0 : 0 ≤ P.L := by linarith [F.L_ge]
  have hkt : (P.k : ℝ) * P.t ≤ A ^ 2 := by nlinarith [mul_le_mul F.kA F.tA ht0 hA0]
  have hkt2 : ((P.k : ℝ) * P.t) * ((P.k : ℝ) * P.t) ≤ A ^ 2 * A ^ 2 :=
    mul_le_mul hkt hkt (mul_nonneg hk0 ht0) (by positivity)
  have h47 : A ^ 4 ≤ A ^ 7 := pow_le_pow_add_of_one_le F.A_ge 4 3
  have hA4 : 1 ≤ A ^ 4 := by simpa using pow_le_pow_add_of_one_le F.A_ge 0 4
  have hx2 : 25 ≤ P.x ^ 2 := by nlinarith [F.x_ge]
  have hL2 : 16 ≤ P.L ^ 2 := by nlinarith [mul_le_mul F.L_ge F.L_ge (by norm_num) hL0]
  have hL3 : 64 ≤ P.L ^ 3 := by nlinarith [mul_le_mul F.L_ge hL2 (by norm_num) hL0]
  have p1 : A ^ 4 * 25 ≤ A ^ 7 * P.x ^ 2 := mul_le_mul h47 hx2 (by norm_num) (by positivity)
  have p2 : A ^ 4 * 25 * 64 ≤ A ^ 7 * P.x ^ 2 * P.L ^ 3 :=
    mul_le_mul p1 hL3 (by norm_num) (by positivity)
  have hbb : P.b = Real.exp P.L := rfl
  nlinarith [hB.b3]
end Formalism.CohomologicalDescent.LargeParameterEstimates
