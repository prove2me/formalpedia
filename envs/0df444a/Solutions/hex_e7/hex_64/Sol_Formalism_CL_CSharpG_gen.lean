-- Prove2me | solution 1 for Formalism.CL.CSharpG.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:22:48.396302+00:00
-- url     : https://prove2.me/submissions/b0998735-2c16-4a51-8d46-b158f17ea84a

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_51.hex_7b.Thm_Formalism_CL_CSharpG_rp_pos
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution (g r : ℕ) (P : Polynomial ℚ_[p]) (hP : ∀ n, ‖P.coeff n‖ ≤ 1) :
    ‖coeff (p ^ (g + 1) * r) (Polynomial.aeval (hh p g) P) - P.coeff r * (p:ℚ_[p])⁻¹ ^ r‖ ≤
      (p:ℝ) ^ ((r:ℝ) - ((p - 1 : ℕ) : ℝ)) := by
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  have hm : P.coeff r * (p:ℚ_[p])⁻¹ ^ r = ∑ i ∈ range (P.natDegree + 1),
      P.coeff i * (if i = r then (p:ℚ_[p])⁻¹ ^ r else 0) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hm, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rp_pos _).le
  intro i _
  simp only [coeff_smul, smul_eq_mul]
  rw [← mul_sub, norm_mul]
  calc _ ≤ 1 * (p:ℝ) ^ ((r:ℝ) - ((p - 1 : ℕ) : ℝ)) :=
        mul_le_mul (hP i) (key g i r) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _
end Formalism.CL.CSharpG
