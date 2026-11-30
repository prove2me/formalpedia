-- Prove2me | solution 1 for GlobalTheory.StdScaleLat.norm_le_one_of_isIntegral_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:05:36.216422+00:00
-- url     : https://prove2.me/submissions/951e5bd6-afdb-4b70-aa31-1d657b9611c7

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_de.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledStandardLatticePadicSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdScaleLat
namespace GlobalTheory.StdScaleLat
theorem _root_.solution {C : Type} [NormedField C] [IsUltrametricDist C] [Algebra ℤ C] (δ : C)
    (h : IsIntegral ℤ δ) : ‖δ‖ ≤ 1 := by
  obtain ⟨q, hq, hqe⟩ := h
  by_contra hlt
  rw [not_le] at hlt
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at hqe
  have h1 : δ ^ q.natDegree = - ∑ i ∈ Finset.range q.natDegree, algebraMap ℤ C (q.coeff i) * δ ^ i :=
    eq_neg_of_add_eq_zero_right hqe
  have hpos : 0 < ‖δ‖ := lt_trans zero_lt_one hlt
  have h2 : ‖∑ i ∈ Finset.range q.natDegree, algebraMap ℤ C (q.coeff i) * δ ^ i‖
      ≤ ‖δ‖ ^ q.natDegree / ‖δ‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow, le_div_iff₀ hpos]
    have hi' : i + 1 ≤ q.natDegree := Finset.mem_range.mp hi
    have hR : ‖algebraMap ℤ C (q.coeff i)‖ ≤ 1 := by
      rw [eq_intCast (algebraMap ℤ C)]; exact IsUltrametricDist.norm_intCast_le_one C (q.coeff i)
    calc ‖algebraMap ℤ C (q.coeff i)‖ * ‖δ‖ ^ i * ‖δ‖ ≤ 1 * ‖δ‖ ^ i * ‖δ‖ := by gcongr
      _ = ‖δ‖ ^ (i + 1) := by rw [one_mul, pow_succ]
      _ ≤ ‖δ‖ ^ q.natDegree := pow_le_pow_right₀ hlt.le hi'
  have h3 : ‖δ‖ ^ q.natDegree / ‖δ‖ < ‖δ‖ ^ q.natDegree := div_lt_self (by positivity) hlt
  have h4 : ‖δ ^ q.natDegree‖ = ‖δ‖ ^ q.natDegree := norm_pow _ _
  rw [h1, norm_neg] at h4
  linarith
end GlobalTheory.StdScaleLat
