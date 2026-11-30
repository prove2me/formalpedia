-- Prove2me | solution 1 for GlobalTheory.Harm.sum_smul_mem_of_sum_pow_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:01:56.165988+00:00
-- url     : https://prove2.me/submissions/b982c547-3659-4f22-9d7d-919450078dc8

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
namespace GlobalTheory.Harm
theorem _root_.solution (W : Submodule K V) (S : Finset ι) (e : ι → ℕ) (v : ι → V)
    (h : ∀ u : K, u ≠ 0 → ∑ i ∈ S, u ^ e i • v i ∈ W) (f : ℕ → K) :
    ∑ i ∈ S, f (e i) • v i ∈ W := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  have hP : (∑ i ∈ S, Polynomial.monomial (e i) (φ (v i))) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := {0}ᶜ) ?_ (Set.finite_singleton (0 : K)).infinite_compl
    intro u hu
    have := hφ _ (h u hu)
    simp only [map_sum, map_smul, smul_eq_mul] at this
    simpa [Polynomial.eval_finset_sum, mul_comm] using this
  have := congrArg (Polynomial.lsum (R := K) (fun n => f n • (LinearMap.id : K →ₗ[K] K))) hP
  simpa [map_sum, Polynomial.lsum_apply, Polynomial.sum_monomial_index] using this
end GlobalTheory.Harm
