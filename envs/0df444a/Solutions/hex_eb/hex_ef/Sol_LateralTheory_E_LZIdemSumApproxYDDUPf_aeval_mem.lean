-- Prove2me | solution 1 for LateralTheory.E.LZIdemSumApproxYDDUPf.aeval_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:28:25.452766+00:00
-- url     : https://prove2.me/submissions/aeb59460-8417-4020-829b-32e9619c8282

import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
import Definitions.hex_27.hex_39.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApproxYDDUPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemSumApproxYDDUPf
variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
namespace LateralTheory.E.LZIdemSumApproxYDDUPf
theorem _root_.solution {A' : Type} [CommRing A'] [Algebra A' K] (φ : A' →+* A)
    (h : algebraMap A' K = (algebraMap A K).comp φ) (t : K) (q : A[X])
    (hq : ∀ n, q.coeff n ∈ Set.range φ) : aeval t q ∈ Algebra.adjoin A' {t} := by
  rw [aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun n _ => ?_
  obtain ⟨a', ha'⟩ := hq n
  have e : algebraMap A K (q.coeff n) = algebraMap A' K a' := by rw [h, RingHom.comp_apply, ha']
  rw [Algebra.smul_def, e]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton t)) _)
end LateralTheory.E.LZIdemSumApproxYDDUPf
