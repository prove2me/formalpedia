-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.IsOrthonormal.linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:12.894591+00:00
-- url     : https://prove2.me/submissions/8d6cb37e-eb2d-4708-b54f-954b8f297bdc

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
namespace GlobalTheory.FiniteOrders
namespace IsOrthonormal
theorem _root_.solution {ι : Type*} [DecidableEq ι] {s : ι → V}
    (hs : IsOrthonormal h s) : LinearIndependent K s := by
  rw [linearIndependent_iff']
  intro t g hg i hi
  have := congrArg (fun v => h v (s i)) hg
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hs _ i, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hi, if_true, map_zero,
    LinearMap.zero_apply] at this
  exact this
end IsOrthonormal
end GlobalTheory.FiniteOrders
