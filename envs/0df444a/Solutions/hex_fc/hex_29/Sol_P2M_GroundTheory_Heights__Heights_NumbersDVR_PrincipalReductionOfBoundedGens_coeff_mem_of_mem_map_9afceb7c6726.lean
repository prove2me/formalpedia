-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_coeff_mem_of_mem_map_9afceb7c6726
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:52:07.200165+00:00
-- url     : https://prove2.me/submissions/f2e4bf97-07db-4f5e-95d7-b44ebfd2bff8

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A)
variable {I}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
theorem _root_.solution {g : reesAlgebra I}
    (hg : g ∈ Ideal.map (algebraMap A (reesAlgebra I)) (maximalIdeal A)) (n : ℕ) :
    (g : A[X]).coeff n ∈ maximalIdeal A * I ^ n := by
  let K : Ideal (reesAlgebra I) :=
    { carrier := {g | ∀ n, (g : A[X]).coeff n ∈ maximalIdeal A * I ^ n}
      add_mem' := fun {a b} ha hb n => by
        simpa using Ideal.add_mem _ (ha n) (hb n)
      zero_mem' := fun n => by simp
      smul_mem' := fun r a ha n => by
        rw [smul_eq_mul, Subalgebra.coe_mul, coeff_mul]
        refine Ideal.sum_mem _ fun ij hij => ?_
        obtain rfl : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        have := Ideal.mul_mem_mul ((mem_reesAlgebra_iff I _).1 r.2 ij.1) (ha ij.2)
        exact (show I ^ ij.1 * (maximalIdeal A * I ^ ij.2) ≤ maximalIdeal A * I ^ (ij.1 + ij.2) from
          le_of_eq (by rw [pow_add, mul_left_comm])) this }
  have hle : Ideal.map (algebraMap A (reesAlgebra I)) (maximalIdeal A) ≤ K := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr k
    show ((algebraMap A (reesAlgebra I) r : reesAlgebra I) : A[X]).coeff k ∈ maximalIdeal A * I ^ k
    rw [Subalgebra.coe_algebraMap, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      coeff_C]
    split_ifs with hk
    · subst hk
      simpa using hr
    · exact Submodule.zero_mem _
  exact hle hg n
end GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
