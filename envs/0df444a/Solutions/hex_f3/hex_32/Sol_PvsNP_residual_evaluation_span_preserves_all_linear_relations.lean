-- Prove2me | solution 1 for PvsNP.residual_evaluation_span_preserves_all_linear_relations
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:39:05.896829+00:00
-- url     : https://prove2.me/submissions/18709b39-de4f-458a-988f-35b0dec3bd64

import Mathlib

open scoped BigOperators

set_option autoImplicit false

namespace PvsNP.MixedOrderResidualBasis

variable {K : Type*} [Field K]

def slice {Digit Suffix : Type*} (digit : Digit) :
    (Digit → Suffix → K) →ₗ[K] (Suffix → K) where
  toFun f := f digit
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Once two families of residual functions have the same span, applying
every possible next-digit restriction yields families with the same span. -/
theorem slice_step_preserves_span {Digit Suffix : Type*}
    (full basis : Set (Digit → Suffix → K))
    (represents : Submodule.span K full = Submodule.span K basis) :
    Submodule.span K (⋃ digit : Digit, slice (K := K) digit '' full) =
      Submodule.span K (⋃ digit : Digit, slice (K := K) digit '' basis) := by
  simp only [Submodule.span_iUnion, ← Submodule.map_span, represents]

def weigh {I : Type*} [Fintype I] (coefficients : I → K) :
    (I → K) →ₗ[K] K where
  toFun row := ∑ i, coefficients i * row i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c row := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The evaluation rows and any basis spanning them impose exactly the
same linear-dependence tests on a list of residual functions. -/
theorem sampled_basis_same_relations {I X : Type*} [Fintype I]
    (residual : I → X → K) (basis : Set (I → K))
    (represents : Submodule.span K (Set.range fun x i => residual i x) = Submodule.span K basis)
    (coefficients : I → K) :
    (∀ x, (∑ i, coefficients i * residual i x) = 0) ↔
      ∀ row ∈ basis, (∑ i, coefficients i * row i) = 0 := by
  let test := weigh coefficients
  have input :
      (∀ x, (∑ i, coefficients i * residual i x) = 0) ↔
        (Set.range fun x i => residual i x) ⊆ LinearMap.ker test := by
    constructor
    · rintro valid _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (valid x)
    · intro all x
      exact LinearMap.mem_ker.mp (all (Set.mem_range_self x))
  rw [input, ← Submodule.span_le, represents, Submodule.span_le]
  rfl

end PvsNP.MixedOrderResidualBasis

theorem solution {K I X : Type} [Field K] [Fintype I] (residual : I → X → K)
    (basis : Set (I → K))
    (represents : Submodule.span K (Set.range fun x i => residual i x) = Submodule.span K basis)
    (coefficients : I → K) :
    (∀ x, (∑ i, coefficients i * residual i x) = 0) ↔
      ∀ row ∈ basis, (∑ i, coefficients i * row i) = 0 := by
  exact PvsNP.MixedOrderResidualBasis.sampled_basis_same_relations residual basis represents coefficients
