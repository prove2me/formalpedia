-- Prove2me | solution 1 for RMT.inner_randomMatrix_eq_sum_upperTriangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:49.792922+00:00
-- url     : https://prove2.me/submissions/7f4c2ad1-0c15-439f-865b-857db789d62c

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_db.hex_68.Thm_RMT_inner_randomMatrix_eq_sum_entries
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    (A : Fin n → Fin n → Ω → ℝ) (hsym : ∀ ω i j, A i j ω = A j i ω)
    (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((randomMatrix A ω).toEuclideanLin x) x =
      ∑ p : UpperTriangleIndex n,
        upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω := by
  classical
  let f : Fin n × Fin n → ℝ := fun p => (x p.2 * x p.1) * A p.1 p.2 ω
  let U := UpperTriangleIndex n
  let D := {p : U // p.val.1 = p.val.2}
  let O := {p : U // p.val.1 ≠ p.val.2}
  let L := {p : Fin n × Fin n // ¬p.1 ≤ p.2}
  let g : U → ℝ := fun p => upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω
  have hsplit_full :
      (∑ p : U, f p.val) + (∑ p : L, f p.val) =
        ∑ p : Fin n × Fin n, f p :=
    Fintype.sum_subtype_add_sum_subtype (fun p : Fin n × Fin n => p.1 ≤ p.2) f
  have hsplit_upper_f :
      (∑ p : D, f p.val.val) + (∑ p : O, f p.val.val) = ∑ p : U, f p.val :=
    Fintype.sum_subtype_add_sum_subtype (fun p : U => p.val.1 = p.val.2)
      (fun p : U => f p.val)
  have hsplit_upper_g :
      (∑ p : D, g p.val) + (∑ p : O, g p.val) = ∑ p : U, g p :=
    Fintype.sum_subtype_add_sum_subtype (fun p : U => p.val.1 = p.val.2) g
  let swapLower : L ≃ O :=
  { 
    toFun q :=
      let hlt : q.val.2 < q.val.1 := lt_of_not_ge q.property
      ⟨⟨(q.val.2, q.val.1), le_of_lt hlt⟩, ne_of_lt hlt⟩
    invFun p :=
      ⟨(p.val.val.2, p.val.val.1), by
        intro hle
        exact p.property (le_antisymm p.val.property hle)⟩
    left_inv q := by
      ext <;> rfl
    right_inv p := by
      ext <;> rfl }
  have hlower : (∑ p : L, f p.val) = ∑ p : O, f p.val.val := by
    refine Fintype.sum_equiv swapLower (fun p : L => f p.val) (fun p : O => f p.val.val) ?_
    intro p
    simp [swapLower, f]
    rw [hsym ω p.val.1 p.val.2]
    ring
  have hdiag : (∑ p : D, g p.val) = ∑ p : D, f p.val.val := by
    apply Finset.sum_congr rfl
    intro p _
    simp [g, f, upperTriangleQuadraticCoeff, p.property]
  have hoff : (∑ p : O, g p.val) = 2 * ∑ p : O, f p.val.val := by
    calc
      (∑ p : O, g p.val) = ∑ p : O, 2 * f p.val.val := by
        apply Finset.sum_congr rfl
        intro p _
        simp [g, f, upperTriangleQuadraticCoeff, p.property]
        ring
      _ = 2 * ∑ p : O, f p.val.val := by
        rw [Finset.mul_sum]
  calc
    inner ℝ ((randomMatrix A ω).toEuclideanLin x) x
        = ∑ p : Fin n × Fin n, f p := by
          simpa [f] using inner_randomMatrix_eq_sum_entries A ω x x
    _ = (∑ p : U, f p.val) + (∑ p : L, f p.val) := hsplit_full.symm
    _ = (∑ p : U, f p.val) + (∑ p : O, f p.val.val) := by rw [hlower]
    _ = ((∑ p : D, f p.val.val) + (∑ p : O, f p.val.val)) +
          (∑ p : O, f p.val.val) := by rw [hsplit_upper_f]
    _ = (∑ p : D, g p.val) + (∑ p : O, g p.val) := by
          rw [hdiag, hoff]
          ring
    _ = ∑ p : U, g p := hsplit_upper_g
    _ = ∑ p : UpperTriangleIndex n,
          upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω := rfl
end RMT
