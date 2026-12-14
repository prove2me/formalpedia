-- Prove2me | solution 1 for FourCubes.Minimum.independent_classes_of_component_separation
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:33:08.381238+00:00
-- url     : https://prove2.me/submissions/6af83b07-8438-4e95-88f4-31c8421887ae

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare

set_option autoImplicit false


section

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]



omit [AddMonoid Γ] in
/-- Components annihilating the ideal square separate the corresponding
nonzero homogeneous elements in the ambient quotient. When the elements
lie in the origin ideal this also separates their cotangent classes. -/
theorem _root_.solution {ι : Type*} [Fintype ι]
    (I : Ideal A) (degree : ι → Γ) (project : Γ → A →ₗ[K] A)
    (table : ι → A) (hne : ∀ i, table i ≠ 0)
    (hselect : ∀ i, project (degree i) (table i) = table i)
    (hother : ∀ i j, j ≠ i → project (degree i) (table j) = 0)
    (hvanish : ∀ i x, x ∈ I ^ 2 → project (degree i) x = 0) :
    LinearIndependent K (fun i => (I ^ 2).mkQ (table i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hc i
  let q := (I ^ 2).mkQ.restrictScalars K
  have hq : q (∑ j, coeff j • table j) = 0 := by
    rw [map_sum]
    have hsm (j : ι) : q (coeff j • table j) = coeff j • (I ^ 2).mkQ (table j) :=
      q.map_smul _ _
    simp_rw [hsm]
    exact hc
  have hmem : (∑ j, coeff j • table j) ∈ I ^ 2 :=
    (Submodule.Quotient.mk_eq_zero _).mp hq
  have h := hvanish i _ hmem
  rw [map_sum, Finset.sum_eq_single i] at h
  · rw [map_smul, hselect] at h
    exact (smul_eq_zero.mp h).resolve_right (hne i)
  · intro j _ hj
    rw [map_smul, hother i j hj, smul_zero]
  · simp

end GradedSquare



open MvPolynomial

































































section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum

end
