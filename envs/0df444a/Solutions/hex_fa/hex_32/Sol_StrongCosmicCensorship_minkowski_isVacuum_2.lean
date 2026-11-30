-- Prove2me | solution 2 for StrongCosmicCensorship.minkowski_isVacuum
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T02:27:16.800956+00:00
-- url     : https://prove2.me/submissions/ad25681e-97b2-466e-8f7a-b86b72bb42a9

import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Theorems.hex_4b.hex_de.Thm_GeneralRelativity_minkowskiCoordinateMetric_riemann
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi

open scoped BigOperators Matrix
open GeneralRelativity

private theorem slice_derivative (x : StrongCosmicCensorship.Coords) (i : Fin 4)
    (f : StrongCosmicCensorship.Coords → ℝ) (hf : DifferentiableAt ℝ f x) :
    StrongCosmicCensorship.pd i f x = CoordinateCurvature.coordDeriv i f x := by
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq (x i)
    (hasDerivAt_update x i (x i)) (by simp)
  exact hcomp.deriv.symm

private theorem time_sign (i : Fin 4) :
    -(Sum.elim (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 3 => -1)
        (finSumFinEquiv.symm i)) =
      if i = 0 then -1 else 1 := by
  refine Fin.addCases (m := 1) (n := 3) ?_ ?_ i
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [finSumFinEquiv_symm_apply_castAdd]
    have cast_zero : (Fin.castAdd 3 (0 : Fin 1) : Fin 4) = 0 := rfl
    simp [cast_zero]
  · intro j
    rw [finSumFinEquiv_symm_apply_natAdd]
    have hj : Fin.natAdd 1 j ≠ (0 : Fin 4) := by
      intro h
      have hv := congrArg Fin.val h
      change 1 + j.val = 0 at hv
      omega
    simp [hj]

private theorem same_metric (x : StrongCosmicCensorship.Coords) :
    GeneralRelativity.minkowskiCoordinateMetric.g x = StrongCosmicCensorship.minkowski x := by
  ext i j
  change -(_root_.minkowskiMatrix (d := 3) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) =
    StrongCosmicCensorship.minkowskiMatrix i j
  unfold _root_.minkowskiMatrix LieAlgebra.Orthogonal.indefiniteDiagonal
    StrongCosmicCensorship.minkowskiMatrix
  by_cases h : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq] using time_sign i
  · have hn : (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm i ≠ finSumFinEquiv.symm j :=
      fun he => h (finSumFinEquiv.symm.injective he)
    simp only [Matrix.diagonal_apply_ne _ hn, Matrix.diagonal_apply_ne _ h, neg_zero]

private theorem same_inverse (x : StrongCosmicCensorship.Coords) :
    StrongCosmicCensorship.ginv StrongCosmicCensorship.minkowski x =
      GeneralRelativity.minkowskiCoordinateMetric.ginv x := by
  unfold StrongCosmicCensorship.ginv
  rw [← same_metric x]
  apply Matrix.inv_eq_left_inv
  exact GeneralRelativity.minkowskiCoordinateMetric.inv_right x (by
    change x ∈ (Set.univ : Set StrongCosmicCensorship.Coords)
    trivial)

private noncomputable def physicalConnection (a b c : Fin 4)
    (x : StrongCosmicCensorship.Coords) : ℝ :=
  GeneralRelativity.minkowskiCoordinateMetric.christoffel x a b c

private theorem same_connection (a b c : Fin 4) :
    StrongCosmicCensorship.christoffel StrongCosmicCensorship.minkowski a b c =
      physicalConnection a b c := by
  funext x
  unfold StrongCosmicCensorship.christoffel physicalConnection
    CoordinateMetric.christoffel CoordinateCurvature.christoffel
  rw [same_inverse]
  simp [StrongCosmicCensorship.pd, StrongCosmicCensorship.minkowski,
    GeneralRelativity.minkowskiCoordinateMetric, GeneralRelativity.minkowskiMetricField,
    CoordinateCurvature.coordDeriv]

private theorem connection_constant (a b c : Fin 4) :
    Differentiable ℝ (physicalConnection a b c) := by
  have constant : physicalConnection a b c = fun _ => 0 := by
    funext x
    simp [physicalConnection, CoordinateMetric.christoffel, CoordinateCurvature.christoffel,
      GeneralRelativity.minkowskiCoordinateMetric, GeneralRelativity.minkowskiMetricField,
      CoordinateCurvature.coordDeriv]
  rw [constant]
  exact differentiable_const _

private theorem same_riemann (x : StrongCosmicCensorship.Coords) (a b c d : Fin 4) :
    StrongCosmicCensorship.riemann StrongCosmicCensorship.minkowski a b c d x =
      GeneralRelativity.minkowskiCoordinateMetric.riemann x a b c d := by
  unfold StrongCosmicCensorship.riemann
  simp_rw [same_connection]
  rw [slice_derivative x c _ (connection_constant a d b x),
      slice_derivative x d _ (connection_constant a c b x)]
  unfold CoordinateMetric.riemann CoordinateCurvature.riemann physicalConnection
    CoordinateMetric.christoffel
  rw [Finset.sum_sub_distrib]
  ring

theorem solution : StrongCosmicCensorship.IsVacuum
    (Set.univ : Set StrongCosmicCensorship.Coords) StrongCosmicCensorship.minkowski := by
  intro x _ b d
  unfold StrongCosmicCensorship.ricci
  simp_rw [same_riemann, GeneralRelativity.minkowskiCoordinateMetric_riemann]
  simp
