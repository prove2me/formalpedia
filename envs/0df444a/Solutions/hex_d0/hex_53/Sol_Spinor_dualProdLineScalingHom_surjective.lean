-- Prove2me | solution 1 for Spinor.dualProdLineScalingHom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:15:34.610189+00:00
-- url     : https://prove2.me/submissions/a34610f9-7c63-4a5e-8d02-7effc44e2a0e

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


section
namespace QuadraticMap
namespace IsometryEquiv
variable {R M N : Type*}
variable [CommSemiring R]
variable [AddCommMonoid M] [AddCommMonoid N]
variable [Module R M] [Module R N]
end IsometryEquiv
end QuadraticMap
namespace QuadraticForm
variable {R M : Type*}
variable [CommRing R]
variable [AddCommGroup M] [Module R M]
variable [Module.Free R M] [Module.Finite R M]
end QuadraticForm
namespace Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
section SpecialOrthogonal
end SpecialOrthogonal
section DualProd
variable {K : Type*} [CommRing K]
variable {W : Type*} [AddCommGroup W] [Module K W]
variable [Invertible (2 : K)]
end DualProd
section Field
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
section DualProd
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
section BasisScaling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end BasisScaling
end DualProd
end Field
section DualProdLine
variable {K : Type*} [Field K] [Invertible (2 : K)]
omit [Invertible (2 : K)] in
private theorem dualProdLineCoordEquiv_symm_quadratic (x : K × K) :
    QuadraticForm.dualProd K K ((dualProdLineCoordEquiv (K := K)).symm x) = x.1 * x.2 := by
  rcases x with ⟨a, u⟩
  change ((a • (LinearMap.id : Module.Dual K K)) u) = a * u
  simp [smul_eq_mul]
end DualProdLine
end Spinor
end

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K] [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution :
    Function.Surjective (dualProdLineScalingHom (K := K)) := by
  intro g
  let coord : (Module.Dual K K × K) ≃ₗ[K] (K × K) := dualProdLineCoordEquiv (K := K)
  let glin : (Module.Dual K K × K) ≃ₗ[K] (Module.Dual K K × K) :=
    ((g : (QuadraticForm.dualProd K K).IsometryEquiv (QuadraticForm.dualProd K K)).toLinearEquiv :
      (Module.Dual K K × K) ≃ₗ[K] (Module.Dual K K × K))
  let h : (K × K) ≃ₗ[K] (K × K) := (coord.symm.trans glin).trans coord
  let p : K × K := h (1, 0)
  let q : K × K := h (0, 1)
  have h_preserves (x : K × K) : (h x).1 * (h x).2 = x.1 * x.2 := by
    have hmap :
        QuadraticForm.dualProd K K (glin (coord.symm x)) =
          QuadraticForm.dualProd K K (coord.symm x) := by
      simpa [glin] using
        (g : (QuadraticForm.dualProd K K).IsometryEquiv (QuadraticForm.dualProd K K)).map_app
          (coord.symm x)
    have hcoord : coord.symm (h x) = glin (coord.symm x) := by
      apply coord.injective
      simp [h]
    calc
      (h x).1 * (h x).2 = QuadraticForm.dualProd K K (coord.symm (h x)) := by
        symm
        exact dualProdLineCoordEquiv_symm_quadratic (K := K) (h x)
      _ = QuadraticForm.dualProd K K (glin (coord.symm x)) := by
        rw [hcoord]
      _ = QuadraticForm.dualProd K K (coord.symm x) := hmap
      _ = x.1 * x.2 := dualProdLineCoordEquiv_symm_quadratic (K := K) x
  have hdet : LinearEquiv.det h = 1 := by
    calc
      LinearEquiv.det h = LinearEquiv.det glin := by
        simpa [h] using (LinearEquiv.det_conj glin coord)
      _ = 1 := by
        simpa [glin] using QuadraticForm.det_eq_one (Q := QuadraticForm.dualProd K K) g
  have h_apply (x : K × K) :
      h x = (p.1 * x.1 + q.1 * x.2, p.2 * x.1 + q.2 * x.2) := by
    rcases x with ⟨x₁, x₂⟩
    have hx : ((x₁, x₂) : K × K) = x₁ • ((1, 0) : K × K) + x₂ • ((0, 1) : K × K) := by
      ext <;> simp [smul_eq_mul, mul_comm]
    rw [hx, map_add, map_smul, map_smul]
    ext <;> simp [p, q, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
  have hp_iso : p.1 * p.2 = 0 := by
    simpa [p] using h_preserves ((1, 0) : K × K)
  have hq_iso : q.1 * q.2 = 0 := by
    simpa [q] using h_preserves ((0, 1) : K × K)
  have hsum : p.1 * q.2 + q.1 * p.2 = 1 := by
    have h11 : (p.1 + q.1) * (p.2 + q.2) = 1 := by
      have h11' : (h ((1, 1) : K × K)).1 * (h ((1, 1) : K × K)).2 = 1 := by
        simpa using h_preserves ((1, 1) : K × K)
      have hh11 : h ((1, 1) : K × K) = (p.1 + q.1, p.2 + q.2) := by
        simpa [p, q] using h_apply ((1, 1) : K × K)
      rw [hh11] at h11'
      exact h11'
    calc
      p.1 * q.2 + q.1 * p.2 = (p.1 + q.1) * (p.2 + q.2) := by
        symm
        calc
          (p.1 + q.1) * (p.2 + q.2) = p.1 * p.2 + p.1 * q.2 + (q.1 * p.2 + q.1 * q.2) := by
            ring
          _ = p.1 * q.2 + q.1 * p.2 := by
            rw [hp_iso, hq_iso]
            ring
      _ = 1 := h11
  have hdet_matrix : p.1 * q.2 - q.1 * p.2 = 1 := by
    let h' : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
      ((LinearEquiv.finTwoArrow K K).trans h).trans (LinearEquiv.finTwoArrow K K).symm
    have hdet' : LinearEquiv.det h' = 1 := by
      simpa [h'] using (LinearEquiv.det_conj h (LinearEquiv.finTwoArrow K K).symm).trans hdet
    have hdet_lin : LinearMap.det (h' : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) = (1 : K) := by
      simpa [LinearEquiv.coe_det] using congrArg (fun u : Kˣ => (u : K)) hdet'
    have hmat :
        LinearMap.toMatrix' (h' : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) = !![p.1, q.1; p.2, q.2] := by
      ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix'_apply, h', h_apply, LinearEquiv.finTwoArrow]
    rw [← LinearMap.det_toMatrix' (h' : (Fin 2 → K) →ₗ[K] (Fin 2 → K)), hmat,
      Matrix.det_fin_two] at hdet_lin
    exact hdet_lin
  have hcross_zero : q.1 * p.2 = 0 := by
    have htwo : (2 : K) * (q.1 * p.2) = 0 := by
      calc
        (2 : K) * (q.1 * p.2) = (p.1 * q.2 + q.1 * p.2) - (p.1 * q.2 - q.1 * p.2) := by
          ring
        _ = 0 := by
          rw [hsum, hdet_matrix]
          ring
    exact (mul_eq_zero.mp htwo).resolve_left ((isUnit_of_invertible (2 : K)).ne_zero)
  have hpq_one : p.1 * q.2 = 1 := by
    calc
      p.1 * q.2 = p.1 * q.2 + q.1 * p.2 := by rw [hcross_zero, add_zero]
      _ = 1 := hsum
  have hp1_ne : p.1 ≠ 0 := by
    intro hp1_zero
    have : (0 : K) = 1 := by
      simpa [hp1_zero] using hpq_one
    exact zero_ne_one this
  have hq2_ne : q.2 ≠ 0 := by
    intro hq2_zero
    have : (0 : K) = 1 := by
      simpa [hq2_zero] using hpq_one
    exact zero_ne_one this
  have hp2_zero : p.2 = 0 := by
    rcases mul_eq_zero.mp hp_iso with hp1_zero | hp2_zero
    · exact False.elim (hp1_ne hp1_zero)
    · exact hp2_zero
  have hq1_zero : q.1 = 0 := by
    rcases mul_eq_zero.mp hq_iso with hq1_zero | hq2_zero
    · exact hq1_zero
    · exact False.elim (hq2_ne hq2_zero)
  let t : Kˣ := Units.mk0 q.2 hq2_ne
  have hp1_inv : p.1 = ((t : K)⁻¹) := by
    apply mul_right_cancel₀ t.ne_zero
    calc
      p.1 * (t : K) = 1 := by
        simpa [t] using hpq_one
      _ = ((t : K)⁻¹) * (t : K) := by
        exact (inv_mul_cancel₀ t.ne_zero).symm
  have hdual :
      g.1 ((LinearMap.id : Module.Dual K K), 0) =
        (((t : K)⁻¹) • (LinearMap.id : Module.Dual K K), 0) := by
    have hcoord_id : coord.symm ((1, 0) : K × K) = ((LinearMap.id : Module.Dual K K), 0) := by
      apply Prod.ext
      · apply LinearMap.ext
        intro y
        change ((dualLineCoordEquiv (K := K)).symm 1) y = (LinearMap.id : Module.Dual K K) y
        simp [dualLineCoordEquiv, smul_eq_mul]
      · change (LinearEquiv.refl K K).symm 0 = (0 : K)
        simp
    have hdual_coord : coord (g.1 ((LinearMap.id : Module.Dual K K), 0)) = p := by
      calc
        coord (g.1 ((LinearMap.id : Module.Dual K K), 0)) =
            coord (g.1 (coord.symm ((1, 0) : K × K))) := by
              rw [hcoord_id.symm]
        _ = p := by
              change coord (glin (coord.symm ((1, 0) : K × K))) = p
              simpa [h, p]
    have hdual_eval : (g.1 ((LinearMap.id : Module.Dual K K), 0)).1 1 = (t : K)⁻¹ := by
      have := congrArg Prod.fst hdual_coord
      simpa [coord, dualProdLineCoordEquiv, dualLineCoordEquiv, p, hp1_inv] using this
    have hdual_second : (g.1 ((LinearMap.id : Module.Dual K K), 0)).2 = 0 := by
      have := congrArg Prod.snd hdual_coord
      simpa [coord, dualProdLineCoordEquiv, p, hp2_zero] using this
    apply Prod.ext
    · calc
        (g.1 ((LinearMap.id : Module.Dual K K), 0)).1 =
            ((g.1 ((LinearMap.id : Module.Dual K K), 0)).1 1) •
              (LinearMap.id : Module.Dual K K) := by
              symm
              exact (dualMap_eq_smul_id (K := K) (g.1 ((LinearMap.id : Module.Dual K K), 0)).1).symm
        _ = ((t : K)⁻¹) • (LinearMap.id : Module.Dual K K) := by
              rw [hdual_eval]
    · exact hdual_second
  have hprimal : g.1 (0, (1 : K)) = (0, (t : K)) := by
    have hcoord_primal : coord.symm ((0, 1) : K × K) = (0, (1 : K)) := by
      apply Prod.ext
      · apply LinearMap.ext
        intro y
        change ((dualLineCoordEquiv (K := K)).symm 0) y = (0 : K)
        simp [dualLineCoordEquiv, smul_eq_mul]
      · change (LinearEquiv.refl K K).symm 1 = (1 : K)
        simp
    have hprimal_coord : coord (g.1 (0, (1 : K))) = q := by
      calc
        coord (g.1 (0, (1 : K))) = coord (g.1 (coord.symm ((0, 1) : K × K))) := by
          rw [hcoord_primal.symm]
        _ = q := by
          change coord (glin (coord.symm ((0, 1) : K × K))) = q
          simpa [h, q]
    have hprimal_eval : (g.1 (0, (1 : K))).1 1 = 0 := by
      have := congrArg Prod.fst hprimal_coord
      simpa [coord, dualProdLineCoordEquiv, dualLineCoordEquiv, q, hq1_zero] using this
    have hprimal_second : (g.1 (0, (1 : K))).2 = (t : K) := by
      have := congrArg Prod.snd hprimal_coord
      simpa [coord, dualProdLineCoordEquiv, q, t] using this
    apply Prod.ext
    · calc
        (g.1 (0, (1 : K))).1 = ((g.1 (0, (1 : K))).1 1) • (LinearMap.id : Module.Dual K K) := by
          symm
          exact (dualMap_eq_smul_id (K := K) (g.1 (0, (1 : K))).1).symm
        _ = 0 := by
          rw [hprimal_eval]
          simp
    · exact hprimal_second
  refine ⟨t, ?_⟩
  apply Subtype.ext
  apply DFunLike.ext
  intro x
  rcases x with ⟨d, u⟩
  have hx :
      (d, u) = (d 1) • ((LinearMap.id : Module.Dual K K), (0 : K)) + u • (0, (1 : K)) := by
    apply Prod.ext
    · simpa using dualMap_eq_smul_id (K := K) d
    · simp
  have hxy : g.1 (d, u) = (dualProdLineScalingHom (K := K) t).1 (d, u) := by
    calc
      g.1 (d, u) = g.1 ((d 1) • ((LinearMap.id : Module.Dual K K), (0 : K)) + u • (0, (1 : K))) := by
        rw [hx]
      _ = (d 1) • g.1 ((LinearMap.id : Module.Dual K K), 0) + u • g.1 (0, (1 : K)) := by
        rw [map_add, map_smul, map_smul]
      _ = (d 1) • ((((t : K)⁻¹) • (LinearMap.id : Module.Dual K K)), 0) + u • (0, (t : K)) := by
        rw [hdual, hprimal]
      _ = (((t : K)⁻¹) • d, (t : K) * u) := by
        apply Prod.ext
        · rw [dualMap_eq_smul_id (K := K) d]
          ext y
          simp [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
        · simp [smul_eq_mul, mul_comm]
      _ = (dualProdLineScalingHom (K := K) t).1 (d, u) := by
        simpa [dualProdLineScalingHom] using
          (dualProdSpecialOrthogonalOfLinearEquiv_apply_smulOfUnit
            (K := K) (a := t) (d := d) (u := u)).symm
  simpa using hxy.symm
end Spinor
