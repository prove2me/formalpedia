-- Prove2me | solution 1 for FourCubes.formula_cubeSum
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-11T19:28:53.427664+00:00
-- url     : https://prove2.me/submissions/1ed4e16f-0080-416a-a00d-2e8d1751ccd5

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward

set_option autoImplicit false


/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]



























private theorem conj_conj (a : Eisenstein R) : conj (conj a) = a := by
  ext <;> simp only [conj] <;> ring

private theorem conj_mul (a b : Eisenstein R) : conj (a * b) = conj a * conj b := by
  ext <;> simp only [conj, mul_re, mul_im] <;> ring

private theorem generator_mul_conj (r s : R) :
    generator r s * conj (generator r s) = scalar (norm r s) := by
  ext <;> simp only [generator, conj, norm, scalar, mul_re, mul_im] <;> ring

private theorem scalar_mul (a b : R) : scalar a * scalar b = scalar (a * b) := by
  ext <;> simp [scalar]

private theorem lambda_scalar_mul (d : R) (a : Eisenstein R) :
    lambda (scalar d * a) = d * lambda a := by
  simp [lambda, scalar]
  ring

end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}









private theorem cubeSum_scale [CommRing R] (d : R) (q : Quadruple R) :
    (q.scale d).cubeSum = d ^ 3 * q.cubeSum := by
  simp only [scale, cubeSum]
  ring



private theorem cubeSum_map [CommRing R] [CommRing S] (f : R →+* S) (q : Quadruple R) :
    (q.map f).cubeSum = f q.cubeSum := by
  simp [map, cubeSum]

end Quadruple



section Formula

variable {R : Type*} [CommRing R]


































private theorem cubic_cubeSum (v : Triple R) : (cubic v).cubeSum = 0 := by
  simp only [cubic, Quadruple.cubeSum]
  ring

private theorem cubic_eq_products (v : Triple R) : cubic v = products (lines v) := by
  ext <;>
    simp [cubic, products, lines, line1, line2, line3, line4, line5, line6,
      Eisenstein.lambda, Eisenstein.omega, Eisenstein.conj, Eisenstein.scalar] <;>
    ring



private theorem extract1 (p : Parameters R) :
    line1 (recoveryVector p) =
      (generator p.r1 p.s1 * generator p.r2 p.s2) * (factors p).h1 := by
  ext <;>
    simp [line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract2 (p : Parameters R) :
    line2 (recoveryVector p) =
      (generator p.r1 p.s1 * conj (generator p.r2 p.s2)) * (factors p).h2 := by
  ext <;>
    simp [line2, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract3 (p : Parameters R) :
    line3 (recoveryVector p) =
      (generator p.r1 p.s1 * generator p.r3 p.s3) * (factors p).h3 := by
  ext <;>
    simp [line3, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract4 (p : Parameters R) :
    line4 (recoveryVector p) =
      (generator p.r1 p.s1 * conj (generator p.r3 p.s3)) * (factors p).h4 := by
  ext <;>
    simp [line4, line1, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract5 (p : Parameters R) :
    line5 (recoveryVector p) =
      (generator p.r2 p.s2 * generator p.r3 p.s3) * (factors p).h5 := by
  ext <;>
    simp [line5, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem extract6 (p : Parameters R) :
    line6 (recoveryVector p) =
      (generator p.r2 p.s2 * conj (generator p.r3 p.s3)) * (factors p).h6 := by
  ext <;>
    simp [line6, recoveryVector, Parameters.D, Parameters.d1, Parameters.d2, Parameters.d3,
      factors, lift, v1, v2, v3, Eisenstein.scalar, Eisenstein.omega, Eisenstein.norm,
      Eisenstein.generator, Eisenstein.conj] <;>
    ring

private theorem lambda_extract {a b c x y z : Eisenstein R} {d : R}
    (h : a * b * c = scalar d) :
    lambda ((a * x) * (b * y) * (c * z)) = d * lambda (x * y * z) := by
  calc
    _ = lambda ((a * b * c) * (x * y * z)) := by
      congr 1
      ac_rfl
    _ = _ := by rw [h, Eisenstein.lambda_scalar_mul]

private theorem products_recovery (p : Parameters R) :
    products (lines (recoveryVector p)) = (products (factors p)).scale p.D := by
  let e1 := generator p.r1 p.s1
  let e2 := generator p.r2 p.s2
  let e3 := generator p.r3 p.s3
  have hD : (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) = scalar p.D := by
    simp only [e1, e2, e3, Eisenstein.generator_mul_conj, Eisenstein.scalar_mul]
    rfl
  ext
  · simp only [products, lines, Quadruple.scale, extract1, extract3, extract6,
      Eisenstein.conj_mul, Eisenstein.conj_conj]
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (conj e1 * conj e2) * (e1 * e3) * (e2 * conj e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract2, extract4, extract6,
      Eisenstein.conj_mul, Eisenstein.conj_conj, mul_neg]
    apply congrArg (fun r : R => -r)
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (conj e1 * e2) * (e1 * conj e3) * (conj e2 * e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract1, extract4, extract5,
      Eisenstein.conj_mul, Eisenstein.conj_conj, mul_neg]
    apply congrArg (fun r : R => -r)
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (e1 * e2) * (conj e1 * e3) * (conj e2 * conj e3) = _
        ac_rfl
      _ = _ := hD
  · simp only [products, lines, Quadruple.scale, extract2, extract3, extract5,
      Eisenstein.conj_mul, Eisenstein.conj_conj]
    apply lambda_extract
    calc
      _ = (e1 * conj e1) * (e2 * conj e2) * (e3 * conj e3) := by
        change (e1 * conj e2) * (conj e1 * conj e3) * (e2 * e3) = _
        ac_rfl
      _ = _ := hD

/-- The preprint's polynomial identity D G = k F(R), before cancellation. -/
private theorem formula_mul_D (p : Parameters R) :
    (formula p).scale p.D = (cubic (recoveryVector p)).scale p.k := by
  rw [formula, cubic_eq_products, products_recovery]
  ext <;> simp only [Quadruple.scale] <;> ring

end Formula



set_option maxHeartbeats 1200000 in
private theorem formula_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Parameters R) :
    (formula p).map f = formula (p.map f) := by
  ext <;>
    simp only [formula, Parameters.map, Quadruple.map, Quadruple.scale, products,
      factors, lift, v1, v2, v3, line1, line2, line3, line4, line5, line6,
      Parameters.d1, Parameters.d2, Parameters.d3, Eisenstein.lambda, Eisenstein.conj,
      Eisenstein.omega, Eisenstein.generator, Eisenstein.norm, Eisenstein.scalar,
      Eisenstein.mul_re, Eisenstein.mul_im, Eisenstein.add_re, Eisenstein.add_im,
      Eisenstein.sub_re, Eisenstein.sub_im, map_add, map_sub, map_mul, map_pow,
      map_neg, map_zero, map_one, map_ofNat]







private theorem indeterminates_D_ne_zero : indeterminates.D ≠ 0 := by
  let test : Fin 11 → ℤ := fun i => if i.val = 3 ∨ i.val = 5 ∨ i.val = 7 then 1 else 0
  have htest : MvPolynomial.eval test indeterminates.D = 1 := by
    norm_num [indeterminates, Parameters.ofValues, Parameters.D, Parameters.d1,
      Parameters.d2, Parameters.d3, Eisenstein.norm, test]
  intro h
  rw [h, map_zero] at htest
  exact zero_ne_one htest

private theorem indeterminates_cubeSum : (formula indeterminates).cubeSum = 0 := by
  have h : indeterminates.D ^ 3 * (formula indeterminates).cubeSum = 0 := by
    calc
      _ = ((formula indeterminates).scale indeterminates.D).cubeSum :=
        (Quadruple.cubeSum_scale _ _).symm
      _ = 0 := by rw [formula_mul_D, Quadruple.cubeSum_scale, cubic_cubeSum, mul_zero]
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ indeterminates_D_ne_zero)







end FourCubes

open FourCubes

theorem solution (p : Parameters ℤ) : (formula p).cubeSum = 0 := by
  let evaluate := MvPolynomial.eval p.values
  have hp : indeterminates.map evaluate = p := by
    ext <;> simp [evaluate, indeterminates, Parameters.ofValues, Parameters.map, Parameters.values]
  have h := congrArg evaluate indeterminates_cubeSum
  rw [map_zero, ← Quadruple.cubeSum_map, formula_map, hp] at h
  exact h
