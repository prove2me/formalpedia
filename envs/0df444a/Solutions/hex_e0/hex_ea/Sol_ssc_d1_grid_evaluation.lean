-- Prove2me | solution 1 for ssc_d1_grid_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:00.261902+00:00
-- url     : https://prove2.me/submissions/98b371ef-ac24-46ea-8ba2-0e60b49670ca

import Theorems.hex_31.hex_03.Thm_ssc_d1_grid_coefficients
import Theorems.hex_e0.hex_92.Thm_ssc_d1_rational_residue
import Theorems.hex_8c.hex_80.Thm_ssc_d1_integral_port
namespace FiniteGridProof
open Ssc.D1
open Ssc.D1.RingCode

private theorem lookup {B R : Type} [CommRing R] (read : B → R) (xs : List B) (i : ℕ) :
    (readPolynomial read xs).coeff i=(xs[i]?.map read).getD 0 := by
  induction xs generalizing i with
  | nil => simp [readPolynomial]
  | cons x xs ih =>
    cases i with
    | zero => simp [readPolynomial]
    | succ i => simp [readPolynomial,Polynomial.coeff_X_mul,ih]

private theorem horner {X R : Type} [CommRing R] (ops : Ssc.D1.RingCode X) (read : X → R)
    (ok : ops.Correct read) (z : X) (scalar : ℚ → X) (xs : List ℚ) :
    read (xs.foldr (fun q b => ops.add (scalar q) (ops.mul z b)) ops.zero)=
      (readPolynomial (fun q => read (scalar q)) xs).eval (read z) := by
  induction xs with
  | nil => simp [readPolynomial,ok.1]
  | cons x xs ih => simp [readPolynomial,ok.2.1,ok.2.2.2,ih]

end FiniteGridProof

theorem solution {X R : Type} [CommRing R] {a : ℕ} (ops : Ssc.D1.RingCode X) (read : X → R) (ok : ops.Correct read)
    (p : ℕ) (φ : ZMod (2^p) →+* R) (scalar : ZMod (2^p) → X) (hscalar : ∀ x, read (scalar x)=φ x)
    (center shift r : Ssc.D1.Grid a) (z : X) :
    read (ops.gridEvaluation p scalar center shift r z)=
      (Ssc.D1.integralPortShift center shift (some r)).eval₂ (φ.comp (Ssc.D1.residueHom p)) (read z) := by
  classical
  let P := Ssc.D1.integralPortShift center shift (some r)
  let xs := Ssc.D1.gridCoefficients center shift r
  let res := φ.comp (Ssc.D1.residueHom p)
  let coefficients := Ssc.D1.RingCode.readPolynomial (fun q : ℚ => read (scalar (Ssc.D1.rationalResidue p q))) xs
  have rational : (Ssc.D1.RingCode.readPolynomial id xs)=P.map Ssc.D1.dyadicIntegers.subtype :=
    (ssc_d1_grid_coefficients center shift r).trans (ssc_d1_integral_port center shift r).symm
  have reduced : coefficients=P.map res := by
    ext j
    have eq := congrArg (fun f : Polynomial ℚ => f.coeff j) rational
    change (Ssc.D1.RingCode.readPolynomial id xs).coeff j=(P.map Ssc.D1.dyadicIntegers.subtype).coeff j at eq
    rw [FiniteGridProof.lookup,Polynomial.coeff_map] at eq
    change (Ssc.D1.RingCode.readPolynomial _ xs).coeff j=_
    rw [FiniteGridProof.lookup,Polynomial.coeff_map]
    cases hit : xs[j]? with
    | none =>
      rw [hit] at eq
      have zero : P.coeff j=0 := Subtype.ext (by simpa using eq.symm)
      simp [zero]
    | some u =>
      rw [hit] at eq
      have val : u=(P.coeff j).val := by simpa using eq
      have actual := (ssc_d1_rational_residue p (P.coeff j) (P.coeff j)).1
      simp only [Option.map_some,Option.getD_some,hscalar,val]
      exact congrArg φ actual
  change read (xs.foldr (fun u b => ops.add (scalar (Ssc.D1.rationalResidue p u)) (ops.mul z b)) ops.zero)=_
  rw [FiniteGridProof.horner ops read ok z (fun q => scalar (Ssc.D1.rationalResidue p q)) xs]
  change coefficients.eval (read z)=_
  rw [reduced,Polynomial.eval_map]
