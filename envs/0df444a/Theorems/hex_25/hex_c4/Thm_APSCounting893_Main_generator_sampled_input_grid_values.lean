-- Prove2me | Theorems.hex_25.hex_c4.Thm_APSCounting893_Main_generator_sampled_input_grid_values
-- name    : APSCounting893.Main.generator_sampled_input_grid_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T09:01:02.637426+00:00
-- url     : https://prove2.me/theorems/25c4c98f-b050-517b-b19b-5524e0c73f60
-- title:
--   Uniform integer-grid evaluation of the actual five-variable auxiliary-form coefficients
-- statement:
--   For every polynomial-time computable box base $B$, there is a single fixed-level Counting Hierarchy rational-node oracle and a polynomial-time query map that evaluate the actual homogeneous input-form coefficients on the integer Kronecker grid.
--
--   The inputs are a valid division-free rational circuit with $n+1$ outputs and its appended integer power-basis parameter coordinates. Form the actual auxiliary graph and line equations, their common-degree homogenizations and perturbations, and the quadratic infinity filter. Let $p(z,\epsilon,w,t,T)$ be any requested homogeneous coefficient of one of these forms, with every exponent in its support smaller than $B$. The oracle returns
--   $$
--   p\bigl(a+1,(a+1)^B,(a+1)^{B^2},(a+1)^{B^3},(a+1)^{B^4}\bigr)
--   $$
--   for every binary grid index $a$.
--
--   The values and positive denominators have uniform exponential bit bounds. Interpolation is performed over the rationals before reduction to a finite field, so an unreduced rational-node denominator never has to be inverted modulo the characteristic.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, uniform input coefficient evaluation and interpolation in Theorem 6.4, printed pp. 25–26; power-basis finite-field extension in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.Polynomial.OfFn
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.generator_sampled_input_grid_values (boxBase : Word → ℕ)
    (hBox : ComputableTidilyInPolyTime boxBase encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (source : Word × (ℕ × ℕ) → Word),
      AtCHLevel 63169 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length = n+1),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        ∀ (k : Fin (n+(n+1)+1)) (t : ℕ),
          let x := frame (C.encode++encodeList encodeInt xs)++b.bits
          let D := 2^(C.gates.length+1)
          let parameters : ℕ → Polynomial ℚ := fun j => @Polynomial.ofFn ℚ _ (fun a b => Classical.propDecidable (a=b)) b
            (fun r : Fin b => (((xs[j*b+r.val]?).getD 0) : ℚ))
          let forms : Fin (n+(n+1)+1) →
              MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial ℚ)) :=
            Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => parameters (n+n+j.val)))
              (auxiliaryPerturbedEquation
                (fun j => MvPolynomial.map Polynomial.C
                  (circuitPolynomials .rational C (Fin.cast hOutput.symm j)))
                (fun j => parameters j.val) (fun j => parameters (n+j.val)) (fun _ => D))
          let p := (MvPolynomial.eval₂Hom
            (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 5)))
            (fun j : Fin 4 => MvPolynomial.X j.succ))
              ((forms k).coeff (Finsupp.equivFunOnFinite.symm
                (fun i : Fin (n+(n+1)+1) => t/(D+2)^i.val%(D+2))))
          (∀ e ∈ p.support,∀ i,e i < boxBase x) →
          ∀ a : ℕ,rationalNodeValue G (source (frame x++a.bits,(k.val,t))) =
            MvPolynomial.eval (fun i : Fin 5 => ((a+1 : ℕ) : ℚ)^((boxBase x)^i.val)) p := by sorry
