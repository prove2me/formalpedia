-- Prove2me | Theorems.hex_3d.hex_ba.Thm_APSCounting893_Main_generator_sampled_circuit_coefficient_nodes
-- name    : APSCounting893.Main.generator_sampled_circuit_coefficient_nodes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T08:55:32.008431+00:00
-- url     : https://prove2.me/theorems/3dbadcdc-012a-5dc8-874f-5a70b40b5c45
-- title:
--   Uniform five-variable coefficient access for actual auxiliary forms with power-basis sample coordinates
-- statement:
--   There is a fixed-level Counting Hierarchy oracle, with uniform exponential output-bit bounds and positive rational-node denominators, that accesses the coefficients of the actual homogeneous auxiliary-system input forms with power-basis sample parameters.
--
--   Let $C$ be any valid division-free rational circuit in $n$ variables with $n+1$ outputs. Append an integer-coordinate list and a binary block length $b$. The $j$-th sample parameter is the actual polynomial whose coefficient of $z^r$, for $r<b$, is the list entry at $jb+r$, with missing entries interpreted as zero. Form the actual graph equations, line equations, common-degree homogenizations, monomial perturbations and quadratic infinity filter. Regard each homogeneous-form coefficient as a polynomial in the five variables
--   $$
--   (z,\epsilon,w,t,T).
--   $$
--   For every polynomial-time computable Kronecker box base, a polynomial-time query map returns any coefficient of any such input form, with the homogeneous and five-variable exponent vectors specified by binary Kronecker indices.
--
--   The circuit is not required to have full image dimension over the rationals. The same construction therefore applies to the integer lift of a prime-field circuit and to parameter coordinates supplied for a finite extension.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, actual auxiliary forms (4.4), (5.2) and (5.3), printed pp. 18–21; uniform coefficient access in Theorem 6.4, printed pp. 25–26, and finite-field power-basis coordinates in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.Polynomial.OfFn
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.generator_sampled_circuit_coefficient_nodes (boxBase : Word → ℕ)
    (hBox : ComputableTidilyInPolyTime boxBase encBits encNat) :
    ∃ (G : Word → ℕ) (c d : ℕ) (source : Word × (ℕ × (ℕ × ℕ)) → Word),
      AtCHLevel 45403 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat (encPair encNat encNat))) encBits ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length = n+1),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        ∀ (k : Fin (n+(n+1)+1)) (t v : ℕ),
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
          rationalNodeValue G (source (x,(k.val,(t,v)))) =
            ((MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin 5)))
              (fun j : Fin 4 => MvPolynomial.X j.succ)) ((forms k).coeff (Finsupp.equivFunOnFinite.symm
              (fun i : Fin (n+(n+1)+1) => t/(D+2)^i.val%(D+2))))).coeff
                (Finsupp.equivFunOnFinite.symm (fun i : Fin 5 => v/(boxBase x)^i.val%boxBase x)) := by sorry
