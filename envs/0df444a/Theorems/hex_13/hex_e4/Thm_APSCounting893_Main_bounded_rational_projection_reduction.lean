-- Prove2me | Theorems.hex_13.hex_e4.Thm_APSCounting893_Main_bounded_rational_projection_reduction
-- name    : APSCounting893.Main.bounded_rational_projection_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T14:22:31.366395+00:00
-- url     : https://prove2.me/theorems/13e41e84-c21d-52de-8892-d96b58bca8a0
-- title:
--   Bounded rational circuit reduction to a fixed CH language
-- statement:
--   There is one total language $L$ in the Counting Hierarchy with the following bounded reduction property. Let $C$ be any valid division-free rational circuit, let $F$ be its actual polynomial map, and suppose
--   $$
--   0<r=\dim\overline{F(\mathbb C^n)}^{\mathrm{Zar}}<m.
--   $$
--   Write $g$ for its gate count and $D=2^g$. APS for $C$ holds if and only if there is a natural-number affine input substitution with every coefficient at most $rD$, whose explicit restricted circuit still has image dimension $r$, and for every natural-number output matrix with coefficients at most $(r+1)D^r$, every full-dimensional projected circuit is accepted by $L$.
--
--   The restricted and projected circuits are the actual published sparse-compilation and shared-DAG composition constructors. Their polynomial images are taken over $\mathbb C$, equivalently over the algebraic closure of the rational coefficient field. The same total language $L$ works for every circuit, arity, rank and parameter choice.
--
--   This is a bounded reduction to the proved reduced-instance CH language. The theorem does not itself assert that the parameter quantifiers have already been implemented by uniform finite machines; that encoding and quantifier-closure step is separate.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Proposition 3.14, Theorem 6.4, Lemma 6.5 and proof of Theorem 1.3, printed pp. 12–14 and 25–27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_f6.hex_ad.Def_APSCounting893_Main_RationalAffineSparse
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.bounded_rational_projection_reduction :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        ∀ r : ℕ,0 < r → r < C.outputs.length →
        RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
          ((r : ℕ∞) : WithBot ℕ∞) →
        let restricted : (Fin n × Fin (r+1) → ℕ) → ArithmeticCircuit r :=
          fun s => rationalAffineInputCircuit C
            (fun x => (s (x.1,x.2.castSucc) : ℚ)) (fun i => (s (i,Fin.last r) : ℚ))
        PolynomialAPS .rational (circuitPolynomials .rational C) ↔
          ∃ s : Fin n × Fin (r+1) → ℕ,
            (∀ x,s x ≤ r*2^C.gates.length) ∧
            RSCapacity.algDim (imageClosure (rationalComplexPolynomials (restricted s)))=
              ((r : ℕ∞) : WithBot ℕ∞) ∧
            ∀ A : Fin (r+1) × Fin (restricted s).outputs.length → ℕ,
              (∀ x,A x ≤ (r+1)*(2^C.gates.length)^r) →
              RSCapacity.algDim (imageClosure (rationalComplexPolynomials
                (rationalLinearOutputCircuit (restricted s) (fun x => (A x : ℚ)))))=
                  ((r : ℕ∞) : WithBot ℕ∞) →
              L (rationalLinearOutputCircuit (restricted s) (fun x => (A x : ℚ))).encode := by sorry
