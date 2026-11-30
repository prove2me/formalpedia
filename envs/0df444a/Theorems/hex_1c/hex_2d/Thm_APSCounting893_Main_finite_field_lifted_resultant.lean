-- Prove2me | Theorems.hex_1c.hex_2d.Thm_APSCounting893_Main_finite_field_lifted_resultant
-- name    : APSCounting893.Main.finite_field_lifted_resultant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:49:59.934887+00:00
-- url     : https://prove2.me/theorems/1c2d0204-92ff-5c46-89bf-72c47c0ffcd9
-- title:
--   Finite-extension resultants by integer lifting and polynomial remainder
-- statement:
--   Let p be a prime, let $f\in\mathbb F_p[Z]$ be irreducible, and let $g\in\mathbb Z[Z]$ be a monic lift of f. Put $E=\mathbb F_p[Z]/(f)$ and let $\kappa:\mathbb Z[Z]\to E$ be the quotient evaluation homomorphism sending Z to the distinguished root of f. Let $G_0,\ldots,G_{n-1}$ be polynomial forms with coefficients in $\mathbb Z[Z]$, and let d specify their resultant degree profile. For the fixed normalized universal integer resultant,
--   $$
--   \operatorname{Res}_d(\kappa G_0,\ldots,\kappa G_{n-1})
--   =\kappa\!\left(\operatorname{Res}_d(G_0,\ldots,G_{n-1})\bmod g\right).
--   $$
--   Moreover the integer polynomial remainder on the right has degree strictly less than the degree of g.
--
--   The homomorphism kappa performs coefficient reduction modulo p. Thus the identity realizes the finite-extension resultant by integer polynomial computation, remainder by the monic field polynomial, and reduction of the remaining coefficients modulo p. No lower characteristic bound or nonvanishing-resultant promise is imposed.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, finite-extension case, printed p. 50 (PDF page 52): Res(F_0,...,F_n)=Res(lifted F_0,...,lifted F_n) mod (p,lifted g), with monic polynomial division; universality in Definition 4.1. https://arxiv.org/pdf/2602.17904. Used by Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Remark 6.7, printed p. 27, finite-field resultant coefficient tests. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the exact algebraic reduction identity and its polynomial-remainder degree guarantee; the uniform complexity assertion is separate.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.finite_field_lifted_resultant
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    (g : Polynomial ℤ) (hMonic : g.Monic)
    (hLift : g.map (Int.castRingHom (ZMod p))=f)
    (n : ℕ) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin n) (Polynomial ℤ)) :
    let κ : Polynomial ℤ →+* AdjoinRoot f :=
      Polynomial.eval₂RingHom (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f)
    κ ((homogeneousResultant d G) %ₘ g)=
      homogeneousResultant d (fun i => MvPolynomial.map κ (G i)) ∧
      ((homogeneousResultant d G) %ₘ g).natDegree<g.natDegree := by sorry
