-- Prove2me | Theorems.hex_09.hex_11.Thm_APSCounting893_Main_prime_field_power_basis_multiplication
-- name    : APSCounting893.Main.prime_field_power_basis_multiplication
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:05:55.745929+00:00
-- url     : https://prove2.me/theorems/0911ba8e-b964-5871-804c-dfd4a7caaa6b
-- title:
--   Uniform finite binary multiplication in power-basis coefficient representations
-- statement:
--   There is one polynomial-time finite binary computation $M$ for multiplication in the supported power-basis representations.
--
--   Let $p$ be any prime, let $f\in\mathbb F_p[Z]$ be monic of positive degree $d$, and let $g,h\in\mathbb F_p[Z]$ with $\deg h<d$. On input the binary characteristic and the lists of canonical integer coefficients of $f,g,h$, the computation returns exactly
--   $$
--   M(p,f,g,h)=
--   \bigl(\operatorname{coeff}_i((gh)\bmod f)\bigr)_{0\le i<d}.
--   $$
--   Every output coordinate is the canonical integer residue in $[0,p)$. The same machine works for all prime characteristics and degrees.
--
--   For irreducible $f$, this is multiplication in the actual finite extension $\mathbb F_p[Z]/(f)$. The result also applies to every monic positive-degree modulus and does not require a degree bound on the explicitly represented factor $g$.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Lemma 2.13 and its proof, printed p. 15 (PDF p. 17), and Theorem 6.7, printed pp. 48–49 (PDF pp. 50–51), https://arxiv.org/pdf/2602.17904: power-basis finite-field arithmetic and reduction modulo the defining polynomial. Used by Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This theorem formalizes the single-generator multiplication step of that representation.

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.prime_field_power_basis_multiplication :
    ∃M:ℕ × (List ℕ × (List ℕ × List ℕ)) → List ℕ,
      ComputableTidilyInPolyTime M
        (encPair encNat (encPair (encList encNat) (encPair (encList encNat) (encList encNat))))
        (encList encNat) ∧
      ∀ (p:ℕ) (hp:p.Prime) (f g h:Polynomial (ZMod p)),
        f.Monic → 0 < f.natDegree → h.natDegree < f.natDegree →
        M (p,((List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val),
          ((List.range (g.natDegree+1)).map (fun i=>(g.coeff i).val),
          (List.range (h.natDegree+1)).map (fun i=>(h.coeff i).val))))=
          (List.range f.natDegree).map (fun i=>(((g*h)%ₘ f).coeff i).val) := by sorry
