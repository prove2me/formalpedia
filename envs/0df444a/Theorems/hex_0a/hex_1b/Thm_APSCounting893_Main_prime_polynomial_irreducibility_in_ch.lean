-- Prove2me | Theorems.hex_0a.hex_1b.Thm_APSCounting893_Main_prime_polynomial_irreducibility_in_ch
-- name    : APSCounting893.Main.prime_polynomial_irreducibility_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:52:52.90216+00:00
-- url     : https://prove2.me/theorems/0a1bd28e-b05e-5bd9-8fc1-caade463ff7b
-- title:
--   A uniform CH test for prime-field polynomial irreducibility
-- statement:
--   There is one total binary language $L$ in the Counting Hierarchy which tests irreducibility uniformly over binary prime characteristics.
--
--   For every prime $p$ and every monic polynomial $f\in\mathbb F_p[Z]$ of positive degree, encode $p$ followed by the length-delimited list of canonical residues of all coefficients of $f$, in increasing degree order. Then
--   $$
--   L(\operatorname{encode}(p,f))\iff f\text{ is irreducible in }\mathbb F_p[Z].
--   $$
--
--   The language and its hierarchy level are independent of $p$, the degree and the input length. Its answers on words outside these promises are unrestricted. This supplies a uniform validity predicate for the irreducible polynomials used to describe the large auxiliary finite fields. It does not assert the Las Vegas construction algorithm or a polynomial-time irreducibility bound.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Lemma 2.13 and its proof, printed p. 15 (PDF p. 17), https://arxiv.org/pdf/2602.17904: sampling a defining polynomial and testing irreducibility in the auxiliary-field construction. Used by Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The present statement isolates the weaker CH validity predicate needed for the mission’s uniform field descriptions.

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.prime_polynomial_irreducibility_in_ch :
    ∃L:Language,InCountingHierarchy L ∧
      ∀ (p:ℕ) (hp:p.Prime) (f:Polynomial (ZMod p)),
        f.Monic → 0 < f.natDegree →
        (L (encodeNat p++encodeList encodeNat
          ((List.range (f.natDegree+1)).map (fun i=>(f.coeff i).val))) ↔ Irreducible f) := by sorry
