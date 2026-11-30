-- Prove2me | Theorems.hex_13.hex_21.Thm_APSCounting893_Main_prime_basis_from_short_graph
-- name    : APSCounting893.Main.prime_basis_from_short_graph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:59:23.537914+00:00
-- url     : https://prove2.me/theorems/1321e8a6-6488-4dc4-a786-df69cf832e99
-- title:
--   Actual CRT basis data extending a short value graph
-- statement:
--   Let $C$ be a total natural-number family with graph in $C_jP$ and polynomial output bit-length bound $a(|x|+1)^b$. There is one total family $H$ with
--   $$
--   \operatorname{Graph}(H)\in C_{j+65}P
--   $$
--   and bit-length bound $(1+a)(|x|+1)^{\max(1,b)}$. It retains every preceding value through $H(0x)=C(x)$ and supplies every prime residue of the actual CRT cofactors
--   $$
--   C_{B,e}=\prod_{q\in S_B\setminus\{e\}}q.
--   $$
--   Here $S_B$ contains the odd primes at most $B$. A native polynomial-time map into the same graph returns one exactly when a candidate is an odd prime at most $B$, and zero otherwise.
--
--   This constructs basis products, cofactors, and basis membership while preserving any given short graph. In particular the preceding graph may consist solely of residues of an unknown long integer; access to that integer's output bits is not required.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, CRT bases, cofactor residues, and Lemmas 4.3–4.4, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The retained graph and uniform basis-membership interface implement these stages for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.prime_basis_from_short_graph (C : Word → ℕ) (j a b : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage C))
    (hC : ∀ x,(C x).bits.length ≤ polyBound a b x.length) :
    ∃ (H : Word → ℕ) (deltaP : ℕ × ℕ → Word),
      AtCHLevel (j+65) (NaturalGraphLanguage H) ∧
      (∀ x,(H x).bits.length ≤ polyBound (1+a) (max 1 b) x.length) ∧
      (∀ x,H (false::x)=C x) ∧
      (∀ B e p : ℕ,p.Prime →
        H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=
          crtOddPrimeCofactor B e%p) ∧
      ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits ∧
      (∀ B p : ℕ,H (deltaP (B,p))=
        if p.Prime ∧ p≠2 ∧ p ≤ B then 1 else 0) := by sorry
