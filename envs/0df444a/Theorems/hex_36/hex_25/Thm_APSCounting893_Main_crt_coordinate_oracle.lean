-- Prove2me | Theorems.hex_36.hex_25.Thm_APSCounting893_Main_crt_coordinate_oracle
-- name    : APSCounting893.Main.crt_coordinate_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:39:36.252641+00:00
-- url     : https://prove2.me/theorems/362589ec-ae5e-522a-9097-65b2ccdc0f58
-- title:
--   One retained oracle for original residues and actual CRT cofactors
-- statement:
--   Let $C$ be a total short-valued natural-number family whose graph is in $C_jP$, with output bit-length bound $a(|x|+1)^b$. Let $F$ be an integer family with singly exponential output bit length. Suppose a native polynomial-time map $\delta$ supplies every bit of $F$ as a zero or one value of $C$.
--
--   There is one total short-valued family $H$ satisfying
--   $$
--   \operatorname{Graph}(H)\in C_{j+65}P,
--   \qquad H(0x)=C(x),
--   $$
--   with common output bit-length bound $(1+a)(|x|+1)^{\max(1,b)}$. Its value-residue tag returns $F(x)\bmod p$ for every prime $p$. Its basis tag returns
--   $$
--   C_{B,e}\bmod p,
--   \qquad
--   C_{B,e}=\prod_{q\in S_B\setminus\{e\}}q,
--   $$
--   where $S_B$ is the set of odd primes at most $B$.
--
--   All products and residues are actual arithmetic values. The input-bit access hypothesis is explicit; no APS, residue, or comparison oracle is assumed. The same output graph preserves the preceding data and supplies the CRT coordinates needed for reconstruction.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, prime-coordinate multiplication, CRT cofactors, and Lemmas 4.3–4.4, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The shared implicit oracle construction implements these arithmetic stages for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.crt_coordinate_oracle (C F : Word → ℕ) (j a b c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage C))
    (hC : ∀ x,(C x).bits.length ≤ polyBound a b x.length)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (delta : Word → Word) (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hcopy : ∀ x k,C (delta (naturalBitQuery x k))=
      if (F x).testBit k then 1 else 0) :
    ∃ H : Word → ℕ,AtCHLevel (j+65) (NaturalGraphLanguage H) ∧
      (∀ x,(H x).bits.length ≤ polyBound (1+a) (max 1 b) x.length) ∧
      (∀ x,H (false::x)=C x) ∧
      (∀ (x : Word) (p : ℕ),p.Prime →
        H (true::pairWord (false::false::x) p.bits)=F x%p) ∧
      (∀ B e p : ℕ,p.Prime →
        H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=
          crtOddPrimeCofactor B e%p) := by sorry
