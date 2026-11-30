-- Prove2me | Theorems.hex_48.hex_8e.Thm_APSCounting893_Main_uniform_crt_coordinates
-- name    : APSCounting893.Main.uniform_crt_coordinates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:55:19.010514+00:00
-- url     : https://prove2.me/theorems/488edd10-79da-5aa1-abe5-78263f015d60
-- title:
--   Uniform shared CRT coordinates from an implicit integer bit language
-- statement:
--   Let $F$ be a total nonnegative integer family with a fixed singly exponential output bit-length bound and bit language in $C_jP$. There is one total family $H$ with polynomial output bit length and
--   $$
--   \operatorname{Graph}(H)\in C_{j+137}P.
--   $$
--   A native polynomial-time domain map retains every original bit of $F$ as a zero or one value of $H$. The same graph also supplies all odd-prime counts, every residue $F(x)\bmod p$ for a prime $p$, and every actual CRT cofactor residue
--   $$
--   \left(\prod_{q\in S_B\setminus\{e\}}q\right)\bmod p.
--   $$
--   Here $S_B$ is the set of odd primes at most $B$. All encodings, hierarchy levels, and polynomial resource bounds are uniform over all queries. Thus the coordinate interface is constructed from the original bit language, rather than assumed as an extra arithmetic oracle.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Steps 1–3 and Lemmas 4.1–4.4, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The shared implicit coordinate implementation supports Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_36.hex_7c.Def_APSCounting893_Main_OddPrimeCount
import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_crt_coordinates (F : Word → ℕ) (j c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hbits : AtCHLevel j (NaturalBitLanguage F)) :
    ∃ (H : Word → ℕ) (a b : ℕ) (delta : Word → Word),
      AtCHLevel (j+137) (NaturalGraphLanguage H) ∧
      (∀ x,(H x).bits.length ≤ polyBound a b x.length) ∧
      ComputableTidilyInPolyTime delta encBits encBits ∧
      (∀ x k,H (delta (naturalBitQuery x k))=if (F x).testBit k then 1 else 0) ∧
      (∀ B : Word,H (false::false::B)=oddPrimeCount (ofBits B)) ∧
      (∀ (x : Word) (p : ℕ),p.Prime →
        H (true::pairWord (false::false::x) p.bits)=F x%p) ∧
      (∀ B e p : ℕ,p.Prime →
        H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=
          crtOddPrimeCofactor B e%p) := by sorry
