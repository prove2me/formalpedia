-- Prove2me | Theorems.hex_40.hex_9a.Thm_APSCounting893_Main_uniform_extended_crt_comparison
-- name    : APSCounting893.Main.uniform_extended_crt_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:07:28.161481+00:00
-- url     : https://prove2.me/theorems/409a8894-719b-52cc-910b-7261220f6579
-- title:
--   Uniform CRT comparison on a promised extended prime basis
-- statement:
--   Let one short integer graph $H$ lie in $C_jP$ and provide actual prefix-prime cofactor residues and prime-membership indicators. A native query predicate to this same graph supplies a residue value $A(w,B,q,p)$. On the specified good headers, suppose this value is the residue of the actual integer $F(w)$ at a selected prime. The selected basis consists of the odd primes at most $B$, optionally extended by a fresh prime $q$; it may include two.
--
--   For native input maps selecting two words, a bound $B$, and a new prime $q$, assume that valid inputs give equal-length selected words, good headers at every selected prime, and two integers below the actual extended modulus. One total language $L\in C_{j+94}P$ then satisfies
--   $$
--   L(0x)\iff F(\lambda(x))<F(\rho(x))
--   $$
--   on every valid input. It retains every original short-graph bit through a fixed tagged query.
--
--   Validity and header goodness are semantic promises and are not queried by the machine. The construction supplies actual bounded cofactor inverses, binary-precision dyadic sums, and the exact CRT margin. Residues at unselected primes are not required. This is the comparison interface used by base extension.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Lemmas 4.3–4.4 and proofs, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Uniform implicit implementation for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_extended_crt_comparison (H A F : Word → ℕ) (Good Valid : Word → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (hshort : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hco : ∀ B e p,p.Prime → H (true::pairWord (true::false::pairWord B.bits e.bits) p.bits)=crtOddPrimeCofactor B e%p)
    (deltaP : ℕ × ℕ → Word) (hdP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0)
    (queryA : Word × ℕ → Word) (hQA : ComputableTidilyInPolyTime queryA (encPair encBits encNat) encBits)
    (hAquery : ∀ z a,oracleQueryLanguage (NaturalGraphLanguage H) (queryA (z,a)) ↔ A z=a)
    (hres : ∀ z,Good z → ValidExtendedCRTPrime (extendedQueryBound z) (extendedQueryExtra z) →
      extendedQueryModulus z ∈ extendedCRTPrimeModuli (extendedQueryBound z) (extendedQueryExtra z) →
      A z=F (extendedQueryWord z)%extendedQueryModulus z)
    (left right : Word → Word) (B Q : Word → ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits) (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hB : ComputableTidilyInPolyTime B encBits encNat) (hQ : ComputableTidilyInPolyTime Q encBits encNat)
    (hvalid : ∀ x,Valid x → ValidExtendedCRTPrime (B x) (Q x))
    (hgood : ∀ x,Valid x → ∀ p ∈ extendedCRTPrimeModuli (B x) (Q x),
      Good (extendedQueryDataWord (left x) (B x) (Q x) p) ∧ Good (extendedQueryDataWord (right x) (B x) (Q x) p))
    (hlen : ∀ x,Valid x → (left x).length=(right x).length)
    (hX : ∀ x,Valid x → F (left x) < extendedCRTPrimeProduct (B x) (Q x))
    (hY : ∀ x,Valid x → F (right x) < extendedCRTPrimeProduct (B x) (Q x)) :
    ∃ L : Language,AtCHLevel (j+94) L ∧
      (∀ x,Valid x → (L (false::x) ↔ F (left x) < F (right x))) ∧
      (∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::q) k) ↔ (H q).testBit k=true) := by sorry
