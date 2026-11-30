-- Prove2me | Theorems.hex_17.hex_35.Thm_APSCounting893_Main_uniform_selected_crt_comparison
-- name    : APSCounting893.Main.uniform_selected_crt_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:27:40.631527+00:00
-- url     : https://prove2.me/theorems/17358f9e-b8e2-56a6-bc87-5ac32575b5d3
-- title:
--   Uniform CRT comparison on selected prime subsets
-- statement:
--   Let one short graph $H\in C_jP$ supply native query predicates for residue values, actual cofactor residues and membership in a selected finite prime basis. Membership queries globally exclude nonprime moduli; residue and cofactor correctness need hold only on specified good headers. On valid inputs the selected words have equal lengths and the same basis $S$, contained in the odd primes at most $B$ with one optional extra prime $q$. The actual represented integers $X,Y$ are below $M_S=\prod_{p\in S}p$.
--
--   One total language $L\in C_{j+94}P$ satisfies
--   $$
--   L(0x)\iff X<Y
--   $$
--   on every valid input, while retaining all bits of the original graph through a fixed tag. The native maps, counting level and output clocks precede every input. The good-header and input-validity predicates are semantic promises, not oracle queries.
--
--   The selected set may be a block of consecutive primes, an extended block, or an empty basis. This interface permits the basis changes required by division without demanding residue information at omitted primes.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Lemma 4.3 and the basis changes in Lemmas 4.4–4.5, pp. 10–11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Uniform implicit implementation for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM
open scoped BigOperators

theorem APSCounting893.Main.uniform_selected_crt_comparison (H A U F : Word → ℕ) (S : Word → ℕ → ℕ → Finset ℕ) (Good Valid : Word → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (hshort : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hSP : ∀ z,Good z → ∀ p ∈ (S (extendedQueryWord z) (extendedQueryBound z) (extendedQueryExtra z)),p.Prime)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (hQA : ComputableTidilyInPolyTime queryA (encPair encBits encNat) encBits)
    (hQU : ComputableTidilyInPolyTime queryU (encPair encBits encNat) encBits)
    (hQP : ComputableTidilyInPolyTime queryActive encBits encBits)
    (hAquery : ∀ z a,oracleQueryLanguage (NaturalGraphLanguage H) (queryA (z,a)) ↔ A z=a)
    (hUquery : ∀ z a,oracleQueryLanguage (NaturalGraphLanguage H) (queryU (z,a)) ↔ U z=a)
    (hActive : ∀ z,oracleQueryLanguage (NaturalGraphLanguage H) (queryActive z) ↔
      (extendedQueryModulus z).Prime ∧ extendedQueryModulus z ∈ (S (extendedQueryWord z) (extendedQueryBound z) (extendedQueryExtra z)))
    (hA : ∀ z,Good z → extendedQueryModulus z ∈ (S (extendedQueryWord z) (extendedQueryBound z) (extendedQueryExtra z)) → A z=F (extendedQueryWord z)%extendedQueryModulus z)
    (hU : ∀ z,Good z → extendedQueryModulus z ∈ (S (extendedQueryWord z) (extendedQueryBound z) (extendedQueryExtra z)) →
      U z=(∏ p ∈ ((S (extendedQueryWord z) (extendedQueryBound z) (extendedQueryExtra z))).erase (extendedQueryModulus z),p)%extendedQueryModulus z)
    (left right : Word → Word) (B Q : Word → ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits) (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hB : ComputableTidilyInPolyTime B encBits encNat) (hQ : ComputableTidilyInPolyTime Q encBits encNat)
    (hsets : ∀ x,Valid x → S (left x) (B x) (Q x)=S (right x) (B x) (Q x))
    (hsub : ∀ x,Valid x → S (left x) (B x) (Q x) ⊆ extendedCRTPrimeModuli (B x) (Q x))
    (hgood : ∀ x,Valid x → ∀ p ∈ S (left x) (B x) (Q x),
      Good (extendedQueryDataWord (left x) (B x) (Q x) p) ∧ Good (extendedQueryDataWord (right x) (B x) (Q x) p))
    (hlen : ∀ x,Valid x → (left x).length=(right x).length)
    (hX : ∀ x,Valid x → F (left x) < ∏ p ∈ S (left x) (B x) (Q x),p)
    (hY : ∀ x,Valid x → F (right x) < ∏ p ∈ S (left x) (B x) (Q x),p) :
    ∃ L : Language,AtCHLevel (j+94) L ∧
      (∀ x,Valid x → (L (false::x) ↔ F (left x) < F (right x))) ∧
      (∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::q) k) ↔ (H q).testBit k=true) := by sorry
