-- Prove2me | Theorems.hex_12.hex_b8.Thm_APSCounting893_Main_uniform_implicit_gate_product
-- name    : APSCounting893.Main.uniform_implicit_gate_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:29.369155+00:00
-- url     : https://prove2.me/theorems/12b8aef6-247b-565a-845f-1d85ec2b5cdb
-- title:
--   A uniform product node preserves earlier values and exponential height
-- statement:
--   Let $F$ have bit access at counting level $j$ and a uniform exponential binary-length bound. Let $N(x)$ and the child address $\delta(x,i)$ be computable in ordinary polynomial time on binary encodings. There exists one family $G$ with
--   $$
--   G(1x)=F(x),\qquad G(0x)=\prod_{i<N(x)}F(\delta(x,i)).
--   $$
--   Its bit language lies at level $j+1063$, and its values have another uniform exponential binary-length bound.
--
--   The count $N(x)$ may have exponential numerical value: only its binary representation is required in polynomial time. The height constants and all machines are chosen before the input. The empty product is one. This interface expresses an unbounded-fan-in product node of a uniform arithmetic circuit while retaining its earlier values.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Section 6.1, Lemma 6.1, pp. 42–43 (PDF pp. 44–45), https://arxiv.org/pdf/2602.17904; Hesse–Allender–Barrington, Section 4, Corollary 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Uniform product-node interface for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_implicit_gate_product (F N : Word → ℕ) (child : Word × ℕ → Word) (j c d : ℕ)
    (hbits : AtCHLevel j (NaturalBitLanguage F))
    (hF : ∀ x,(F x).bits.length≤2^polyBound c d x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hc : ComputableTidilyInPolyTime child (encPair encBits encNat) encBits) :
    ∃ (G : Word → ℕ) (C E : ℕ),AtCHLevel (j+1063) (NaturalBitLanguage G) ∧
      (∀ x,(G x).bits.length≤2^polyBound C E x.length) ∧
      (∀ x,G (true::x)=F x) ∧
      (∀ x,G (false::x)=∏ i : Fin (N x),F (child (x,i.val))) := by sorry
