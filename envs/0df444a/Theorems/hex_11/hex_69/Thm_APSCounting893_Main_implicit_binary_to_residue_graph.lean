-- Prove2me | Theorems.hex_11.hex_69.Thm_APSCounting893_Main_implicit_binary_to_residue_graph
-- name    : APSCounting893.Main.implicit_binary_to_residue_graph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:50:16.145133+00:00
-- url     : https://prove2.me/theorems/11696f1c-1524-50ed-8b51-4a5446c0bfa9
-- title:
--   Implicit binary-to-residue conversion at a fixed counting level
-- statement:
--   Let $F$ be a total family of natural numbers on binary words. Suppose its binary bit language lies at counting level $j$, and there are fixed constants $c,d$ such that
--   $$
--   \operatorname{bitlength}(F(x))\le2^{c(|x|+1)^d}
--   $$
--   for every word $x$. Then the value graph of the indexed residue family belongs to
--   $$
--   \operatorname{Graph}(\operatorname{Res}_F)\in C_{j+16}P.
--   $$
--   On the encoding of $(x,p,i)$, this family returns $F(\operatorname{frame}(x)\,i)\bmod\max(2,p)$. In particular, every binary prime modulus receives the ordinary residue. All hierarchy machines, levels, and polynomial resource bounds are uniform across the words, moduli, and indices. This relativized form of binary-to-CRT conversion handles integers that cannot be written explicitly within polynomial space in the word length.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, author manuscript Section 4, Lemma 4.1, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The implicit, relativized version supports Agarwal, Hari, Pandey and Shukla, submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_ae.hex_18.Def_APSCounting893_Main_IndexedResidueArithmetic
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.implicit_binary_to_residue_graph
    (F : Word → ℕ) (j c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hbits : AtCHLevel j (NaturalBitLanguage F)) :
    AtCHLevel (j+16) (NaturalGraphLanguage (indexedResidue F)) ∧
    ∀ (x i : Word) (p : ℕ),
      indexedResidue F (Turing.MultiTapeTM.frame (pairWord x p.bits)++i)=
        F (Turing.MultiTapeTM.frame x++i)%max 2 p := by sorry
