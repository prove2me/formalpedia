-- Prove2me | Theorems.hex_23.hex_62.Thm_APSCounting893_Main_uniform_resultant_degree_metadata
-- name    : APSCounting893.Main.uniform_resultant_degree_metadata
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:04:25.749598+00:00
-- url     : https://prove2.me/theorems/236236ac-79f7-5d0d-8a8c-85d7db87627a
-- title:
--   Uniform binary degree metadata for finite resultant construction
-- statement:
--   Suppose the number of degrees $n(x)$ and each degree $d_i(x)$ are computed by ordinary uniform polynomial-time machines on binary inputs.
--
--   There are ordinary polynomial-time machines for prefix products $P$, prefix sums $S$ and the homotopy degree parameter $M$. On valid prefix lengths $k\le|x|$ they satisfy
--   $$P(x,k)=\prod_{i<k}d_i(x),\qquad S(x,k)=\sum_{i<k}d_i(x).$$
--   Whenever $n(x)\le|x|$,
--   $$M(x)=\sum_{i<n(x)}\prod_{\substack{k<n(x)\\k\ne i}}d_k(x).$$
--
--   The prefix products give the mixed-radix tuple counts, the prefix sums give the disjoint initial-set offsets, and $M$ is the degree parameter used to truncate the actual homotopy resultant. All three machines are total; their behavior outside the stated valid length bounds is unrestricted by these identities.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 4.2, printed p. 23 (PDF p. 25), for the resultant degree sum; Lemmas 5.2–5.4, printed pp. 33–35 (PDF pp. 35–37), for the initial tuple counts and cumulative degree offsets; and the degree parameter preceding Lemma 5.10, printed pp. 36–37 (PDF pp. 38–39). https://arxiv.org/pdf/2602.17904. This formalizes the binary metadata calculations used in the uniform constructions supporting Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_resultant_degree_metadata
    (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (P S : Word × ℕ → ℕ) (M : Word → ℕ),
      ComputableTidilyInPolyTime P (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime S (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime M encBits encNat ∧
      (∀ (x : Word) (k : ℕ),k ≤ x.length →
        P (x,k)=(∏ i : Fin k,degree (x,i.val)) ∧
        S (x,k)=(∑ i : Fin k,degree (x,i.val))) ∧
      ∀ x,n x ≤ x.length →
        M x=(∑ i : Fin (n x),∏ k∈Finset.univ.erase i,degree (x,k.val)) := by sorry
