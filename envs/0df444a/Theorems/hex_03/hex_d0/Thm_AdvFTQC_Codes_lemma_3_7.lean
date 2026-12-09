-- Prove2me | Theorems.hex_03.hex_d0.Thm_AdvFTQC_Codes_lemma_3_7
-- name    : AdvFTQC.Codes.lemma_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T07:25:36.069862+00:00
-- url     : https://prove2.me/theorems/03d09feb-84b4-5d1d-bb6a-487af7593266
-- title:
--   Lemma 3.7 — the dual of a punctured code is the shortened dual
-- statement:
--   Let $F=\mathbb F_q$ be a finite field, $C\subseteq F^{N}$ a linear code with finite coordinate set $N$ (the paper's $[n]$), and $A\subseteq N$. Then
--   $$(C|_{N\setminus A})^\perp=\big(C^\perp\cap(\{0\}^A\times F^{N\setminus A})\big)\big|_{N\setminus A},$$
--   where $C|_B$ is the puncturing of $C$ to the coordinates in $B$ and $\{0\}^A\times F^{N\setminus A}$ is the subspace of words vanishing on $A$.
--
--   Differences from the source:
--   - encoding: coordinates $[n]$ → an arbitrary finite type `N`, with decidable membership in `A`; reason: the statement is invariant under relabelling coordinates, and every finite coordinate set is in bijection with some $[n]$; same instances.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 3.7, p. 21

import Mathlib
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode

namespace AdvFTQC.Codes

/-- **Lemma 3.7** (arXiv:2608.16857v2, p. 21). For a code `C ⊆ F_q^n` and a subset `A ⊆ [n]`,
`(C|_{[n]∖A})^⊥ = (C^⊥ ∩ ({0}^A × F_q^{[n]∖A}))|_{[n]∖A}`. The coordinate set `[n]` is any
finite type `N`; `C|_B` is the puncturing (restriction of every codeword to `B`). -/
theorem lemma_3_7 {F : Type*} [Field F] [Fintype F] {N : Type*} [Fintype N]
    (C : Submodule F (N → F)) (A : Set N) [DecidablePred (· ∈ A)] :
    dual (puncture C Aᶜ) = puncture (dual C ⊓ zeroOn A) Aᶜ := by sorry

end AdvFTQC.Codes
