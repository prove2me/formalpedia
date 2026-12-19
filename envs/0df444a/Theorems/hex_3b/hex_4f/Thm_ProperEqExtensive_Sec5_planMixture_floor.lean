-- Prove2me | Theorems.hex_3b.hex_4f.Thm_ProperEqExtensive_Sec5_planMixture_floor
-- name    : ProperEqExtensive.Sec5.planMixture_floor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:18:17.323095+00:00
-- url     : https://prove2.me/theorems/3b4ffbec-cf16-5e8f-8ca9-4702fa2c4772
-- title:
--   Plan mixtures solve LP (4)
-- statement:
--   Plan-mixture best responses satisfy the paper's LP (4) convention, including the coordinate floor $(\epsilon/2)^d$.
--
--   Let $T$ be a tree-form decision problem with $d$ sequences and utility vector $u$. Let $b_\sigma$ be a pure plan through $\sigma$ with $\langle b_\sigma,u\rangle=u^*(\sigma)$ for each $\sigma$, and let $\pi$ be a $u^*$-consistent ranking: $u^*(\sigma)<u^*(\sigma')\Rightarrow\pi(\sigma')<\pi(\sigma)$. **Claim.** For every $0<\epsilon\le1$, the plan mixture
--
--   $$
--   x=\frac{\sum_\sigma(\epsilon/2)^{\pi(\sigma)}\,b_\sigma}{\sum_\sigma(\epsilon/2)^{\pi(\sigma)}}
--   $$
--
--   is a solution of LP (4):
--
--   1. $x\in X$;
--   2. $x[\sigma]\ge(\epsilon/2)^d$ for every sequence $\sigma$;
--   3. $x[\sigma]\le\epsilon\,x[\sigma']$ whenever $u^*(\sigma)<u^*(\sigma')$.
--
--   After Lemma 4.1 the paper adopts LP (4), with the floor $(\epsilon/2)^d$, as the meaning of "$\epsilon$-sequentially proper best response", and Lemma 5.4's circuit encodes exactly this system. The claim shows that plan mixtures meet the stronger convention, with the same floor as Lemma 4.1. So the symbolic local search of Theorem 5.7(3) produces best responses in the format used by Lemmas 5.3–5.6.
--
--   **Formalization Note** LP (4) is `TFDP.IsSeqProperBRFloor`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 4.1 and LP (4) (PDF p. 12), Lemma 5.4 (PDF p. 16); companion of Sec5.planMixture_seqProperBR.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem planMixture_floor (T : TFDP) (u : Fin T.m → ℝ) (π : Fin T.m ≃ Fin T.m) (b : Fin T.m → Fin T.m → ℝ)
    (hb : ∀ σ, b σ ∈ T.pureThrough σ ∧ ip u (b σ) = T.ustar u σ)
    (hπ : ∀ σ σ', T.ustar u σ < T.ustar u σ' → π σ' < π σ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    T.IsSeqProperBRFloor u ε
      (fun τ => (∑ σ, (ε / 2) ^ (π σ : ℕ) * b σ τ) / ∑ σ, (ε / 2) ^ (π σ : ℕ)) := by sorry

end ProperEqExtensive.Sec5
