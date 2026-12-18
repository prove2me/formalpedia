-- Prove2me | Theorems.hex_2f.hex_98.Thm_IdentifyControl_KR_lemma_2_7
-- name    : IdentifyControl.KR.lemma_2_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:51:10.200621+00:00
-- url     : https://prove2.me/theorems/2f98e1f6-6cea-54f3-b869-5b7b1fc0f1d9
-- title:
--   Khot–Regev Lemma 2.7: removing low-influence elements costs $\eta|T|\min(p,1-p)^{-|T|}$
-- statement:
--   This is Lemma 2.7 of Khot and Regev.
--
--   Let $\mathcal F$ be a monotone family of subsets of $[N]$, let $\eta\in\mathbb R$ and $0<p<1$, and let $T\subseteq[N]$ be a set all of whose elements have small influence:
--
--   $$
--   \mathrm{Inf}_p(\mathcal F;\tau)<\eta\qquad\text{for all }\tau\in T .
--   $$
--
--   Let $\mathcal F'=\{F\in\mathcal F : F\setminus T\in\mathcal F\}$. Then
--
--   $$
--   \mu_p(\mathcal F')\ \ge\ \mu_p(\mathcal F)-\frac{\eta\,|T|}{\min(p,1-p)^{|T|}} .
--   $$
--
--   Membership in $\mathcal F'$ does not depend on the elements of $T$. In the proof of Lemma 4.1 this lemma makes the family of one variable independent of the core of the other.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 2.2.3, Lemma 2.7 (p. 6)

import Mathlib
import Definitions.hex_e8.hex_e9.Def_IdentifyControl_StrongUGC
import Definitions.hex_1b.hex_04.Def_IdentifyControl_KRBiased

set_option autoImplicit false

namespace IdentifyControl.KR

theorem lemma_2_7 {N : ℕ} (𝓕 : Finset (Finset (Fin N))) (hmono : ∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕)
    (η p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (T : Finset (Fin N)) (hT : ∀ i ∈ T, inflP p 𝓕 i < η) :
    muP p 𝓕 - η * T.card / (min p (1 - p)) ^ T.card ≤ muP p (𝓕.filter fun F => F \ T ∈ 𝓕) := by sorry

end IdentifyControl.KR
