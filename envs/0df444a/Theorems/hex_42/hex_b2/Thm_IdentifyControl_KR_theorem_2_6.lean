-- Prove2me | Theorems.hex_42.hex_b2.Thm_IdentifyControl_KR_theorem_2_6
-- name    : IdentifyControl.KR.theorem_2_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:50:46.195932+00:00
-- url     : https://prove2.me/theorems/42b245b4-657b-5e41-87ba-e7a889a32e02
-- title:
--   Khot–Regev Theorem 2.6: monotone families are close to core families at a shifted bias
-- statement:
--   This is Theorem 2.6 of Khot and Regev, which they attribute to Dinur and Safra and derive from the Russo–Margulis theorem and Friedgut's theorem.
--
--   Let $0<p$, $\varepsilon>0$ with $p+\varepsilon<1$, and $\eta>0$. There is a number $T=T(p,\varepsilon,\eta)$ such that for every $N$ and every monotone family $\mathcal F$ of subsets of $[N]$ (closed under supersets) there are a bias $p'\in(p,p+\varepsilon)$, a set $C\subseteq[N]$ and a family $\widehat{\mathcal F}$ such that
--
--   1. $|C|\le T$;
--   2. $\widehat{\mathcal F}$ is a core family with core $C$: whether $F\in\widehat{\mathcal F}$ depends only on $F\cap C$;
--   3. the average sensitivity at bias $p'$ is small:
--   $$
--   \mathrm{as}_{p'}(\mathcal F)=\sum_{i\in[N]}\mathrm{Inf}_{p'}(\mathcal F;i)\le\frac1\varepsilon ;
--   $$
--   4. $\mu_{p'}(\mathcal F\,\triangle\,\widehat{\mathcal F})<\eta$.
--
--   Crucially, $T$ does not depend on $N$. In the reduction to vertex cover, this theorem gives the cores from which the labels of Lemma 4.1 are read off.
--
--   **Formalization Note** The hypothesis $p+\varepsilon<1$ makes explicit that the shifted biases stay inside $(0,1)$, as in the source's use with $p=\frac12-\varepsilon$.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 2.2.2, Theorem 2.6 (p. 6), from Theorem 2.3 (Russo-Margulis, p. 5) and Theorem 2.5 (Friedgut, p. 6)

import Mathlib
import Definitions.hex_e8.hex_e9.Def_IdentifyControl_StrongUGC
import Definitions.hex_1b.hex_04.Def_IdentifyControl_KRBiased

set_option autoImplicit false

namespace IdentifyControl.KR

theorem theorem_2_6 (p ε η : ℝ) (hp : 0 < p) (hε : 0 < ε) (hpε : p + ε < 1) (hη : 0 < η) :
    ∃ T : ℕ, ∀ (N : ℕ) (𝓕 : Finset (Finset (Fin N))), (∀ F ∈ 𝓕, ∀ G, F ⊆ G → G ∈ 𝓕) →
      ∃ (p' : ℝ) (C : Finset (Fin N)) (𝓕c : Finset (Finset (Fin N))),
        p < p' ∧ p' < p + ε ∧ C.card ≤ T ∧
        (∀ F G : Finset (Fin N), F ∩ C = G ∩ C → (F ∈ 𝓕c ↔ G ∈ 𝓕c)) ∧
        ∑ i, inflP p' 𝓕 i ≤ 1 / ε ∧
        muP p' (symmDiff 𝓕 𝓕c) < η := by sorry

end IdentifyControl.KR
