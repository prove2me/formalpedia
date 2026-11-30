-- Prove2me | Theorems.hex_20.hex_7f.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_lemma_4_5_construction
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.lemma_4_5_construction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:46.726229+00:00
-- url     : https://prove2.me/theorems/207f780a-b806-4879-a3bd-924fe8a7f975
-- title:
--   FGHS25 Lemma 4.5 + construction: robust mesa circuit in polynomial time
-- statement:
--   This packages the construction at the start of the proof of Proposition 4.1 together with Lemma 4.5 (robust implementation of the mesa construction by a linear arithmetic circuit) of Fearnley–Goldberg–Hollender–Savani, including the polynomial-time bound.
--
--   There is a polynomial-time computable map $f$ on bit strings such that for every valid promise 2D-KKT instance $C$ (a well-behaved arithmetic circuit computing $h=$ `kktF C` and $\nabla h=$ `kktGrad C` on $[0,1]^2$, with $\varepsilon,L>0$), $f(\mathrm{enc}(C))$ is the encoding of a 2D-linear-KKT instance (a truncated-linear circuit `gates` with parameters $\varepsilon',\delta>0$) for which there exist
--   1. a scaling $c>0$ and offset $d$ (the "without loss of generality" step) with $\varepsilon'=c\varepsilon/3$, $cL\le 1/100$, $c\,h(x)+d\in[0.49,0.51]$ and $c\nabla h(x)\in[-0.001,0.001]^2$ on $[0,1]^2$;
--   2. an odd $N$ (so $\ell=1/N=1/(2n-1)$) with $\ell\le c\varepsilon/100$, and $\Gamma\ge12/\ell$;
--   3. values $a:G\to[0.45,0.55]$ and $g:G\to[-0.01,0.01]^2$ on the grid $G=\{0,\ell,\dots,1\}^2$ with $|a(p)-(c\,h(p)+d)|\le\ell^2/100$ and $\|2g(p)-c\nabla h(p)\|_\infty\le\ell/100$;
--   4. robustness (Lemma 4.5 with $\delta'=\ell^2/100$): for every perturbation $\pi$ with $|\pi_k|\le\delta$ for all gates $k$ there are values $A^p_i$ with $|A^p_i-a(p)|\le\delta'$ such that for all $x\in[0,1]^2$
--   $$C^\pi(x)=\max_{p\in G}M\big(x;p,A^p,g(p)\big).$$
--
--   Together with Claims 3–4 this yields the polynomial-time reduction from 2D-KKT to 2D-linear-KKT.
--
--   **Formalization Note** Search problems, encodings (`encKKT`, `encTL`), the perturbed circuit value `tlOutput gates π` and `PolyTime` (Cook Turing machines) are the published definitions of this mission; the paper's Boolean circuits computing $a$ and $g$ are represented here by their values, their polynomial-time constructibility being part of the polynomial-time bound on $f$. The mesa function is the published definition `mesaMax`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5), 2025, arXiv:2311.13738, Section 4.3 (Proof of Proposition 4.1), pp. 29-31: 'Construction' paragraph and Lemma 4.5 (pp. 29-30).

import Mathlib
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise
import Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem lemma_4_5_construction : ∃ f : List Bool → List Bool, PolyTime f ∧
    ∀ C : FGHS22.KKTInstance, C.Valid →
      ∃ (gates : List TLGate) (ε' δ : ℚ) (N : ℕ) (Γ c d : ℝ)
        (a : Fin (N + 1) × Fin (N + 1) → ℝ) (g : Fin (N + 1) × Fin (N + 1) → Fin 2 → ℝ),
        f (FGHS22.encKKT C) = encTL gates ε' δ ∧ TLValid gates ∧ 0 < ε' ∧ 0 < δ ∧
        0 < c ∧ (ε' : ℝ) = c * C.epsilon / 3 ∧ c * C.lipschitz ≤ 1 / 100 ∧
        (∀ x : Fin 2 → ℝ, InCube x → 0.49 ≤ c * FGHS22.kktF C x + d ∧ c * FGHS22.kktF C x + d ≤ 0.51) ∧
        (∀ x : Fin 2 → ℝ, InCube x → ∀ i, |c * FGHS22.kktGrad C x i| ≤ 0.001) ∧
        0 < N ∧ Odd N ∧ 1 / (N : ℝ) ≤ c * C.epsilon / 100 ∧ 12 / (1 / (N : ℝ)) ≤ Γ ∧
        (∀ q, 0.45 ≤ a q ∧ a q ≤ 0.55) ∧ (∀ q i, -0.01 ≤ g q i ∧ g q i ≤ 0.01) ∧
        (∀ q, |a q - (c * FGHS22.kktF C (gridPt N q) + d)| ≤ (1 / (N : ℝ)) ^ 2 / 100) ∧
        (∀ q i, |2 * g q i - c * FGHS22.kktGrad C (gridPt N q) i| ≤ 1 / (N : ℝ) / 100) ∧
        ∀ π : ℕ → ℝ, (∀ k, |π k| ≤ (δ : ℝ)) →
          ∃ A : Fin (N + 1) × Fin (N + 1) → Fin 5 → ℝ,
            (∀ q i, |A q i - a q| ≤ (1 / (N : ℝ)) ^ 2 / 100) ∧
            ∀ x : Fin 2 → ℝ, InCube x → tlOutput gates π x = mesaMax N Γ A g x := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
