-- Prove2me | Theorems.hex_17.hex_6d.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_claim_4
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.claim_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:38.060914+00:00
-- url     : https://prove2.me/theorems/176d6d37-5501-4a98-83ae-f84a9f9f7d1e
-- title:
--   FGHS25 Claims 3–4: KKT points of a robust mesa circuit are KKT points of $h$
-- statement:
--   This combines Claims 3 and 4 in the proof of Proposition 4.1 of Fearnley–Goldberg–Hollender–Savani: approximate KKT points of a robust mesa circuit are approximate KKT points of the underlying smooth function.
--
--   Let $h:[0,1]^2\to\mathbb R$ with gradient $\nabla h$ satisfy, for some $0\le L\le 1/100$ and all $x,y\in[0,1]^2$,
--   $$\|\nabla h(x)-\nabla h(y)\|_2\le L\|x-y\|_2,\qquad |h(y)-h(x)-\langle\nabla h(x),y-x\rangle|\le \tfrac L2\|y-x\|_2^2 .$$
--   Let $\varepsilon>0$, $\ell=1/N$ with $\ell\le\varepsilon/100$, $\Gamma\ge 12/\ell$, and let $G=\{0,\ell,\dots,1\}^2$. Let $a:G\to[0.45,0.55]$ and $g:G\to[-0.01,0.01]^2$ satisfy, for all $p\in G$,
--   $$|a(p)-h(p)|\le \ell^2/100,\qquad \|2g(p)-\nabla h(p)\|_\infty\le \ell/100$$
--   (the half-gradient trick). Let $(\varphi_k)_{k\in I}$ be any family of functions $\mathbb R^2\to\mathbb R$ such that each $\varphi_k$ agrees on $[0,1]^2$ with a max-of-mesas function
--   $$f(x)=\max_{p\in G} M\big(x;p,A^p,g(p)\big),\qquad |A^p_i-a(p)|\le \delta'=\ell^2/100\ \ (i\in\{c,r,t,l,b\}),$$
--   (in the circuit setting these are the functions $C^\pi$ computed by the perturbed circuits, Lemma 4.5). Let $x\in\mathbb R^2$ and let $u$ lie in the convex hull of the gradients $\nabla\varphi_k(x)$ over those $k$ for which $\varphi_k$ is differentiable at $x$ (the $\delta$-generalized circuit gradient). If $x$ satisfies the $\varepsilon/3$-KKT conditions on $[0,1]^2$ with respect to $u$, i.e. $x\in[0,1]^2$ and for each $j$: $x_j>0\Rightarrow u_j\le\varepsilon/3$ and $x_j<1\Rightarrow u_j\ge-\varepsilon/3$, then $x$ satisfies the $\varepsilon$-KKT conditions with respect to $\nabla h(x)$.
--
--   This is the step that transfers solutions of the constructed 2D-linear-KKT instance back to the original smooth 2D-KKT instance.
--
--   **Formalization Note** The mesa function and the grid are the published definitions `mesa`, `mesaMax`, `gridPt` (Definition `NetworkEquilibriumCLS_LinearNash_FGHS25Mesa`); $\ell$ is written `1 / N`, $\Gamma\ge12/\ell$ as `12 / (1 / N) ≤ Γ`, the KKT conditions are `BoxSigns`, and $\|\cdot\|_2$ is `FGHS22.norm2`. Gradients of $\varphi_k$ are Fréchet derivatives on $\mathbb R^2$. The family is indexed by an arbitrary type, so the statement applies to $\{C^\pi:\pi\in[-\delta,\delta]^m\}$.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5), 2025, arXiv:2311.13738, Section 4.3 (Proof of Proposition 4.1), pp. 29-31: Claim 3 and Claim 4 (p. 30-31).

import Mathlib
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem claim_4 (N : ℕ) (hN : 0 < N) (Γ : ℝ) (hΓ : 12 / (1 / (N : ℝ)) ≤ Γ) (ε L : ℝ) (hε : 0 < ε)
    (hℓε : 1 / (N : ℝ) ≤ ε / 100) (hL0 : 0 ≤ L) (hL : L ≤ 1 / 100)
    (h : (Fin 2 → ℝ) → ℝ) (dh : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hLip : ∀ x y : Fin 2 → ℝ, InCube x → InCube y → FGHS22.norm2 (dh x - dh y) ≤ L * FGHS22.norm2 (x - y))
    (hTay : ∀ x y : Fin 2 → ℝ, InCube x → InCube y →
      |h y - h x - ∑ i, dh x i * (y i - x i)| ≤ L / 2 * FGHS22.norm2 (y - x) ^ 2)
    (a : Fin (N + 1) × Fin (N + 1) → ℝ) (g : Fin (N + 1) × Fin (N + 1) → Fin 2 → ℝ)
    (ha : ∀ q, 0.45 ≤ a q ∧ a q ≤ 0.55) (hg : ∀ q i, -0.01 ≤ g q i ∧ g q i ≤ 0.01)
    (haa : ∀ q, |a q - h (gridPt N q)| ≤ (1 / (N : ℝ)) ^ 2 / 100)
    (hga : ∀ q i, |2 * g q i - dh (gridPt N q) i| ≤ 1 / (N : ℝ) / 100)
    (ι : Type) (φ : ι → (Fin 2 → ℝ) → ℝ)
    (hφ : ∀ k, ∃ A : Fin (N + 1) × Fin (N + 1) → Fin 5 → ℝ,
      (∀ q i, |A q i - a q| ≤ (1 / (N : ℝ)) ^ 2 / 100) ∧ ∀ x, InCube x → φ k x = mesaMax N Γ A g x)
    (x : Fin 2 → ℝ) (u : Fin 2 → ℝ)
    (hu : u ∈ convexHull ℝ {v | ∃ k, DifferentiableAt ℝ (φ k) x ∧ v = fun j => fderiv ℝ (φ k) x (Pi.single j 1)})
    (hb : BoxSigns u x (ε / 3)) :
    BoxSigns (dh x) x ε := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
