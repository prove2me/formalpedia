-- Prove2me | Theorems.hex_0c.hex_a7.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction_exact
-- name    : DirectedGlobalMincut.Sampling.iterated_marginal_contraction_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:45:45.583055+00:00
-- url     : https://prove2.me/theorems/0ca74c26-ba3d-5e97-82c9-38252604c1bd
-- title:
--   Iterated exact marginal contraction: $\mathbb E[\mathbf 1_{T_t}]=(1-2^{-t})x+2^{-t}\mathbf 1_{T_0}$
-- statement:
--   Iterated exact marginal contraction.
--
--   Let $\kappa$ be a Markov kernel on edge sets of $G$ which maps every spanning $r$-arborescence $T$ to a distribution supported on spanning $r$-arborescences, with **exact** marginals
--
--   $$\mathbb E_{T'\sim\kappa(T)}[\mathbf 1_{T'}]=\frac{\mathbf 1_T+x}{2}$$
--
--   for a fixed vector $x\in\mathbb R^{E}$. Start the chain at a spanning $r$-arborescence $T_0$ and let $T_t$ be its state after $t$ steps. Then:
--
--   1. every $T_t$ is almost surely a spanning $r$-arborescence;
--   2. for every arc $e$,
--   $$\mathbb E[\mathbf 1_{T_t}(e)]=(1-2^{-t})\,x_e+2^{-t}\,\mathbf 1_{T_0}(e).$$
--
--   This is the equality version of the iteration step in the proof of Theorem 2.1 from Lemma 2.2: there the kernel only satisfies $\le$ with a dominating $q$, and one obtains $\le$. With the exact kernel provided by the exact marginal contraction lemma, the marginals of the chain are known exactly and converge geometrically to $x$.
--
--   **Formalization Note** The $t$-step law is the $t$-fold iterate of $\mu\mapsto\mu\gg\!=\kappa$ starting from the point mass at $T_0$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 2.1 from Lemma 2.2, p. 3: 'E[1_{T_t}] <= (1-2^{-t}) q + 2^{-t} 1_{T_0}' (iterating Marginal Contraction); here the exact (equality) version for a kernel with exact marginals (1_T + x)/2; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem iterated_marginal_contraction_exact {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e = (incidence T e + x e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    (∀ T ∈ ((fun μ => μ.bind κ)^[t] (PMF.pure T₀)).support, IsTree G r T) ∧
    (∀ e, ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * incidence T e =
      (1 - (2 : ℝ)⁻¹ ^ t) * x e + (2 : ℝ)⁻¹ ^ t * incidence T₀ e) := by sorry

end DirectedGlobalMincut.Sampling
