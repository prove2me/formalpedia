-- Prove2me | Theorems.hex_1e.hex_96.Thm_TestingEstimation_Dense_FF_family_union_bound
-- name    : TestingEstimation.Dense.FF.family_union_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:42.053777+00:00
-- url     : https://prove2.me/theorems/1e96217d-ea79-51fd-9ea6-c957b2aa6de7
-- title:
--   Union bound for a seed-indexed family of block-dependent assignments
-- statement:
--   Let $X,A,J$ be finite sets with $X,J$ nonempty, $N\ge1$, $k,T\ge0$. Let $P:X^k\times A^k\to[0,1]$ vanish on tuples $v$ with a repeated vertex, and let $O$ be an upper bound for the full instance: $\mathbb E_{v\in X^k}P(v;\varphi(v_1),\dots,\varphi(v_k))\le O$ for every $\varphi:X\to A$. Let $D\subseteq[N]$, $b:[N]\to[T]$, and let $\Phi(u,j,t,x)\in A$ be a family of block-dependent assignments ($j\in J$, $t<T$, $x\in X$) depending on the sample $u\in X^N$ only through $u|_D$. Then for every selection $\mathrm{sel}:X^N\to J$ and every $t>0$,
--
--   $$\mathbb E_u\,\mathbb E_{i\in[N]^k}P\Big(u_{i_1},\dots,u_{i_k};\big(\Phi(u,\mathrm{sel}(u),b(i_r),u_{i_r})\big)_{r}\Big)\le O+\frac{k^2}{N}+t+|J|\,e^{-2t^2N/k^2}+\frac{k|D|}{N},$$
--
--   for $u$ uniform on $X^N$.
--
--   The proof conditions on the coordinates in $D$ (the remaining ones stay i.i.d.), applies McDiarmid's inequality with bounded differences $k/N$ to each member of the family, takes a union bound over $J$, and bounds the mean of a block-dependent assignment by $O$ through a random block selector.
--
--   **Formalization Note** The maximum over $J$ is expressed through an arbitrary selection function `sel`.
-- source:
--   BCCFM arXiv:2608.00203, proof of Theorem 3.3 (p. 7) and Lemma 3.1, i.i.d.-positions form; used for Theorem 3 of Carenini et al. (STOC 2027 #583, p. 16)

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

namespace TestingEstimation.Dense.FF

theorem family_union_bound {X A J : Type} [Fintype X] [Nonempty X] [Fintype A]
    [Fintype J] [Nonempty J] (k N T : ℕ) (hN : 0 < N)
    (P : (Fin k → X) → (Fin k → A) → ℝ) (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1)
    (hP0 : ∀ v ζ, ¬ Function.Injective v → P v ζ = 0)
    (O : ℝ) (hO : ∀ φ : X → A, mean (fun v : Fin k → X => P v (φ ∘ v)) ≤ O)
    (D : Finset (Fin N)) (b : Fin N → Fin T)
    (Φ : (Fin N → X) → J → Fin T → X → A)
    (hΦ : ∀ u u' : Fin N → X, (∀ p ∈ D, u p = u' p) → Φ u = Φ u')
    (sel : (Fin N → X) → J) (t : ℝ) (ht : 0 < t) :
    mean (fun u : Fin N → X => mean (fun i : Fin k → Fin N =>
        P (u ∘ i) (fun r => Φ u (sel u) (b (i r)) (u (i r))))) ≤
      O + (k:ℝ) ^ 2 / N + t + Fintype.card J * Real.exp (-2 * t ^ 2 * N / (k:ℝ) ^ 2) +
        k * D.card / N := by sorry

end TestingEstimation.Dense.FF
