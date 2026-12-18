-- Prove2me | Theorems.hex_3f.hex_af.Thm_BBAbelianDecomp_theorem_4_7
-- name    : BBAbelianDecomp.theorem_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:14.987689+00:00
-- url     : https://prove2.me/theorems/3fafb557-1ad3-5d03-8613-d7e0308d62bc
-- title:
--   Theorem 4.7 — random-subset sampling gives a basis of $L$ with norms $<e^{33(d+b)}$ w.p. $1-O(e^{-4d^2})$
-- statement:
--   Let $G$ be a finite Abelian group of order $N$, let $K\le G$, and put $n=\lceil\log_2N\rceil$. Fix $c>0$ and set $d=\lceil\sqrt n\rceil+\lceil c\log_2n\rceil$. Fix an integer $0\le b\le d$ and elements $w_1,\dots,w_b\in G$ before sampling. Choose $\mathcal X\subseteq G$ uniformly among the subsets of size $X=\lceil n^{500\sqrt n}\rceil$, and then choose $g_1,\dots,g_d$ independently and uniformly from $\mathcal X$. For $n$ sufficiently large depending only on $c$, with probability at least $1-O(e^{-4d^2})$ over $\mathcal X$ and the $g_i$, the lattice $L=\Phi^{-1}(K)$ of Equation (9) has an integral basis $b_1,\dots,b_{d+b}$ with
--   $$\max_j\|b_j\|_2<e^{33(d+b)}.$$
--   The bound is uniform in $0\le b\le d$ and in the fixed elements.
--
--   This is the short-basis theorem for the random-subset experiment.
--
--   Differences from the source:
--   - encoding: O(·), Õ(·), 'sufficiently large n' → explicit constants ∃ C k n₀ chosen before n and G (after κ and C_enc where those occur); Õ(f) is ≤ C·f·(log₂ n)^k; reason: the standard reading of asymptotic bounds uniform in the group; a G-dependent constant would trivialise the statement
--   - encoding: O(e^{−4d²}) uniform in b, w, K, G → ∃ C absolute chosen before c, G, K, b, w; reason: absolute constant
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Theorem 4.7, p. 21 (PDF 21)

import Mathlib
import Definitions.hex_b7.hex_96.Def_BBAbelianDecomp_Character

namespace BBAbelianDecomp

/-- arXiv:2609.36480v2, Theorem 4.7, p. 21 (PDF 21). There is an absolute constant `C` such that for
every `c > 0` and all sufficiently large `n` (depending only on `c`): for every finite Abelian group
`G` of order `N` with `n = ⌈log₂ N⌉`, `d = ⌈√n⌉ + ⌈c log₂ n⌉`, every `K ≤ G`, every `0 ≤ b ≤ d` and
all fixed `w_1, …, w_b ∈ G`, if `𝒳` is a uniformly random subset of size `X = ⌈n^{500√n}⌉` and
`g_1, …, g_d` are independent uniform samples from `𝒳`, then with probability at least
`1 − C e^{−4d²}` the lattice `L = Φ⁻¹(K)` of Equation (9) has an integral basis `b_1, …, b_{d+b}`
with `max_j ‖b_j‖₂ < e^{33(d+b)}`. -/
theorem theorem_4_7 : ∃ C : ℝ, ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ,
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    n₀ ≤ Nat.clog 2 (Fintype.card G) → ∀ (K : AddSubgroup G) (b : ℕ),
    b ≤ dParam (Nat.clog 2 (Fintype.card G)) c → ∀ w : Fin b → G,
    1 - C * Real.exp (-4 * (dParam (Nat.clog 2 (Fintype.card G)) c : ℝ) ^ 2) ≤
      probSubsetSample (Xparam (Nat.clog 2 (Fintype.card G))) (dParam (Nat.clog 2 (Fintype.card G)) c)
        (fun g => HasShortBasis (preLattice K (Sum.elim g w))
          (Real.exp (33 * ((dParam (Nat.clog 2 (Fintype.card G)) c + b : ℕ) : ℝ)))) := by sorry

end BBAbelianDecomp
