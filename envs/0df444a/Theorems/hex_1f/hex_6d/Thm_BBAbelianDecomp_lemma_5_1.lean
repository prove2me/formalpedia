-- Prove2me | Theorems.hex_1f.hex_6d.Thm_BBAbelianDecomp_lemma_5_1
-- name    : BBAbelianDecomp.lemma_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:15.646485+00:00
-- url     : https://prove2.me/theorems/1f6d7978-0734-53b3-b8bd-482ad3c26231
-- title:
--   Lemma 5.1 — random integer combinations: $\mathrm{TV}(\mu,U(G))\le tN/(4M)$
-- statement:
--   Let $G$ be a finite Abelian group of order $N$, let $t\ge0$, let $\phi:\mathbb Z^t\to G$ be a surjective homomorphism, and let $M\ge1$. If $x$ is uniform on $\{0,\dots,M-1\}^t$ and $\mu$ is the law of $\phi(x)$, then
--   $$\mathrm{TV}(\mu,U(G))\le\frac{tN}{4M}.$$
--
--   The lemma shows that the auxiliary elements $a_j$ and $h_j$, which are random integer combinations with coefficients below $M=2^{2n}$, are exponentially close to uniform. This is what allows Corollaries 2.2 and 4.8 to be applied to them.
--
--   Differences from the source: none.
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Lemma 5.1, p. 36 (PDF 36)

import Mathlib
import Definitions.hex_b5.hex_f7.Def_BBAbelianDecomp_Basic

namespace BBAbelianDecomp

open Classical in
/-- arXiv:2609.36480v2, Lemma 5.1, p. 36 (PDF 36). For a surjective homomorphism `φ : ℤ^t → G` onto a
finite Abelian group of order `N` and `x` uniform on `{0, …, M − 1}^t` (`M ≥ 1`), the law `μ` of
`φ(x)` satisfies `TV(μ, U(G)) ≤ tN/(4M)`. -/
theorem lemma_5_1 (G : Type*) [AddCommGroup G] [Fintype G] (t : ℕ) (φ : (Fin t → ℤ) →+ G)
    (hφ : Function.Surjective φ) (M : ℕ) (hM : 1 ≤ M) :
    tv (fun g : G => ((Finset.univ.filter fun x : Fin t → Fin M =>
          φ (fun i => ((x i : ℕ) : ℤ)) = g).card : ℝ) / (M : ℝ) ^ t) (unif G) ≤
      (t : ℝ) * (Fintype.card G : ℝ) / (4 * (M : ℝ)) := by sorry

end BBAbelianDecomp
