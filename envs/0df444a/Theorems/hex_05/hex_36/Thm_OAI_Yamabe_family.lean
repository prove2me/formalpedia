-- Prove2me | Theorems.hex_05.hex_36.Thm_OAI_Yamabe_family
-- name    : OAI.Yamabe.family
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T17:49:11.211085+00:00
-- url     : https://prove2.me/theorems/0536d217-0383-5a3f-8bed-f6d89ff188a7
-- title:
--   Theorem 1.1 — infinitely many pairwise nondiffeomorphic exotic four-spheres with Yamabe invariant bounds
-- statement:
--   OpenAI, p. 2: “**Theorem 1.1.** *There are infinitely many pairwise nondiffeomorphic smoothings $X$ of $S^4$ satisfying $Y(X) \le -8\sqrt{2}\,\pi$, $\|R_g^-\|_{L^2} \ge 8\sqrt{2}\,\pi$ for every metric $g$. For each positive odd $n$ the same holds with $S^4$ replaced by the spin of $L(n,1)$, a rational homology four-sphere with fundamental group cyclic of order $n$.*”
--
--   The statement, from the bundle `Def_YamabeFamily`: there is a real $c > 0$ and a sequence $X_i$ ($i \in \mathbb{N}$) of types, each with a topology, a chosen chart at every point (smoothly compatible), and a $\sigma$-algebra equal to the Borel one, such that every $X_i$ satisfies `ExoticFourSphere` (smooth structure on a space homeomorphic to the 4-sphere, not diffeomorphic to it) and `YamabeBounds (X i) c`, and no two distinct $X_i, X_j$ are diffeomorphic. `YamabeBounds` gives, for every smooth Riemannian metric on $X_i$, a unique volume measure and $\|R_g^-\|_{L^2} \ge c$, together with $-8\sqrt{2}\,\pi \le Y(X_i) \le -c$.
--
--   **Formalization note.** The Lean follows OpenAI's comparator challenge, whose docstring reads “infinitely many pairwise nondiffeomorphic exotic four-spheres and a common constant $c > 0$ such that every smooth metric on each sphere satisfies $\|R^-\|_2 \ge c$ and each Yamabe invariant lies in $[-8\sqrt2\pi, -c]$”. It departs from the quoted theorem in five ways.
--   - The constant is not fixed to $8\sqrt{2}\,\pi$: any common $c > 0$ is accepted, so the statement does not by itself give $Y(X) \le -8\sqrt{2}\,\pi$ or $\|R_g^-\|_{L^2} \ge 8\sqrt{2}\,\pi$. The Lean states what the paper's headline needs for distinguishing the smoothings from the standard sphere (a negative Yamabe invariant, which is positive for $S^4$) but not the numerical constant.
--   - It adds the lower bound $-8\sqrt{2}\,\pi \le Y(X_i)$ for every $i$. The paper says (p. 11) that the metrics of its companion paper give $Y(E) \ge -8\sqrt{2}\,\pi$ for the sphere $E$, and of the family built from $E$: “This argument gives no uniform lower bound as $r$ varies.” The lower bound is thus not part of Theorem 1.1, and the paper's argument for the family does not supply it.
--   - Only the sphere family is stated; the second sentence of the theorem (the spins of the lens spaces $L(n,1)$, $n$ odd) is not.
--   - The norm $\|R_g^-\|_{L^2}$ is the Lean `negNorm`, a Bochner integral that is $0$ when the integrand is not integrable, so $c \le \|R_g^-\|_{L^2}$ with $c > 0$ also forces $R_g^-$ to be square integrable, while the paper's norm may be $+\infty$.
--   - Existence of a unique volume measure is required of every metric (so that `vol` is that measure). The infimum in $Y$ is the paper's, computed with the formal definitions of the bundle (single chart at each point, junk values where Mathlib's functions are total).
--
--   Both “smoothings” and “pairwise nondiffeomorphic” are unoriented here, as in the paper's final remark that forgetting orientation identifies at most two oriented types.
--
--   The paper's results beyond this statement, among them Theorem 4.1 (the polynomial monopole degree $\nu$) and Corollary 4.2, are not part of it.
-- source:
--   OpenAI, Polynomial monopole degrees and infinitely many exotic four-spheres, OpenAI Math Release preprint, December 4, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026/paper.pdf, p. 2, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/YamabeFamily.lean (result family 381), Apache License 2.0

import Definitions.hex_b0.hex_9e.Def_YamabeFamily

open scoped Manifold ContDiff

namespace OAI.Yamabe

theorem family :
  ∃ c : ℝ, 0 < c ∧
  ∃ (X : ℕ → Type)
    (_ : ∀ i, TopologicalSpace (X i))
    (_ : ∀ i, ChartedSpace Coord4 (X i))
    (_ : ∀ i, IsManifold (𝓡 4) ∞ (X i))
    (_ : ∀ i, MeasurableSpace (X i))
    (_ : ∀ i, BorelSpace (X i)),
    (∀ i, ExoticFourSphere (X i) ∧ YamabeBounds (X i) c) ∧
    ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₘ⟮𝓡 4, 𝓡 4⟯ X j) := by
  sorry

end OAI.Yamabe
