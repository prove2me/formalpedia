-- Prove2me | Theorems.hex_34.hex_05.Thm_ExoticFour_infinitely_many_exotic_smooth_structures_manifold
-- name    : ExoticFour.infinitely_many_exotic_smooth_structures_manifold
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T19:27:45.945112+00:00
-- url     : https://prove2.me/theorems/34051156-5d1c-5337-bb80-a9e624e03dcd
-- title:
--   Every smooth $4$-manifold admits infinitely many exotic smooth structures
-- statement:
--   **It is expected that every smooth four manifold admits infinitely many exotic smooth structures.**
--
--   Precisely: let $M$ be a nonempty smooth $4$-manifold (without boundary) — Hausdorff (`T2Space M`) and second countable (`SecondCountableTopology M`). Then there exists a family of smooth $4$-manifolds $(X_n)_{n \in \mathbb{N}}$, each also Hausdorff and second countable, such that
--
--   - each $X_n$ is homeomorphic to $M$;
--   - no $X_n$ is diffeomorphic to $M$;
--   - $X_m$ is not diffeomorphic to $X_n$ whenever $m \neq n$.
--
--   In words: every nonempty smooth four-manifold admits infinitely many pairwise non-diffeomorphic smooth structures beyond its own — infinitely many exotic smooth structures.
--
--   The Hausdorff and second-countability hypotheses are necessary for the statement to match the conjecture: `ChartedSpace` + `IsManifold` alone also describe non-Hausdorff "branching" spaces and non-second-countable spaces, which are not smooth manifolds in the standard sense and lie outside the scope of the cited conjecture. Both hypotheses are required of $M$ and of every $X_n$; since each $X_n$ comes with a homeomorphism $X_n \simeq_t M$, this is consistent. No compactness hypothesis is imposed — the mission is the general conjecture for all nonempty smooth $4$-manifolds, not only closed ones. (Replaces `ExoticFour.infinitely_many_exotic_smooth_structures`, which quantified over every charted space modelled on $\mathbb{R}^4$ with no Hausdorff or second-countability assumption; the old theorem is deprecated.)
-- source:
--   Folklore conjecture on smooth structures on 4-manifolds (standard setting: Hausdorff, second-countable topological manifolds); recorded in the discussion around the smooth Poincare conjecture, https://mathoverflow.net/questions/97464/how-to-tackle-the-smooth-poincare-conjecture ; see also Gompf--Stipsicz, 4-Manifolds and Kirby Calculus, AMS 1999, https://doi.org/10.1090/gsm/027

import Mathlib
open scoped Manifold ContDiff
open Metric

namespace ExoticFour

/-- Every nonempty smooth $4$-manifold (Hausdorff and second countable)
admits infinitely many exotic smooth structures: a family of smooth
$4$-manifolds $(X_n)$, each Hausdorff and second countable, such that every
$X_n$ is homeomorphic to $M$, no $X_n$ is diffeomorphic to $M$, and $X_m$ is
not diffeomorphic to $X_n$ whenever $m \neq n$. -/
theorem infinitely_many_exotic_smooth_structures_manifold
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] (hM : Nonempty M) :
    ∃ (X : ℕ → Type) (_ : ∀ n, TopologicalSpace (X n))
      (_ : ∀ n, T2Space (X n)) (_ : ∀ n, SecondCountableTopology (X n))
      (_ : ∀ n, ChartedSpace (EuclideanSpace ℝ (Fin 4)) (X n))
      (_ : ∀ n, IsManifold (𝓡 4) ∞ (X n)),
      (∀ n, Nonempty (X n ≃ₜ M)) ∧
      (∀ n, IsEmpty (X n ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ M)) ∧
      ∀ m n, m ≠ n → IsEmpty (X m ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X n) := by
  sorry

end ExoticFour
