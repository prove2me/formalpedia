-- Prove2me | Theorems.hex_45.hex_b0.Thm_KColoringFaster_ListBootstrap_seed_core
-- name    : KColoringFaster.ListBootstrap.seed_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:34:28.743659+00:00
-- url     : https://prove2.me/theorems/45b08f37-6668-4bb1-91af-9f3d216e747b
-- title:
--   Seed shortening (Lemma 4.1) from a (k-1)-list-coloring search algorithm
-- statement:
--   This is Lemma 4.1 (seed shortening) with the $(k-1)$-list-coloring algorithm given in its search form.
--
--   Fix $k\ge 2$ and $1\le a<2$. An active vertex of a $k$-list-coloring instance is one whose list has exactly $k$ colors. Relative to a list coloring $w$, an active vertex $v$ is **bad** if every color of $L(v)$ occurs on at most $\Delta_1$ neighbours of $v$ in $w$.
--
--   There are constants $\beta_0>0$, $\Delta_1\in\mathbb N$, $C_S<2$ and $c>0$, depending only on $k$ and $a$, with the following property. Suppose some randomized algorithm, on every $(k-1)$-list-coloring instance with $n$ vertices, runs in $O^*(a^n)$ time on every coin string and, whenever the instance is colorable, outputs a list coloring with probability at least $1-e^{-n}$. Then some algorithm, on every $k$-list-coloring instance with $n$ vertices,
--
--   1. runs in $O^*(C_S^n)$ time on every coin string, and
--   2. for every list coloring $w$ of the instance with at most $\beta_0 n$ bad active vertices, outputs a list coloring with probability at least $1-e^{-cn}$.
--
--   The algorithm samples a random seed $Z$, enumerates the colorings of $Z$ and of the active vertices it does not shorten, and passes the residual $(k-1)$-list-coloring instance to the assumed search algorithm. Together with Lemma 3.1 (decision to search), this proves Lemma 4.1.
--
--   **Formalization Note** Algorithms are programs of the integer RAM `CongruencyTU`, with running times and success probabilities as in the mission's `Algorithms` definitions (`RandFinds`, `AllRunsBounded`, `coinFrac`).
-- source:
--   Zamir et al., arXiv:2607.25973 (k-Coloring is Faster than Computing the Chromatic Number), Section 4.1, Lemma 4.1 (Seed shortening) and its proof, p. 12

import Mathlib
import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances
import Definitions.hex_09.hex_4c.Def_KColoringFaster_ListBootstrap_Algorithms

open Classical

namespace KColoringFaster.ListBootstrap

open CongruencyTU

theorem seed_core (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha1 : 1 ≤ a) (ha2 : a < 2) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ Δ₁ : ℕ, ∃ CS : ℝ, CS < 2 ∧ ∃ c : ℝ, 0 < c ∧
      (RandFinds encList ListInstance.n (MaxListLE (k - 1)) IsColoringOutput
          (fun I => a ^ I.n) (expErr 1) →
        ∃ (P : Program) (p q : Polynomial ℕ), ∀ I : ListInstance, MaxListLE k I →
          AllRunsBounded P q (encList I) (budget p (encList I) (CS ^ I.n)) ∧
          ∀ w : Fin I.n → ℕ, IsListColoring I w → (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n →
            1 - expErr c I.n ≤
              coinFrac P (encList I) (budget p (encList I) (CS ^ I.n)) (IsColoringOutput I)) := by sorry

end KColoringFaster.ListBootstrap
