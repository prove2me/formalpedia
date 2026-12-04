-- Prove2me | Theorems.hex_32.hex_91.Thm_CatalanHashing_Dynamic_graveyard_routed_searches
-- name    : CatalanHashing.Dynamic.graveyard_routed_searches
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T13:34:55.766309+00:00
-- url     : https://prove2.me/theorems/32919bb4-6dcf-5a1c-a5ba-2aaeb672ec74
-- title:
--   Graveyard searches realizing the deletion-descriptor routing rule
-- statement:
--   Construct the bounded decision-tree programs for the same logical static and four auxiliary arrays and admissible parameters as the parent logical dictionary lemma. On every valid oblivious trace, each query must implement the reference routing rule, almost surely, including outcomes with resident fingerprint collisions. The observable access footprints must be measurable.
--
--   For each eligible window, give common-home static and auxiliary scan lengths on the outcomes where the current resident fingerprints are distinct. Bound the expected sum of their normalized lengths, counted as zero for a step whose resident snapshot has a collision, by a uniform constant times the window's operation budgets. This is an unconditional integral with the specified zero charge. It permits dependencies among scan lengths, fingerprints, and repeated queries. The construction must still implement the three searches, the updates and rebuilds, and the collision-free scan estimates from Lemmas 8.1–8.3. The parent handles the routing rule’s abstract correctness, the cost of arbitrary footprints on collisions, and the transition to the full expectation.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§8.1–8.2, in particular the correctness argument preceding Lemma 8.3 and its fingerprint collision estimate. https://arxiv.org/html/2611.05235v1#S8.SS2

import Definitions.hex_40.hex_0d.Def_CatalanHashing_Dynamic_WindowRouting

open MeasureTheory
open scoped NNReal ENNReal

namespace CatalanHashing.Dynamic

open BufferedRows WindowRouting

/-- Realize the static, insertion, and deletion searches, with scan estimates on collision-free resident fingerprints. -/
theorem graveyard_routed_searches :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg : ℕ, 4096 ≤ L ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1/2 → (L : ℝ) < ε*N →
      ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
      ∀ G S : ℕ, (∃ k : ℕ, G = 2^k) → 0 < S →
        64 * ⌈ε*N/L⌉₊ ≤ G → G ≤ 128 * ⌈ε*N/L⌉₊ →
        slots G S ≤ N → (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ) →
        ∃ D : Dictionary (slots G S) w (b+2), D.GlobalBounded (globalAllowance N cg) ∧
          ∀ σ : List (Op w), Valid N ε σ →
            (∀ i : Fin σ.length, ∀ B : Finset (Fin (slots G S)),
              MeasurableSet {ω | touchedAt D σ ω i = B}) ∧
            (∀ᵐ ω ∂(omegaMeasure w), ∀ i : Fin σ.length, ∀ k : Key w, σ[i] = .query k →
              ((D.run ω σ)[i.val]?).map Prod.fst = some
                (routed (stateAt ⌈ε*N/L⌉₊ σ i) (home (G*S) ω) (finger N ω) k)) ∧
            ∀ e : ℕ, let I := windowIndices ⌈ε*N/L⌉₊ σ e
              64 * (∑ i ∈ I, σ[i].rebuildWords) ≤ G →
              ∃ a u : Fin σ.length → Omega w → ℕ,
                (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I,
                  ω ∉ bad N (keys (stateAt ⌈ε*N/L⌉₊ σ i.val).base) → ∃ t < G*S,
                  Covered G S t (a i ω) (u i ω) (touchedAt D σ ω i)) ∧
                (∫⁻ ω, ∑ i ∈ I,
                  (goodCharge N (keys (stateAt ⌈ε*N/L⌉₊ σ i.val).base) ω
                    (a i ω + 1 + ⌈1 / ε⌉₊ * (u i ω + 1)) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                  (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by sorry

end CatalanHashing.Dynamic
