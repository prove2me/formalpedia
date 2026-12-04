-- Prove2me | Theorems.hex_1c.hex_d4.Thm_CatalanHashing_Dynamic_primary_run_envelope
-- name    : CatalanHashing.Dynamic.primary_run_envelope
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T15:33:21.790264+00:00
-- url     : https://prove2.me/theorems/1cd4bf78-edc6-5419-8891-3c1cabcb053f
-- title:
--   A single run bounds every intermediate primary-table scan with fixed per-key volume caps
-- statement:
--   At load at most one half, assign each distinct key a positive symbol budget. If the marked key has the largest budget, there is a single measurable random run length whose first and second moments scale with that budget and its square. It bounds every occupied forward prefix starting from the marked key’s home in every intermediate table whose per-key symbol counts respect those budgets and whose symbols have an occupied path from their owner’s home. The intermediate tables and their occupants can depend on the hashes.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, Lemma C.3 and Lemma 4.2. https://arxiv.org/html/2611.05235v1#A3

import Definitions.hex_91.hex_8d.Def_CatalanHashing_Dynamic_WindowCharges
open MeasureTheory
open scoped ENNReal NNReal Classical

namespace CatalanHashing.Dynamic

/-- One final run bounds every forward prefix of any intermediate priority table with these per-key budgets. -/
theorem primary_run_envelope :
    ∃ C : ℝ≥0, ∀ (w m : ℕ) [NeZero m] (ι : Type) [Fintype ι]
      (key : ι → Key w), Function.Injective key → ∀ (len : ι → ℕ), (∀ y, 1 ≤ len y) →
      2*(∑ y, len y) ≤ m → ∀ x : ι, (∀ y, len y ≤ len x) →
      ∃ R : Omega w → ℕ, Measurable R ∧
        (∫⁻ ω, (R ω : ℝ≥0∞) ∂(omegaMeasure w)) ≤ C*(len x : ℝ≥0∞) ∧
        (∫⁻ ω, (R ω : ℝ≥0∞)^2 ∂(omegaMeasure w)) ≤ C*(len x : ℝ≥0∞)^2 ∧
        ∀ (ω : Omega w) (owner : Fin m → Option ι),
          let c := fun y => canonical m (ω (0,key y))
          (∀ y, (Finset.univ.filter (fun d => owner d=some y)).card ≤ len y) →
          (∀ d y, owner d=some y → ∀ e, cdist (c y) e ≤ cdist (c y) d → owner e≠none) →
          ∀ n ≤ m, (∀ j<n, owner (shift (c x) j)≠none) → n ≤ R ω := by sorry

end CatalanHashing.Dynamic
