-- Prove2me | solution 1 for Hirsch.polynomial_hirsch_conjecture
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-01T21:17:42.276708+00:00
-- url     : https://prove2.me/submissions/a7b55385-1c11-4fdb-bdda-028adb9a5746

import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_3e.hex_de.Def_HirschPolytopeWitness

/-! The polynomial Hirsch conjecture fails: for the witness polytopes of
`OAIHirsch.exists_hpoly_diameter_exceeds_polynomial_bound`, no `c` and `k` bound the diameter. -/

theorem solution : ¬ (∃ c k : ℕ, ∀ (d n : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
      (Hirsch.Hpoly a b).Nonempty → Bornology.IsBounded (Hirsch.Hpoly a b) →
      Hirsch.DiamLE (Hirsch.Hpoly a b) (c * (n + d) ^ k)) := by
  rintro ⟨c, k, h⟩
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (OAIHirsch.exists_hpoly_diameter_exceeds_polynomial_bound c k))))
  exact hspec.2.2 (h _ _ _ _ hspec.1 hspec.2.1)
