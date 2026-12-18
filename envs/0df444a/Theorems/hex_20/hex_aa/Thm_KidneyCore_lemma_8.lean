-- Prove2me | Theorems.hex_20.hex_aa.Thm_KidneyCore_lemma_8
-- name    : KidneyCore.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:34.216204+00:00
-- url     : https://prove2.me/theorems/20aa4fef-dd0c-5a11-a9a4-6c337df9b396
-- title:
--   Lemma 8 — realizing prescribed two- and three-cycle patterns
-- statement:
--   On $R_h$ (for a fixed representative system), pairwise-disjoint supplied sets of exactly $q$ vertices for each slot of a representative length-two or length-three pattern admit vertex-disjoint directed cycle copies leaving at most $2h$ supplied vertices uncovered in each slot and at most $6h$ in total.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Lemma 8

import Definitions.hex_d3.hex_0c.Def_KidneyCore_RandomCompatibilityModel_Rh

namespace KidneyCore

/-- Lemma 8, arXiv:2602.10725v2, p. 42: on `R_h`, supplied pattern slots can be realized with
at most `2h` uncovered vertices per slot and `6h` overall. -/
theorem lemma_8 {Org V Φ Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (M : RandomCompatibilityModel Org V Φ Ω) (ω : Ω) (h q : ℕ)
    (R : Set (AugmentedPattern M)) (hR : IsPatternRepresentatives M R)
    (π : AugmentedPattern M) (hπ : π ∈ R) (S : ∀ j : Fin π.length, Finset V)
    (hRh : M.Rh R ω h)
    (hcard : ∀ j, (S j).card = q)
    (hclass : ∀ j v, v ∈ S j → M.classOf v = π.slot j)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ R : PatternRealization M ω π S, R.count ≤ q ∧
      q - R.count ≤ 2 * h ∧ π.length * (q - R.count) ≤ 6 * h := by sorry

end KidneyCore
