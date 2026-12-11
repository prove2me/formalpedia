-- Prove2me | Theorems.hex_0f.hex_ba.Thm_QuantumCloningEstimation_clone_unot_beats_conj_strict_d_ge_3
-- name    : QuantumCloningEstimation.clone_unot_beats_conj_strict_d_ge_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:11:17.855528+00:00
-- url     : https://prove2.me/theorems/0fbafbc3-5f46-5ece-b742-8d666ac30877
-- title:
--   Clone unot beats conj strict d ge 3: Theorem 17 (Thm 4.1c): Strict separation for every d >= 3:
-- statement:
--   Theorem 17 (Thm 4.1c): Strict separation for every d >= 3:
--       Joint Cloning + Universal-NOT strictly beats Joint Cloning + Complex Conjugation
--       for all w1, w2 > 0 (both linear offset and radicand are strictly larger).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.clone_unot_beats_conj_strict_d_ge_3` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L255-L273

theorem QuantumCloningEstimation.clone_unot_beats_conj_strict_d_ge_3 (d w1 w2 : Int)
    (hd : 3 ≤ d) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    ((2 * (w1 + d * w2) + d * (w1 - w2)) - (2 * (w1 + w2) + w1 * d) = (d - 2) * w2) ∧
    (0 < (d - 2) * w2) ∧
    ((d * d * (w1 + w2) * (w1 + w2) - 4 * w1 * w2) - ((w1 * d) * (w1 * d) + 4 * w2 * (w1 + w2))
      = (d * d - 4) * w2 * w2 + 2 * (d * d - 4) * w1 * w2) ∧
    (0 < (d * d - 4) * w2 * w2 + 2 * (d * d - 4) * w1 * w2) := by sorry
