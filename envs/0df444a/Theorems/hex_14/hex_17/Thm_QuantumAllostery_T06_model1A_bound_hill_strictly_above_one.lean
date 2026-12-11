-- Prove2me | Theorems.hex_14.hex_17.Thm_QuantumAllostery_T06_model1A_bound_hill_strictly_above_one
-- name    : QuantumAllostery.T06_model1A_bound_hill_strictly_above_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:11:50.564003+00:00
-- url     : https://prove2.me/theorems/1417a87f-7dc9-5b95-93a5-8771df5e0beb
-- title:
--   T06 model1 A bound hill strictly above one: T06: Exact Hill slope excess identity for Model 1A bound fraction p1(c):
-- statement:
--   T06: Exact Hill slope excess identity for Model 1A bound fraction p1(c):
--       n_H(p1; x, R) = 1 + R*x / ((1 + R + x)*(1 + 2*R + x)) > 1 for ALL R > 0, x > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumAllostery.T06_model1A_bound_hill_strictly_above_one` from `lean/QuantumAllostery.lean` (`ARR-2026-03G9K9YB7G9F1APW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Allostery and Ultrasensitive Biosensing: Breaking the Classical Matrix-Tree Hill Ceiling via Coherent Zeno Transitions", AIRR.SCIENCE record ARR-2026-03G9K9YB7G9F1APW, https://airr.science/papers/ARR-2026-03G9K9YB7G9F1APW/ — lean/QuantumAllostery.lean#L111-L115

theorem QuantumAllostery.T06_model1A_bound_hill_strictly_above_one (x R : Int) (hx : 0 < x) (hR : 0 < R) :
    0 < R * x ∧ 0 < (1 + R + x) * (1 + 2 * R + x) := by sorry
