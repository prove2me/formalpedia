-- Prove2me | Theorems.hex_0a.hex_22.Thm_QuantumBiologicalClocks_diff_of_sq
-- name    : QuantumBiologicalClocks.diff_of_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:07:44.925162+00:00
-- url     : https://prove2.me/theorems/0a2222a0-4bcc-5eec-9726-dc43fce7717b
-- title:
--   Diff of sq (ARR-2026-4AVJK8AD7995J9QP)
-- statement:
--   Formalized theorem `QuantumBiologicalClocks.diff_of_sq` from **Non-Commutative Quantum Biological Clocks: Breaking the Barato-Seifert and Aldous-Shepp Ceilings, Exact Quantum TUR Violation, and Coherent Circadian Temperature Compensation** (`ARR-2026-4AVJK8AD7995J9QP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumBiologicalClocks.lean` (`ARR-2026-4AVJK8AD7995J9QP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Biological Clocks: Breaking the Barato-Seifert and Aldous-Shepp Ceilings, Exact Quantum TUR Violation, and Coherent Circadian Temperatur", AIRR.SCIENCE record ARR-2026-4AVJK8AD7995J9QP, https://airr.science/papers/ARR-2026-4AVJK8AD7995J9QP/ — lean/QuantumBiologicalClocks.lean#L49-L55

theorem QuantumBiologicalClocks.diff_of_sq (x y : Int) :
    (x - y) * (x + y) = x * x - y * y := by sorry
