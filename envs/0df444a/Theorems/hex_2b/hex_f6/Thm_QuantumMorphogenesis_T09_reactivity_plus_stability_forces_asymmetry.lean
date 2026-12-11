-- Prove2me | Theorems.hex_2b.hex_f6.Thm_QuantumMorphogenesis_T09_reactivity_plus_stability_forces_asymmetry
-- name    : QuantumMorphogenesis.T09_reactivity_plus_stability_forces_asymmetry
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:15:48.623306+00:00
-- url     : https://prove2.me/theorems/2bf6d834-e3c4-588f-a9bb-3a4486560c08
-- title:
--   T09 reactivity plus stability forces asymmetry: T09: Automatic asymmetry theorem (NO extra b != a hypothesis needed!):
-- statement:
--   T09: Automatic asymmetry theorem (NO extra b != a hypothesis needed!):
--       Homogeneous stability (Delta0 = g1*g2 - a*b > 0) AND strict reactivity ((a+b)^2 > 4*g1*g2)
--       AUTOMATICALLY force (b - a)^2 > 4*Delta0 > 0 (hence b != a)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMorphogenesis.T09_reactivity_plus_stability_forces_asymmetry` from `lean/QuantumMorphogenesis.lean` (`ARR-2026-4ZTB1WN1HX9JST5G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Morphogenesis: Equal-Diffusion Lindblad-Turing Instability, Exact Reactivity-Dispersion Equivalence, and Bloch-Ball Pattern Formation", AIRR.SCIENCE record ARR-2026-4ZTB1WN1HX9JST5G, https://airr.science/papers/ARR-2026-4ZTB1WN1HX9JST5G/ — lean/QuantumMorphogenesis.lean#L129-L136

theorem QuantumMorphogenesis.T09_reactivity_plus_stability_forces_asymmetry (g1 g2 a b : Int)
    (hdet : 0 < g1 * g2 - a * b) (hreac : 4 * (g1 * g2) < (a + b) * (a + b)) :
    4 * (g1 * g2 - a * b) < (b - a) * (b - a) ∧ 0 < (b - a) * (b - a) := by sorry
