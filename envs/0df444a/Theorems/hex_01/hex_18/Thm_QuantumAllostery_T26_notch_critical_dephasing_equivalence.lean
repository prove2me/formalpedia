-- Prove2me | Theorems.hex_01.hex_18.Thm_QuantumAllostery_T26_notch_critical_dephasing_equivalence
-- name    : QuantumAllostery.T26_notch_critical_dephasing_equivalence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:10:44.446007+00:00
-- url     : https://prove2.me/theorems/011897d3-a4d1-5433-a094-f0969bf1ae8e
-- title:
--   T26 notch critical dephasing equivalence: T26: Exact critical dephasing threshold restoring classical monotonicity (Theorem 4 & 6):
-- statement:
--   T26: Exact critical dephasing threshold restoring classical monotonicity (Theorem 4 & 6):
--       Since R = 4*Om^2 / (g20*(g20+2*gp)) and al = (g20+2*gp)/(go+g20),
--       R^2*al + R - al > 0 <=> 16*Om^4 + 4*Om^2*g20*(go+g20) > g20^2*(g20+2*gp)^2!
--       Thus the notch exists iff (g20 + 2*gp)^2 < (16*Om^4 + 4*Om^2*g20*(go+g20)) / g20^2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumAllostery.T26_notch_critical_dephasing_equivalence` from `lean/QuantumAllostery.lean` (`ARR-2026-03G9K9YB7G9F1APW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Allostery and Ultrasensitive Biosensing: Breaking the Classical Matrix-Tree Hill Ceiling via Coherent Zeno Transitions", AIRR.SCIENCE record ARR-2026-03G9K9YB7G9F1APW, https://airr.science/papers/ARR-2026-03G9K9YB7G9F1APW/ — lean/QuantumAllostery.lean#L328-L345

theorem QuantumAllostery.T26_notch_critical_dephasing_equivalence (Om g20 go gt : Int) :
    -- Cleared by g20^2 * gt * (go + g20):
    -- (4*Om^2)^2 * gt + 4*Om^2 * g20 * gt * (go + g20) - g20^2 * gt^3
    -- = gt * (16*Om^4 + 4*Om^2*g20*(go + g20) - g20^2*gt^2)
    (4 * (Om * Om)) * (4 * (Om * Om)) * gt +
    (4 * (Om * Om)) * g20 * gt * (go + g20) -
    (g20 * g20) * (gt * gt * gt) =
    gt * (16 * (Om * Om * Om * Om) + 4 * (Om * Om) * g20 * (go + g20) - (g20 * g20) * (gt * gt)) := by sorry
