-- Prove2me | Theorems.hex_46.hex_41.Thm_QuantumEpidemiology_T34_rabi_threshold_equivalence
-- name    : QuantumEpidemiology.T34_rabi_threshold_equivalence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:18:56.652837+00:00
-- url     : https://prove2.me/theorems/4641222f-06cc-5ac8-a786-258ebb0b3a7d
-- title:
--   T34 rabi threshold equivalence: T34: Exact equivalence between linearized instability P(g) < 0 and R0_Q(w) > 1:
-- statement:
--   T34: Exact equivalence between linearized instability P(g) < 0 and R0_Q(w) > 1:
--       2 * P(g) = 2 * g * (g^2 + w^2) - c * (2 * g^2 + w^2), so
--       P(g) < 0 <-> c * (2 * g^2 + w^2) > 2 * g * (g^2 + w^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEpidemiology.T34_rabi_threshold_equivalence` from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L537-L547

theorem QuantumEpidemiology.T34_rabi_threshold_equivalence (c g w2 : Int) :
    2 * (g * g * g - c * (g * g) + w2 * g) - c * w2 =
      2 * g * (g * g + w2) - c * (2 * (g * g) + w2) := by sorry
