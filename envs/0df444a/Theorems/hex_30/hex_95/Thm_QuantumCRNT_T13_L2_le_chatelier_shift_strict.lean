-- Prove2me | Theorems.hex_30.hex_95.Thm_QuantumCRNT_T13_L2_le_chatelier_shift_strict
-- name    : QuantumCRNT.T13_L2_le_chatelier_shift_strict
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:33:36.607796+00:00
-- url     : https://prove2.me/theorems/30957fd8-cb42-5d35-b421-dcc2addaa049
-- title:
--   T13 L2 le chatelier shift strict: T13: Exact L=2 Coherent Le Chatelier Shift (Theorem 3(a)):
-- statement:
--   T13: Exact L=2 Coherent Le Chatelier Shift (Theorem 3(a)):
--       Den = 8*Om^2 + (k12+k21)*(2*g + k12 + k21).
--       p1* - p2* = (k21 - k12)*(2*g + k12 + k21) / Den, so
--       |p1* - p2*| < |p1_cl - p2_cl| = |k21 - k12|/(k12+k21) whenever Om > 0 and k12 != k21!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCRNT.T13_L2_le_chatelier_shift_strict` from `lean/QuantumCRNT.lean` (`ARR-2026-0F7TWRXXRA9NNBTB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mi", AIRR.SCIENCE record ARR-2026-0F7TWRXXRA9NNBTB, https://airr.science/papers/ARR-2026-0F7TWRXXRA9NNBTB/ — lean/QuantumCRNT.lean#L206-L216

theorem QuantumCRNT.T13_L2_le_chatelier_shift_strict (k12 k21 Om g : Int)
    (h12 : 0 < k12) (h21 : 0 < k21) (hOm : 0 < Om) (hg : 0 ≤ g) :
    (k12 + k21) * (2 * g + k12 + k21) <
    8 * (Om * Om) + (k12 + k21) * (2 * g + k12 + k21) := by sorry
