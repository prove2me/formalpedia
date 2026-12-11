-- Prove2me | Theorems.hex_3b.hex_cf.Thm_QuantumEpidemiology_T27_weyl_waterfilling_strict_unique
-- name    : QuantumEpidemiology.T27_weyl_waterfilling_strict_unique
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:20:07.988187+00:00
-- url     : https://prove2.me/theorems/3bcf57a5-b309-5251-a87e-506b0ae179e0
-- title:
--   T27 weyl waterfilling strict unique: T27: Strict uniqueness of Weyl water-filling optimum:
-- statement:
--   T27: Strict uniqueness of Weyl water-filling optimum:
--       if a1 < u1 and a2 <= u2, then a1^2 + a2^2 < u1^2 + u2^2 strictly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEpidemiology.T27_weyl_waterfilling_strict_unique` from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L435-L448

theorem QuantumEpidemiology.T27_weyl_waterfilling_strict_unique (a1 a2 u1 u2 : Int)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (b1 : a1 < u1) (b2 : a2 ≤ u2) :
    a1 * a1 + a2 * a2 < u1 * u1 + u2 * u2 := by sorry
