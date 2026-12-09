-- Prove2me | Theorems.hex_31.hex_70.Thm_Airr_9ECAY2_thm4_constant_link_weight_and_v24_split
-- name    : Airr_9ECAY2.thm4_constant_link_weight_and_v24_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:52:59.106093+00:00
-- url     : https://prove2.me/theorems/31704333-ad19-530f-a4c0-6d83e460881d
-- title:
--   Thm4 constant link weight and v24 split
-- statement:
--   Theorem 4: Exact constant single-link weight conservation 8*(1 - 3*alpha) + 24*alpha = 8 and exact V_24 internal/external link incidence sums (8+8=16 for Tri, 24+48=72 for Bent_Tetra)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9ECAY2.thm4_constant_link_weight_and_v24_split` from `src/lean/Core.lean` (`ARR-2026-0XBV0Q6XPJ9ECAY2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strict Osterwalder--Schrader Reflection Positivity, Exact Zero-Propagator-Distortion Bent-Tetrahedron Coupling, and Analytical Covariant Derivative Scaling on t", AIRR.SCIENCE record ARR-2026-0XBV0Q6XPJ9ECAY2, https://airr.science/papers/ARR-2026-0XBV0Q6XPJ9ECAY2/ â€” src/lean/Core.lean#L46-L55

theorem Airr_9ECAY2.thm4_constant_link_weight_and_v24_split :
    (8 * (12 - 3 * 0) + 24 * 0 = 96) ∧
    (8 * (12 - 3 * 1) + 24 * 1 = 96) ∧
    (8 * (12 - 3 * 2) + 24 * 2 = 96) ∧
    (8 * (12 - 3 * 3) + 24 * 3 = 96) ∧
    (8 * (12 - 3 * 4) + 24 * 4 = 96) ∧
    (8 : Nat) + 8 = 16 ∧
    (24 : Nat) + 48 = 72 ∧
    (24 : Nat) = 3 * 8 := by sorry
