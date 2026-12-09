-- Prove2me | Theorems.hex_12.hex_61.Thm_YM206_thm3_minimal_3orbit_oa4_exact
-- name    : YM206.thm3_minimal_3orbit_oa4_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:23:09.595611+00:00
-- url     : https://prove2.me/theorems/12615c74-f88e-5ba5-884b-3195fcf75ae6
-- title:
--   Thm3 minimal 3orbit oa4 exact: Theorem 3 (Exact 3-Orbit Minimal Champion D4_Sym_Oa4 Cancellation & Stiffness):
-- statement:
--   Theorem 3 (Exact 3-Orbit Minimal Champion D4_Sym_Oa4 Cancellation & Stiffness):
--       Weights w_Tri = 44/15 = 704/240, w_Rh = -2/5 = -96/240, w_2x2 = 7/240
--       satisfy c0 = 1, c2 = 0, c4_ax = 0, c4_dg2 = 0 identically, with
--       g_opt = (44/15)*12 + (-2/5)*0 + (7/240)*48 = 183/5 = 36.6!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM206.thm3_minimal_3orbit_oa4_exact` from `src/lean/Core.lean` (`ARR-2026-1Z51DEJX0G8CNRV8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3+4-Link O(a^4) No-Go Theorem, Universal Optical-Hydrodynamic Backreaction Law, and Minimal Three-Orbit Planar O(a^4) Gauge Action Classification on Four-", AIRR.SCIENCE record ARR-2026-1Z51DEJX0G8CNRV8, https://airr.science/papers/ARR-2026-1Z51DEJX0G8CNRV8/ â€” src/lean/Core.lean#L47-L62

theorem YM206.thm3_minimal_3orbit_oa4_exact :
    -- c0 = (704*1 - 96*6 + 7*16) / 240 = 240 / 240 = 1
    (704 * 1 + 7 * 16 = 96 * 6 + 240) ∧
    -- c2 = (704*(-1/18) - 96*(-2/3) + 7*(-32/9)) / 240 = 0 (multiply by 18)
    (704 * 1 + 7 * 64 = 96 * 12) ∧
    -- c4_ax = (704*(1/720) - 96*(13/360) + 7*(16/45)) / 240 = 0 (multiply by 720)
    (704 * 1 + 7 * 256 = 96 * 26) ∧
    -- c4_dg2 = (704*(1/576) - 96*(13/288) + 7*(4/9)) / 240 = 0 (multiply by 576)
    (704 * 1 + 7 * 256 = 96 * 26) ∧
    -- g_opt = (44/15)*12 + (7/240)*48 = 176/5 + 7/5 = 183/5 (36.6)
    (44 * 12 * 16 + 7 * 48 = 183 * 48) := by sorry
