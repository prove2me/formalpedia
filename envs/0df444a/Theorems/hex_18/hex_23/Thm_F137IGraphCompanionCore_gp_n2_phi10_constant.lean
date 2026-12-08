-- Prove2me | Theorems.hex_18.hex_23.Thm_F137IGraphCompanionCore_gp_n2_phi10_constant
-- name    : F137IGraphCompanionCore.gp_n2_phi10_constant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T15:07:59.064788+00:00
-- url     : https://prove2.me/theorems/18235ea8-2b59-5d33-b414-850e90428242
-- title:
--   Gp n2 phi10 constant
-- statement:
--   9. Universal cubic-to-Phi_10 algebraic difference identity (implies z^2 - z - 7 = -6 whenever z^2 - z - 1 = 0 in any ring).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F137IGraphCompanionCore.gp_n2_phi10_constant` from `src/lean/IGraphCompanionSNFCore.lean` (`ARR-2026-3N4154DY2F94CB1Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Generalized Petersen Graphs and Arbitrary I-Graphs Across A, L, and Q: Unit-Spoke Companion Collapse, Exact 2-Adic Bipartite Swit", AIRR.SCIENCE record ARR-2026-3N4154DY2F94CB1Q, https://airr.science/papers/ARR-2026-3N4154DY2F94CB1Q/ â€” src/lean/IGraphCompanionSNFCore.lean#L53-L54

theorem F137IGraphCompanionCore.gp_n2_phi10_constant (z : Int) :
    (z * z - z - 7) - (z * z - z - 1) = -6 := by sorry
