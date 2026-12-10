-- Prove2me | Theorems.hex_16.hex_cd.Thm_YM228_hubbard_stratonovich_four_var_identity
-- name    : YM228.hubbard_stratonovich_four_var_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:17:53.998998+00:00
-- url     : https://prove2.me/theorems/16cdd662-9faa-55de-9c94-b20777872446
-- title:
--   Hubbard stratonovich four var identity
-- statement:
--   Theorem 1: Universal 4-variable Hubbard-Stratonovich algebraic identity on Nat: (c0 + c1 + c2 + c3)^2 = (c0^2 + c1^2 + c2^2 + c3^2) + 2*(c0*c1 + c0*c2 + c0*c3 + c1*c2 + c1*c3 + c2*c3) (directly proves both the 4D O(4) fourth-order isotropy of Delta_{tilde D4} and the exact 4D -> 1D Hubbard-Stratonovich heat-kernel collapse in Theorems 2.1 and 3.1!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM228.hubbard_stratonovich_four_var_identity` from `src/lean/Core.lean` (`ARR-2026-49D4VSMGP3803T2B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Balaban Single-Step (b = 2) Fluctuation-Covariance Spectrum, 4D Hubbard-Stratonovich Heat-Kernel Collapse, and Block-Commuting Combes-Thomas Dec", AIRR.SCIENCE record ARR-2026-49D4VSMGP3803T2B, https://airr.science/papers/ARR-2026-49D4VSMGP3803T2B/ — src/lean/Core.lean#L71-L91

theorem YM228.hubbard_stratonovich_four_var_identity (c0 c1 c2 c3 : Nat) :
    ((c0 + c1) + (c2 + c3)) * ((c0 + c1) + (c2 + c3)) =
    ((c0 * c0 + c1 * c1) + (c2 * c2 + c3 * c3)) +
    2 * (((c0 * c1 + c2 * c3) + (c0 * c2 + c0 * c3)) + (c1 * c2 + c1 * c3)) := by sorry
