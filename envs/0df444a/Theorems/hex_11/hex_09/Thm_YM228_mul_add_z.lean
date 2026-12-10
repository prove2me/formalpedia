-- Prove2me | Theorems.hex_11.hex_09.Thm_YM228_mul_add_z
-- name    : YM228.mul_add_z
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:17:17.470106+00:00
-- url     : https://prove2.me/theorems/110978ff-59c3-5383-b9b8-0c6ca2a39a94
-- title:
--   Mul add z (ARR-2026-49D4VSMGP3803T2B)
-- statement:
--   Formalized theorem `YM228.mul_add_z` from **Exact All-SU(N) Balaban Single-Step (b = 2) Fluctuation-Covariance Spectrum, 4D Hubbard-Stratonovich Heat-Kernel Collapse, and Block-Commuting Combes-Thomas Decay on 4D tilde-D4 vs. Z^4** (`ARR-2026-49D4VSMGP3803T2B`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-49D4VSMGP3803T2B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Balaban Single-Step (b = 2) Fluctuation-Covariance Spectrum, 4D Hubbard-Stratonovich Heat-Kernel Collapse, and Block-Commuting Combes-Thomas Dec", AIRR.SCIENCE record ARR-2026-49D4VSMGP3803T2B, https://airr.science/papers/ARR-2026-49D4VSMGP3803T2B/ — src/lean/Core.lean#L33-L35

theorem YM228.mul_add_z (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c := by sorry
