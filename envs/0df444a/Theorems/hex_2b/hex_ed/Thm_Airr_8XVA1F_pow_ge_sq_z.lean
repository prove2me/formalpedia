-- Prove2me | Theorems.hex_2b.hex_ed.Thm_Airr_8XVA1F_pow_ge_sq_z
-- name    : Airr_8XVA1F.pow_ge_sq_z
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:39:52.806336+00:00
-- url     : https://prove2.me/theorems/2bedbf7c-aa37-59a3-9441-3c63552d2922
-- title:
--   Pow ge sq z (ARR-2026-2AEFVB7NTX8XVA1F)
-- statement:
--   Formalized theorem `Airr_8XVA1F.pow_ge_sq_z` from **Exact All-SU(N) 't Hooft Magnetic-Vortex Free Energy, Electric-Magnetic Z_N Fourier Duality via Transfer-Matrix Positivity, Exact Tomboulis-Yaffe Confinement Transfer, and Four-Dimensional D4 vs. Z4 Vortex-Condensation Envelopes** (`ARR-2026-2AEFVB7NTX8XVA1F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-2AEFVB7NTX8XVA1F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) 't Hooft Magnetic-Vortex Free Energy, Electric-Magnetic Z_N Fourier Duality via Transfer-Matrix Positivity, Exact Tomboulis-Yaffe Confinement Tr", AIRR.SCIENCE record ARR-2026-2AEFVB7NTX8XVA1F, https://airr.science/papers/ARR-2026-2AEFVB7NTX8XVA1F/ â€” src/lean/Core.lean#L67-L85

theorem Airr_8XVA1F.pow_ge_sq_z (d : Nat) : ∀ m : Nat, 1 ≤ d → d * d ≤ d ^ (m + 2) := by sorry
