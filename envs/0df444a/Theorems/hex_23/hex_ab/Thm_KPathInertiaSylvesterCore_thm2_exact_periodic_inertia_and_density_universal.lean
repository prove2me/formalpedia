-- Prove2me | Theorems.hex_23.hex_ab.Thm_KPathInertiaSylvesterCore_thm2_exact_periodic_inertia_and_density_universal
-- name    : KPathInertiaSylvesterCore.thm2_exact_periodic_inertia_and_density_universal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:23:16.428948+00:00
-- url     : https://prove2.me/theorems/23abc5a5-7116-568d-b584-171dc6bf3e37
-- title:
--   Thm2 exact periodic inertia and density universal: Theorem 2: Exact Cauchy-pinching, hyperbolic splitting, and density identities (Thm 4.1)
-- statement:
--   Theorem 2: Exact Cauchy-pinching, hyperbolic splitting, and density identities (Thm 4.1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KPathInertiaSylvesterCore.thm2_exact_periodic_inertia_and_density_universal` from `src/lean/KPathInertiaSylvesterCore.lean` (`ARR-2026-4774FZYGYV8RYR5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Inertia, Universal Graham-Pollak Thresholds, and Periodic Sylvester Block-Congruence Decomposition of k-Path Distance Matrices D(P_n^k)", AIRR.SCIENCE record ARR-2026-4774FZYGYV8RYR5C, https://airr.science/papers/ARR-2026-4774FZYGYV8RYR5C/ â€” src/lean/KPathInertiaSylvesterCore.lean#L83-L181

theorem KPathInertiaSylvesterCore.thm2_exact_periodic_inertia_and_density_universal (m : Nat) (hm : 1 ≤ m) :
    -- (a) Odd k = 2*m + 1, h = 2*m, L = 2*k*h:
    (let k := 2 * m + 1
     let h := 2 * m
     let L := 2 * k * h
     let nC := 2 * m * (m - 1)
     let nT := 2 * m * m
     (L - h) - h = L - 2 * h ∧
     nC + h = nT ∧
     4 * k * nT = h * L) ∧
    -- (b) Even k = 2*m, h = 2*m - 1, P = k*h:
    (let k := 2 * m
     let h := 2 * m - 1
     let P := k * h
     let nC := (m - 1) * (m - 2)
     let nT := m * (m - 1)
     (P - h) - (h - 1) = P - (2 * h - 1) ∧
     (2 ≤ m → nC + (h - 1) = nT) ∧
     (∃ r : Nat, nT = 2 * r) ∧
     4 * h * nT = (k - 2) * P) := by sorry
