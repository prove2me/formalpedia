-- Prove2me | Theorems.hex_0b.hex_40.Thm_KPathInertiaSylvesterCore_thm3_even_k_sherman_morrison_mobius_universal
-- name    : KPathInertiaSylvesterCore.thm3_even_k_sherman_morrison_mobius_universal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:23:04.201121+00:00
-- url     : https://prove2.me/theorems/0b40ac5e-0861-5960-a5f2-0ac20fd7dd97
-- title:
--   Thm3 even k sherman morrison mobius universal: Theorem 3: Universal Sherman-Morrison and Mobius identities for even k (Theorem 3.1(b))
-- statement:
--   Theorem 3: Universal Sherman-Morrison and Mobius identities for even k (Theorem 3.1(b)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KPathInertiaSylvesterCore.thm3_even_k_sherman_morrison_mobius_universal` from `src/lean/KPathInertiaSylvesterCore.lean` (`ARR-2026-4774FZYGYV8RYR5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Inertia, Universal Graham-Pollak Thresholds, and Periodic Sylvester Block-Congruence Decomposition of k-Path Distance Matrices D(P_n^k)", AIRR.SCIENCE record ARR-2026-4774FZYGYV8RYR5C, https://airr.science/papers/ARR-2026-4774FZYGYV8RYR5C/ â€” src/lean/KPathInertiaSylvesterCore.lean#L183-L219

theorem KPathInertiaSylvesterCore.thm3_even_k_sherman_morrison_mobius_universal (k t : Nat) (hk : 2 ≤ k) :
    -- (a) Strictly positive Sherman-Morrison determinant numerator
    ((((t * k + 1) * (k + 1) : Nat) : Int) - ((t * k * k : Nat) : Int) = (((t + 1) * k + 1 : Nat) : Int)) ∧
    (0 < (t + 1) * k + 1) ∧
    -- (b) Cleared-denominator Mobius recurrence: 2*((t+1)k+1) + 2*t = 2*(t+1)*(k+1)
    (2 * ((t + 1) * k + 1) + 2 * t = 2 * (t + 1) * (k + 1)) ∧
    -- (c) Border-Schur rank-2 splitting: k^2 - 1 = (k - 1)*(k + 1)
    (((k * k : Nat) : Int) - 1 = (((k - 1) * (k + 1) : Nat) : Int)) := by sorry
