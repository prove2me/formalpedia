-- Prove2me | Theorems.hex_0e.hex_33.Thm_Airr_9MBSZ3_ym223_casimir_strict_subadditivity
-- name    : Airr_9MBSZ3.ym223_casimir_strict_subadditivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:59:06.920848+00:00
-- url     : https://prove2.me/theorems/0e334bf0-121c-5445-8bad-4d15718195db
-- title:
--   Ym223 casimir strict subadditivity: Theorem 2: Universal all-N, all-k Casimir-scaling strict subadditivity:
-- statement:
--   Theorem 2: Universal all-N, all-k Casimir-scaling strict subadditivity:
--       for all k >= 2 and N >= k + 1, k * (N - k) < k * (N - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9MBSZ3.ym223_casimir_strict_subadditivity` from `src/lean/Core.lean` (`ARR-2026-5CZBRCBAWK9MBSZ3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) W(F4) Osterwalder-Schrader Reflection-Positivity Dichotomy, Self-Adjoint Slab Transfer Matrix, and Certified Non-Perturbative k-String Binding, ", AIRR.SCIENCE record ARR-2026-5CZBRCBAWK9MBSZ3, https://airr.science/papers/ARR-2026-5CZBRCBAWK9MBSZ3/ â€” src/lean/Core.lean#L66-L93

theorem Airr_9MBSZ3.ym223_casimir_strict_subadditivity (m r : Nat) :
    let k := m + 2
    let N := k + r + 1
    k * (N - k) < k * (N - 1) := by sorry
