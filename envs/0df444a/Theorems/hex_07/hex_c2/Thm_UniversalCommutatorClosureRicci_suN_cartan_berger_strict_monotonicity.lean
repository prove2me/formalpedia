-- Prove2me | Theorems.hex_07.hex_c2.Thm_UniversalCommutatorClosureRicci_suN_cartan_berger_strict_monotonicity
-- name    : UniversalCommutatorClosureRicci.suN_cartan_berger_strict_monotonicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:29:10.907599+00:00
-- url     : https://prove2.me/theorems/07c2b62a-7f0e-57bd-9c74-3a4801a0aea2
-- title:
--   Su N cartan berger strict monotonicity: Theorem 13 (Strict Monotonicity Identity for `kappa_-(N, lam)` for ALL `N >= 2, lam > 0`):
-- statement:
--   Theorem 13 (Strict Monotonicity Identity for `kappa_-(N, lam)` for ALL `N >= 2, lam > 0`):
--       Using the exact derivative `dP/dlam = 4*N*k^2 - (4*(N+2)*lam + 6*N^2)*k + (2*(N+2)^2*lam + 2*N*(N-1)*(N+2))`,
--       proves the homogeneous algebraic identity
--       `q^2 * (lam * dP/dlam(p/q) - P(p/q)) = (N+2)*lam^2*q*((N+2)*q - 2*p) + (N-1)*q*(2*N*p - (N^2-2*N+4)*q)`.
--       At any root `p/q = kappa_-(N, lam)` strictly inside `((N^2-2*N+4)/(2*N), (N+2)/2)` (`q > 0`),
--       both terms are strictly positive, proving `dP/dlam(kappa_-) > 0` and hence `d(kappa_-)/dlam > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UniversalCommutatorClosureRicci.suN_cartan_berger_strict_monotonicity` from `lean/UniversalCommutatorClosureRicci.lean` (`ARR-2026-66QFBXGVM58MPV18`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-2 Commutator-Closure Criterion for Complete Bakry-Emery Finiteness, Exact All-(N, lambda) su(N) Cartan-Berger Curvature, so(N) Three-Level Spec", AIRR.SCIENCE record ARR-2026-66QFBXGVM58MPV18, https://airr.science/papers/ARR-2026-66QFBXGVM58MPV18/ — lean/UniversalCommutatorClosureRicci.lean#L326-L354

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem UniversalCommutatorClosureRicci.suN_cartan_berger_strict_monotonicity (N lam p q : Int)
    (hN : 2 ≤ N) (hlam : 0 < lam) (hq : 0 < q)
    (hlo : (N * N - 2 * N + 4) * q < 2 * N * p)
    (hhi : 2 * p < (N + 2) * q) :
    let dP_hom := 4 * N * p * p - (4 * (N + 2) * lam + 6 * N * N) * p * q
                  + (2 * (N + 2) * (N + 2) * lam + 2 * N * (N - 1) * (N + 2)) * q * q
    (lam * dP_hom - suNCartanBergerHom N lam p q =
      (N + 2) * lam * lam * q * ((N + 2) * q - 2 * p)
      + (N - 1) * q * (2 * N * p - (N * N - 2 * N + 4) * q)) ∧
    (0 < lam * dP_hom - suNCartanBergerHom N lam p q) := by sorry
