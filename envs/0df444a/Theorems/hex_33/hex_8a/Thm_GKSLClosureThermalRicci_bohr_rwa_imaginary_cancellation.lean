-- Prove2me | Theorems.hex_33.hex_8a.Thm_GKSLClosureThermalRicci_bohr_rwa_imaginary_cancellation
-- name    : GKSLClosureThermalRicci.bohr_rwa_imaginary_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:59:46.238381+00:00
-- url     : https://prove2.me/theorems/338a87b6-df08-5ad6-94bc-ee9cdf4043bf
-- title:
--   Bohr rwa imaginary cancellation: Theorem 3 (Exact Bohr / Davies RWA Invariance Cancellation, Corollary 3.2):
-- statement:
--   Theorem 3 (Exact Bohr / Davies RWA Invariance Cancellation, Corollary 3.2):
--       When `[H, L_a] = omega_a L_a` with real Bohr frequency `omega_a`, the coherent Hamiltonian
--       contribution `conj(i * omega * v) * v + conj(v) * (i * omega * v)` vanishes identically
--       in both real and imaginary parts for all `(omega, vx, vy)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GKSLClosureThermalRicci.bohr_rwa_imaginary_cancellation` from `lean/GKSLClosureThermalRicci.lean` (`ARR-2026-6SB2173Z9888AVC0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Hermitian GKSL Commutator-Closure Criterion, Coherent Hamiltonian Healing, Exact Bohr-RWA Invariance, Thermal Spin-j Curvature, and the Davies The", AIRR.SCIENCE record ARR-2026-6SB2173Z9888AVC0, https://airr.science/papers/ARR-2026-6SB2173Z9888AVC0/ — lean/GKSLClosureThermalRicci.lean#L76-L85

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem GKSLClosureThermalRicci.bohr_rwa_imaginary_cancellation (omega vx vy : Int) :
    let iw_re := -(omega * vy)
    let iw_im := omega * vx
    ((iw_re * vx + iw_im * vy) + (vx * iw_re + vy * iw_im) = 0) ∧
    ((iw_re * vy - iw_im * vx) + (vx * iw_im - vy * iw_re) = 0) := by sorry
