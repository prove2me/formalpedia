-- Prove2me | Theorems.hex_1a.hex_74.Thm_CKKSPrecision_FourierUnits_Aux_ell_eq
-- name    : CKKSPrecision.FourierUnits.Aux.ell_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:04:51.670607+00:00
-- url     : https://prove2.me/theorems/1a74d21b-a6b8-54b3-aa32-facdb7ebb485
-- title:
--   Slot logarithms of $u_0$
-- statement:
--   Let $r\ge2$ be a power of two, $m=4r$, $\zeta=\zeta_m$ the distinguished primitive root (embedded as $e^{2\pi i/m}$), $\sigma_j(\zeta)=\zeta^{5^j}$ and $u_0=\zeta^{-2}c_5=\zeta^{-2}(1-\zeta^5)/(1-\zeta)$. Then for every slot $0\le j<r$,
--
--   $$
--   \ell_j=\log_2|\sigma_j(u_0)|=\frac{\log\bigl|1-e^{2\pi i\,5^{j+1}/m}\bigr|-\log\bigl|1-e^{2\pi i\,5^{j}/m}\bigr|}{\log 2}.
--   $$
--
--   This is the observation of Section 4.2 of the source that "its numerator at slot $j$ equals its denominator at slot $j+1$": the factor $\zeta^{-2}$ has absolute value one, and $\sigma_j(1-\zeta^5)=1-e^{2\pi i 5^{j+1}/m}$.
--
--   **Formalization Note** The right side writes $e^{2\pi i a/m}$ as $\bigl(e^{2\pi i/m}\bigr)^a$; `ell r` is the mission's logarithmic vector of `initialUnit r` in the slot order `slots r`.
-- source:
--   Liang, Liu, Fang, Ding, A New Approach to Reducing Modulus Requirements in Homomorphic Computation: Precision Allocation in CKKS, STOC 2027 submission #148, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/148.pdf, Section 4.2, p. 8 (definition of u_0 and l_j)

import Definitions.hex_45.hex_3d.Def_CKKSPrecision_FourierUnits_fourier_construction

set_option autoImplicit false

namespace CKKSPrecision.FourierUnits.Aux

open CKKSPrecision.FourierUnits

theorem ell_eq (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (j : Fin (r : ℕ)) :
    ell r j =
      (Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) ^ (5 ^ (j.val + 1))‖ -
        Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) ^ (5 ^ j.val)‖) /
        Real.log 2 := by sorry

end CKKSPrecision.FourierUnits.Aux
