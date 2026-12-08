-- Prove2me | Theorems.hex_2b.hex_96.Thm_WellCondMPF_eq_9
-- name    : WellCondMPF.eq_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:48.306017+00:00
-- url     : https://prove2.me/theorems/2b969895-6b59-5668-aeea-cddd8f9d3bb0
-- title:
--   Eq. (9) (Chebyshev coefficients $a''_j=\frac{(-1)^{j+1}}{m}\cot\frac{\pi(2j-1)}{4m}$)
-- statement:
--   For every $m\ge1$, the Eq. (5) coefficients of the Chebyshev exponents $k''_q=1/\sin(\pi(2q-1)/(4m))$, $q\in[m]$, are
--
--   $$a''^{(m)}_j=\frac{(-1)^{j+1}}{m}\cot\Big(\frac{\pi(2j-1)}{4m}\Big),\qquad j\in[m].$$
--
--   Differences from the source:
--   - encoding: one-based j ∈ [m] and the sign (−1)^{j+1} → j : Fin m standing for the paper's j + 1, sign (−1)^{j+2}; reason: same index set and signs
-- source:
--   Low, Kliuchnikov, Wiebe, Well-conditioned multiproduct Hamiltonian simulation, arXiv:1907.11679v2, Eq. (9), p. 3

import Mathlib
import Definitions.hex_18.hex_00.Def_WellCondMPF_Multiproduct
import Definitions.hex_25.hex_eb.Def_WellCondMPF_Chebyshev

set_option autoImplicit false

namespace WellCondMPF

/-- **Eq. (9)** (arXiv:1907.11679v2, Eq. (9), p. 3). For every `m ≥ 1`, the Eq. (5) coefficients
of the Chebyshev exponents `k″_q = 1/sin(π(2q−1)/(4m))`, `q ∈ [m]`, are
`a″_j = ((−1)^{j+1}/m) cot(π(2j−1)/(4m))`, `j ∈ [m]`. The index `j : Fin m` is the paper's
`j + 1`. -/
theorem eq_9 (m : ℕ) (hm : 1 ≤ m) (j : Fin m) :
    eq5Coef (chebK m) j =
      (-1 : ℝ) ^ ((j : ℕ) + 2) / (m : ℝ) *
        Real.cot (Real.pi * (2 * ((j : ℕ) + 1 : ℝ) - 1) / (4 * (m : ℝ))) := by sorry

end WellCondMPF
