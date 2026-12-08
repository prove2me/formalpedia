-- Prove2me | Theorems.hex_19.hex_5b.Thm_BrandaoWitnessEnt_eq_54
-- name    : BrandaoWitnessEnt.eq_54
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:57:02.718183+00:00
-- url     : https://prove2.me/theorems/195b56ea-cbc7-553f-9437-9255c20a6dc3
-- title:
--   Eq. (54) (corrected: $n/(d-1)$ scaling for $n\le d-1$) — $E_{n:1}$ and $E^{PPT}_{n:1}$ of the isotropic states
-- statement:
--   Let $d\ge2$, $0\le p\le1$, $n\ge0$ real and $\rho_p=pP^++(1-p)I/d^2$ on $\mathbb C^d\otimes\mathbb C^d$. Then
--   * (i) for $n\le d-1$: $E_{n:1}(\rho_p)=\max\big\{0,\ \frac{n}{d-1}\big(dp+\frac{1-p}{d}-1\big)\big\}$;
--   * (ii) for $n\ge d-1$: $E_{n:1}(\rho_p)=\max\big\{0,\ dp+\frac{1-p}{d}-1\big\}$;
--   * (iii) $E^{PPT}_{n:1}(\rho_p)$ takes the same values.
--
--   At $n=d-1$, (i) and (ii) agree.
--
--   Differences from the source:
--   - correction: E_{n:1}(ρ_p) = (n + 1)p + (1 − p)(n + 1)/d² − 1 for n ≤ d − 1 → max{0, (n/(d − 1))(dp + (1 − p)/d − 1)} for n ≤ d − 1; reason: with the twirl-invariant witnesses W = aP⁺ + bI (Eq. (53)) the problem is a two-variable LP whose optimum is b = n/(d − 1), a = −db, giving (n/(d − 1))(dF − 1) with F = p + (1 − p)/d². The printed value (n + 1)F − 1 comes from the feasible but not optimal witness I − (n + 1)P⁺. Counterexample d = 3, n = 1, p = 1/2: true 1/3, printed 1/9 (SDP-confirmed at planning for d = 2, 3, 4). The printed branch agrees at n = d − 1. No case is excluded
--   - generalization: second branch for n ≥ d → second branch for n ≥ d − 1; reason: the value is the same for d − 1 ≤ n, so it covers the gap d − 1 < n < d that the printed branches leave open
--   - reading: the values of (54) without max → each value read with max{0, ·}; reason: E is defined in (7) with max{0, ·}; the printed expressions are negative for small p
--   - reading: "equation (57) is also valid to E^{PPT}_{n:1}" → clause (iii), the same values for E^{PPT}_{n:1}; reason: the paper's cross-references are shifted; the optimal witnesses b(I − dP⁺) = b(I − F)^{T_A} are decomposable
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Eq. (54), p. 10

import Mathlib
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite
import Definitions.hex_bf.hex_71.Def_BrandaoWitnessEnt_Teleportation

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Eq. (54)** (p. 10), corrected (`n/(d − 1)` scaling for `n ≤ d − 1`). For the isotropic state
`ρ_p = p P⁺ + (1 − p) I/d²` on `ℂ^d ⊗ ℂ^d` (`d ≥ 2`, `0 ≤ p ≤ 1`) and real `n ≥ 0`:
(i) `E_{n:1}(ρ_p) = max {0, (n/(d − 1))(dp + (1 − p)/d − 1)}` for `n ≤ d − 1`;
(ii) `E_{n:1}(ρ_p) = max {0, dp + (1 − p)/d − 1}` for `n ≥ d − 1`;
(iii) the same two values for `E^{PPT}_{n:1}(ρ_p)`. -/
theorem eq_54 (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℝ) (hn : 0 ≤ n) :
    (n ≤ d - 1 → bipEnm n 1 (isotropicP d p) =
      max 0 (n / (d - 1) * (d * p + (1 - p) / d - 1))) ∧
    ((d : ℝ) - 1 ≤ n → bipEnm n 1 (isotropicP d p) = max 0 (d * p + (1 - p) / d - 1)) ∧
    (n ≤ d - 1 → bipEPPTnm n 1 (isotropicP d p) =
      max 0 (n / (d - 1) * (d * p + (1 - p) / d - 1))) ∧
    ((d : ℝ) - 1 ≤ n →
      bipEPPTnm n 1 (isotropicP d p) = max 0 (d * p + (1 - p) / d - 1)) := by sorry

end BrandaoWitnessEnt
