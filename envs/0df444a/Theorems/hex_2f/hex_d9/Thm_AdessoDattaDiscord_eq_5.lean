-- Prove2me | Theorems.hex_2f.hex_d9.Thm_AdessoDattaDiscord_eq_5
-- name    : AdessoDattaDiscord.eq_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:09.109219+00:00
-- url     : https://prove2.me/theorems/2fd988c7-cbeb-5431-aed1-cd24846d8cc3
-- title:
--   Eq. (5) — partial-minimum-uncertainty states $A=D=a^2$, $C=(1-B)/2$, $B=b^2$ (corrected: second case of Eq. (4) iff $1<b$ and $b^2<2a^2-1$)
-- statement:
--   Let $1\le b\le 2a-1$.
--
--   1. The invariants $A=D=a^2$, $B=b^2$, $C=(1-B)/2$ belong to a physical standard-form CM.
--   2. Every physical two-mode CM with these invariants has $\nu_-=1$ (one normal mode is the vacuum).
--   3. Such a CM falls in the second case of Eq. (4), $(D-AB)^2>(1+B)C^2(A+D)$, if and only if $1<b$ and $b^2<2a^2-1$.
--
--   Differences from the source:
--   - encoding: two-mode Gaussian state / physical CM (A, B ≥ 1, ν± ≥ 1), σ_ij = Tr[ϱ{R̂_i, R̂_j}_+], R̂ = (x̂_A, p̂_A, x̂_B, p̂_B) → IsPhysical σ: σ real symmetric with σ + iΩ ≥ 0 (Ω = (0 1; −1 0)^{⊕2}), indices Fin 2 × Fin 2 in the same order, vacuum CM 𝟙; reason: the bona fide condition σ + iΩ ≥ 0 is equivalent to the paper's A, B ≥ 1, ν± ≥ 1 for two modes; every quantity depends on the CM only (displacements play no role); same instances
--   - correction: the Eq. (5) states (1 ≤ b ≤ 2a − 1) are 'an example' of the second case of Eq. (4), (D − AB)² > (1 + B)C²(A + D) → second case ↔ 1 < b ∧ b² < 2a² − 1 for every physical CM with these invariants; reason: false as printed: with these invariants (D − AB)² − (1 + B)C²(A + D) = a²(1 − b²)²(a² − (1 + b²)/2), which is ≤ 0 at b = 1 and for 2a² − 1 ≤ b² ≤ (2a − 1)² (non-empty for every a > 1); counterexample a = 2, b = 2.7 (c = 1.5634, d = −2.0116, physical, ν = (1, 2)) is in the first case, and the numerical infimum of det ε equals the first branch 1.0000, not the second (1.0024); (D − AB)² − (1 + B)C²(A + D) = −22.95 there; the corrected iff is the strongest true form and keeps the printed range of clauses (i), (ii). Excluded cases: none
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Eq. (5), p. 2

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix
import Definitions.hex_55.hex_d2.Def_AdessoDattaDiscord_GaussianDiscord

open Matrix

namespace AdessoDattaDiscord

/-- Eq. (5) (arXiv:1003.4979v2, p. 2; corrected: the second case of Eq. (4) holds iff
`1 < b` and `b² < 2a² − 1`). For `1 ≤ b ≤ 2a − 1`: (i) the invariants `A = D = a²`, `B = b²`,
`C = (1 − B)/2` belong to a physical standard-form CM; (ii) every physical CM with these invariants
has `ν₋ = 1`; (iii) it falls in the second case of Eq. (4),
`(D − AB)² > (1 + B)C²(A + D)`, exactly when `1 < b` and `b² < 2a² − 1`. -/
theorem eq_5 (a b : ℝ) (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * a - 1) :
    (∃ c d : ℝ, IsPhysical (std a b c d) ∧ invC (std a b c d) = (1 - b ^ 2) / 2 ∧
      invD (std a b c d) = a ^ 2) ∧
    ∀ σ : CM 2, IsPhysical σ → invA σ = a ^ 2 → invB σ = b ^ 2 →
      invC σ = (1 - invB σ) / 2 → invD σ = a ^ 2 →
      nuMinus σ = 1 ∧
      ((1 + invB σ) * invC σ ^ 2 * (invA σ + invD σ) < (invD σ - invA σ * invB σ) ^ 2 ↔
        1 < b ∧ b ^ 2 < 2 * a ^ 2 - 1) := by sorry

end AdessoDattaDiscord
