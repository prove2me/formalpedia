-- Prove2me | Theorems.hex_00.hex_2e.Thm_BoundInfo_eq_D_11
-- name    : BoundInfo.eq_D_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:36.53483+00:00
-- url     : https://prove2.me/theorems/002e2b67-d226-59da-8edd-5b0202909a81
-- title:
--   Eq. (D.11): $0\le S(X;Y\|Z)\le S(X;Y\|J)\le I(X;Y{\downarrow}J)\le I(X;Y\mid J)=0$
-- statement:
--   For the Table I source $(X,Y,Z)$ and the decoupler $J$: $0\le S(X;Y\|Z)\le S(X;Y\|J)\le I(X;Y{\downarrow}J)\le I(X;Y\mid J)=0$, so $S(X;Y\|Z)=0$ even with arbitrary interactive public discussion.
--
--   Differences from the source:
--   - encoding: S(X;Y‖Z): supremum of the achievable rates over all finite-round interactive authenticated public-discussion protocols with private randomness (Appendix A, p. 8) → secretKeyRate: ⨆ in EReal over sequences of KeyProtocol (Alice speaks in even rounds, Bob in odd ones, unused rounds allowed; messages in Fin M; private randomness in Fin a, Fin b with real-valued laws; keys in Fin K with K ≥ 1), with P(K_A ≠ K_B) → 0, log₂K − H(K_A) → 0, I(K_A; Zⁿ, F) → 0 and rate liminf (1/n) log₂ K; reason: every finite-round protocol with finite message alphabets has this form, and a randomized strategy is a mixture of finitely many deterministic ones; the EReal supremum and liminf are the true ones
--   - encoding: I(X;Y↓Z) = inf over channels Z → Z̄ of I(X;Y|Z̄) (Eq. (2), p. 2) → intrinsicInfo: ⨅ in EReal over channels κ : Z → Fin k → ℝ, every k ∈ ℕ; reason: every finite output alphabet is some Fin k up to relabelling; the EReal infimum is the true infimum
--   - encoding: X, Y ∈ {0,1}, Z ∈ {0,1,⊥} → Fin 2, Fin 2, Option (Fin 2) with none = ⊥; reason: relabelling of the alphabets
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (D.11) (zero secret-key rate), p. 11

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eq. (D.11), arXiv:2607.25838v2, p. 11: for the Table I source,
`0 ≤ S(X;Y‖Z) ≤ S(X;Y‖J) ≤ I(X;Y↓J) ≤ I(X;Y|J) = 0`, so the secret-key rate is zero even with
arbitrary interactive public discussion. -/
theorem eq_D_11 :
    0 ≤ secretKeyRate tableI ∧
    secretKeyRate tableI ≤ secretKeyRate sourceJ ∧
    secretKeyRate sourceJ ≤ intrinsicInfo sourceJ ∧
    intrinsicInfo sourceJ ≤ ((condMutualInfo sourceJ : ℝ) : EReal) ∧
    condMutualInfo sourceJ = 0 ∧
    secretKeyRate tableI = 0 := by sorry

end BoundInfo
