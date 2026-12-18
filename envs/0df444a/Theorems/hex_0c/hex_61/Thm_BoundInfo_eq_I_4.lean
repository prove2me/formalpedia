-- Prove2me | Theorems.hex_0c.hex_61.Thm_BoundInfo_eq_I_4
-- name    : BoundInfo.eq_I_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:57.258002+00:00
-- url     : https://prove2.me/theorems/0c616327-4521-5b89-a3c4-730fafc23636
-- title:
--   Eq. (I.4): for $2\le\alpha\le3$, $I_{\rm form}=I{\downarrow}=S=0$ via the degradation (I.3)
-- statement:
--   For every $2\le\alpha\le3$: the degradation of Sec. I.2 (send $\perp$ to $\star$; send the fraction $2/w(y-x)$ of each off-diagonal symbol $(x,y)$ to $\star$ and keep the rest) is a channel; its $\star$ slice is $\frac2{21}$ times the all-ones matrix (I.3); it makes $X\perp\!\!\!\perp Y\mid\bar Z$; and the Table II source has $I_{\rm form}(X;Y\mid Z)=I(X;Y{\downarrow}Z)=S(X;Y\|Z)=0$.
--
--   Differences from the source:
--   - encoding: ⋆ slice 2·(all-ones) after omitting the normalization 1/21 (I.3) → every ⋆ entry equals 2/21; reason: the same slice with the normalization kept
--   - encoding: S(X;Y‖Z): supremum of the achievable rates over all finite-round interactive authenticated public-discussion protocols with private randomness (Appendix A, p. 8) → secretKeyRate: ⨆ in EReal over sequences of KeyProtocol (Alice speaks in even rounds, Bob in odd ones, unused rounds allowed; messages in Fin M; private randomness in Fin a, Fin b with real-valued laws; keys in Fin K with K ≥ 1), with P(K_A ≠ K_B) → 0, log₂K − H(K_A) → 0, I(K_A; Zⁿ, F) → 0 and rate liminf (1/n) log₂ K; reason: every finite-round protocol with finite message alphabets has this form, and a randomized strategy is a mixture of finitely many deterministic ones; the EReal supremum and liminf are the true ones
--   - encoding: I(X;Y↓Z) = inf over channels Z → Z̄ of I(X;Y|Z̄) (Eq. (2), p. 2) → intrinsicInfo: ⨅ in EReal over channels κ : Z → Fin k → ℝ, every k ∈ ℕ; reason: every finite output alphabet is some Fin k up to relabelling; the EReal infimum is the true infimum
--   - reading: I_form(X;Y|Z), described in words on p. 1 (minimal rate of pre-shared secret bits to generate (X, Y) by public discussion with a transcript simulable from Z), precise definition in Renner–Wolf [19] → formationCost: ⨅ in EReal of the rates R ≥ 0 such that for every ε > 0 and all N ≥ N₀ a protocol with ⌊RN⌋ shared uniform secret bits, private randomness and interactive public communication C outputs X'ᴺ, Y'ᴺ with (X'ᴺ, Y'ᴺ, C) within statistical distance ε of (Xᴺ, Yᴺ, W(Zᴺ)) for some channel W; reason: the paper gives only the verbal description and cites [19]; the brief declares this reading
--   - encoding: X, Y ∈ F₃, Eve's symbol ⊥ on the diagonal and (x, y) off it → ZMod 3 and Option (ZMod 3 × ZMod 3) with none = ⊥ (the diagonal symbols some (x, x) have probability zero); reason: relabelling; zero-probability symbols change no quantity
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (I.4) (zero cost for 2 ≤ α ≤ 3), p. 15

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_f5.hex_a1.Def_BoundInfo_PauwelsFormationCost
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eq. (I.4) with (I.3), arXiv:2607.25838v2, pp. 15-16: for `2 ≤ α ≤ 3` the degradation of
Sec. I.2 (diagonal symbol to `⋆`; the fraction `2/α`, resp. `2/β`, of each off-diagonal symbol of
weight `α`, resp. `β`, to `⋆`; remainders kept) is a channel whose `⋆` slice is `(2/21)` times the
all-ones matrix and which makes `X ⊥⊥ Y | Z̄`; and
`I_form(X;Y|Z) = I(X;Y↓Z) = S(X;Y‖Z) = 0`. -/
theorem eq_I_4 (α : ℝ) (h₂ : 2 ≤ α) (h₃ : α ≤ 3) :
    IsChannel (starDegradation α) ∧
    (∀ x y : ZMod 3, degrade (horSource α) (starDegradation α) (x, y, none) = 2 / 21) ∧
    CondIndep (degrade (horSource α) (starDegradation α)) ∧
    formationCost (horSource α) = 0 ∧ intrinsicInfo (horSource α) = 0 ∧
    secretKeyRate (horSource α) = 0 := by sorry

end BoundInfo
