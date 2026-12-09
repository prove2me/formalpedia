-- Prove2me | Theorems.hex_36.hex_9d.Thm_BoundInfo_eq_J_12
-- name    : BoundInfo.eq_J_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:52.406483+00:00
-- url     : https://prove2.me/theorems/369d130b-1ad8-5deb-8038-90ff58747332
-- title:
--   Eq. (J.12): $\alpha$-adapted measurements of a purification of $\sigma_\alpha$ give bound information for every $2\le\alpha\le4$
-- statement:
--   For every $2\le\alpha\le4$, the outcome law of $(X,Y,Z)$ when Alice and Bob measure the POVMs (J.2) and Eve the $\alpha$-adapted POVM (J.3)-(J.4) on the canonical purification $|\Psi_\alpha\rangle$ (I.48) of $\sigma_\alpha$ satisfies $S(X;Y\|Z)=0<I(X;Y{\downarrow}Z)\le I_{\rm form}(X;Y\mid Z)$. This covers every bound-entangled member $3<\alpha\le4$ and every separable member $2\le\alpha\le3$. Eve is the classical outcome $Z$: no claim is made against an adversary keeping quantum side information (p. 22).
--
--   Differences from the source:
--   - reading: a main result of the abstract stated at (J.12) for the α-adapted law, with the caveat that it concerns the specified classical measurements → the three-part conclusion for adaptedLaw α, Eve = the classical outcome Z; reason: the brief's declared reading
--   - encoding: P(x, y, z) = Tr[(A_x ⊗ B_y ⊗ E_z)|Ψ_α⟩⟨Ψ_α|] → the real part of ⟨Ψ_α|(A_x ⊗ B_y ⊗ E_z)|Ψ_α⟩ (Kronecker products, flag index Fin 7 ordered Φ, 01, 12, 20, 10, 21, 02); reason: the trace of a rank-one projector product is this inner product, which is real here
--   - encoding: S(X;Y‖Z): supremum of the achievable rates over all finite-round interactive authenticated public-discussion protocols with private randomness (Appendix A, p. 8) → secretKeyRate: ⨆ in EReal over sequences of KeyProtocol (Alice speaks in even rounds, Bob in odd ones, unused rounds allowed; messages in Fin M; private randomness in Fin a, Fin b with real-valued laws; keys in Fin K with K ≥ 1), with P(K_A ≠ K_B) → 0, log₂K − H(K_A) → 0, I(K_A; Zⁿ, F) → 0 and rate liminf (1/n) log₂ K; reason: every finite-round protocol with finite message alphabets has this form, and a randomized strategy is a mixture of finitely many deterministic ones; the EReal supremum and liminf are the true ones
--   - encoding: I(X;Y↓Z) = inf over channels Z → Z̄ of I(X;Y|Z̄) (Eq. (2), p. 2) → intrinsicInfo: ⨅ in EReal over channels κ : Z → Fin k → ℝ, every k ∈ ℕ; reason: every finite output alphabet is some Fin k up to relabelling; the EReal infimum is the true infimum
--   - reading: I_form(X;Y|Z), described in words on p. 1 (minimal rate of pre-shared secret bits to generate (X, Y) by public discussion with a transcript simulable from Z), precise definition in Renner–Wolf [19] → formationCost: ⨅ in EReal of the rates R ≥ 0 such that for every ε > 0 and all N ≥ N₀ a protocol with ⌊RN⌋ shared uniform secret bits, private randomness and interactive public communication C outputs X'ᴺ, Y'ᴺ with (X'ᴺ, Y'ᴺ, C) within statistical distance ε of (Xᴺ, Yᴺ, W(Zᴺ)) for some channel W; reason: the paper gives only the verbal description and cites [19]; the brief declares this reading
--   - encoding: X, Y ∈ {0,1}, Z ∈ {0,1,⊥} → Fin 2, Fin 2, Option (Fin 2) with none = ⊥; reason: relabelling of the alphabets
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (J.12) (bound information from α-adapted measurements of σα), p. 22

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_f5.hex_a1.Def_BoundInfo_PauwelsFormationCost
import Definitions.hex_b9.hex_36.Def_BoundInfo_QuantumStates

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eq. (J.12), arXiv:2607.25838v2, p. 22 (bound information from α-adapted measurements of a
purification of `σ_α`): for every `2 ≤ α ≤ 4`, the outcome law `(X, Y, Z)` of Alice's and Bob's
POVMs (J.2) and Eve's α-adapted POVM (J.3)-(J.4) on the canonical purification `|Ψ_α⟩` (I.48)
satisfies `S(X;Y‖Z) = 0 < I(X;Y↓Z) ≤ I_form(X;Y|Z)`. Eve is the classical outcome `Z` (the paper:
"These statements concern the specified classical measurements of a purification"). This covers
the bound-entangled members `3 < α ≤ 4` and the separable members `2 ≤ α ≤ 3`. -/
theorem eq_J_12 (α : ℝ) (h₂ : 2 ≤ α) (h₄ : α ≤ 4) :
    secretKeyRate (adaptedLaw α) = 0 ∧ 0 < intrinsicInfo (adaptedLaw α) ∧
      intrinsicInfo (adaptedLaw α) ≤ formationCost (adaptedLaw α) := by sorry

end BoundInfo
