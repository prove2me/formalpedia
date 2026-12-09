-- Prove2me | Theorems.hex_25.hex_47.Thm_BoundInfo_theorem_I_2
-- name    : BoundInfo.theorem_I_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:06.997217+00:00
-- url     : https://prove2.me/theorems/254702f9-0e3c-5607-8096-930adb11c11e
-- title:
--   Theorem I.2: parity-coset filters distil key from the standard-basis family for every $3<\alpha\le5$
-- statement:
--   For every fixed $3<\alpha\le5$ there are finite $m\ge2$, $r\ge1$ and $c\in\{1,2\}$ for which the parity-coset filter (I.31) satisfies (I.34), $(S_c^{(m)}-T_c^{(m)})^2>S_{-c}^{(m)}S_0^{(m)}$; consequently the source (I.1) has a positive secret-key rate, $S(X;Y\|Z)>0$. Both conclusions are stated.
--
--   Differences from the source:
--   - reading: 'there are finite m, r for which the parity-coset filter in Eq. (I.31) satisfies Eq. (I.34)' → ∃ m ≥ 2, r ≥ 1, c ∈ {1, 2} with the criterion; reason: (I.29) fixes m ≥ 2 and (I.31) fixes c ∈ {1, 2}; the brief's declared reading
--   - encoding: S(X;Y‖Z): supremum of the achievable rates over all finite-round interactive authenticated public-discussion protocols with private randomness (Appendix A, p. 8) → secretKeyRate: ⨆ in EReal over sequences of KeyProtocol (Alice speaks in even rounds, Bob in odd ones, unused rounds allowed; messages in Fin M; private randomness in Fin a, Fin b with real-valued laws; keys in Fin K with K ≥ 1), with P(K_A ≠ K_B) → 0, log₂K − H(K_A) → 0, I(K_A; Zⁿ, F) → 0 and rate liminf (1/n) log₂ K; reason: every finite-round protocol with finite message alphabets has this form, and a randomized strategy is a mixture of finitely many deterministic ones; the EReal supremum and liminf are the true ones
--   - encoding: X, Y ∈ F₃, Eve's symbol ⊥ on the diagonal and (x, y) off it → ZMod 3 and Option (ZMod 3 × ZMod 3) with none = ⊥ (the diagonal symbols some (x, x) have probability zero); reason: relabelling; zero-probability symbols change no quantity
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Theorem I.2, p. 19

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Theorem I.2 (Distillability of the standard-basis family), arXiv:2607.25838v2, p. 19: for
every fixed `3 < α ≤ 5` there are finite `m ≥ 2`, `r ≥ 1` (and `c ∈ {1, 2}`) for which the
parity-coset filter (I.31) satisfies (I.34); consequently the source (I.1) has a positive
secret-key rate for every `3 < α ≤ 5`. -/
theorem theorem_I_2 (α : ℝ) (h₃ : 3 < α) (h₅ : α ≤ 5) :
    (∃ m r : ℕ, ∃ c : ZMod 3, 2 ≤ m ∧ 1 ≤ r ∧ (c = 1 ∨ c = 2) ∧ ParityCriterion α m r c) ∧
    0 < secretKeyRate (horSource α) := by sorry

end BoundInfo
