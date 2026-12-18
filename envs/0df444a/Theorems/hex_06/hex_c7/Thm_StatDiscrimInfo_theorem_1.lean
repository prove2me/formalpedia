-- Prove2me | Theorems.hex_06.hex_c7.Thm_StatDiscrimInfo_theorem_1
-- name    : StatDiscrimInfo.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:46.333732+00:00
-- url     : https://prove2.me/theorems/06c73f1d-8e8d-529b-912a-047374e28a48
-- title:
--   Theorem 1 — decomposition of the change in average pay into perception-correcting and instrumental components, and their signs
-- statement:
--   **Theorem 1.** Fix a firm $A\subset\mathcal A$, a skill distribution $p$, a perception $q$ and signal structures $\langle S',\pi'\rangle\succsim_G\langle S,\pi\rangle$, with any garbling kernel $g$ and any surplus-maximizing selections $\hat a$, $\hat a'$. (a) $W_A(p,q,\langle S',\pi'\rangle)-W_A(p,q,\langle S,\pi\rangle)=C_A+I_A$. (b) $I_A\ge0$. Suppose in addition that $A\subset\mathcal A_M$ and $\langle S',\pi'\rangle$ is MLR. (c) If $p\succsim_{LR}q$ (under-perception), then $C_A\ge0$. (d) If $q\succsim_{LR}p$ (over-perception), then $C_A\le0$.
--
--   Differences from the source:
--   - encoding: skill types Θ: a finite subset of ℝ with |Θ| ⩾ 2 → a finite linearly ordered type Θ with [Nontrivial Θ]; reason: only the order of Θ enters any definition; every finite linear order is order-isomorphic to a finite subset of ℝ, and Nontrivial is |Θ| ⩾ 2
--   - encoding: in (c)-(d), the MLR signal set S′ ⊂ ℝ (S′ an arbitrary finite set in (a)-(b)) → (c)-(d) hold for every linear order on the finite type S′; (a)-(b) need no order; reason: MLR uses only the order; every finite linear order is order-isomorphic to a finite subset of ℝ
--   - reading: one fixed garbling kernel g and fixed selections â, â′ (footnotes 22-24: results valid whatever the selection) → g, â, â′ universally quantified with the garbling and argmax hypotheses; reason: footnotes 22-24 state that the results hold for every kernel and selection
--   - encoding: Definition 1 gives two equal expressions for C_A and for I_A → C_A by the first expression, I_A by the second; reason: both avoid µ_q(θ|s,s′), undefined where g(s|s′) = 0; the paper states the expressions are equal
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Theorem 1, p. 13 (PDF 13); proof in Appendix B, pp. 26-29

import Mathlib
import Definitions.hex_af.hex_2d.Def_StatDiscrimInfo_Decomposition
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder

namespace StatDiscrimInfo

/-- **Theorem 1** (arXiv:2508.20053v3, Theorem 1, p. 13). Fix a firm `A ⊂ 𝒜`, a skill distribution
`p`, a perception `q`, signal structures `⟨S',π'⟩ ≿_G ⟨S,π⟩`, any garbling kernel `g` from
`⟨S',π'⟩` to `⟨S,π⟩` and any surplus-maximizing selections `â` (at `⟨S,π⟩`) and `â'` (at `⟨S',π'⟩`).
(a) `W_A(p, q, ⟨S',π'⟩) − W_A(p, q, ⟨S,π⟩) = C_A + I_A`;
(b) `I_A ⩾ 0`;
and if moreover `A ⊂ 𝒜_M` and `⟨S',π'⟩` is MLR (for an order on `S'`, i.e. `S' ⊂ ℝ`):
(c) `p ≿_LR q` (under-perception) implies `C_A ⩾ 0`;
(d) `q ≿_LR p` (over-perception) implies `C_A ⩽ 0`. -/
theorem theorem_1 {Θ : Type*} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    {S S' : Type*} [Fintype S] [Fintype S']
    (A : Firm Θ) (p q : FullSupportDist Θ) (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S')
    (g : S → S' → ℝ) (hg : IsGarbling σ' σ g)
    (â : S → Θ → ℝ) (hâ : IsSelection A q σ â) (â' : S' → Θ → ℝ) (hâ' : IsSelection A q σ' â') :
    avgPay A p q σ' - avgPay A p q σ = percCorr p q σ' g â + instr p q σ' g â â' ∧
    0 ≤ instr p q σ' g â â' ∧
    ∀ [LinearOrder S'], A.IsMonotone → IsMLR σ' →
      (LRge p q → 0 ≤ percCorr p q σ' g â) ∧ (LRge q p → percCorr p q σ' g â ≤ 0) := by sorry

end StatDiscrimInfo
