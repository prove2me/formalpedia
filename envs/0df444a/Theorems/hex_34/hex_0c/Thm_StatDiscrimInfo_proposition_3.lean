-- Prove2me | Theorems.hex_34.hex_0c.Thm_StatDiscrimInfo_proposition_3
-- name    : StatDiscrimInfo.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:22.291532+00:00
-- url     : https://prove2.me/theorems/340c1b56-a8df-5e9a-8d20-a204eb21aeb4
-- title:
--   Proposition 3 (corrected: monotone firm or non-negative initial gap) — near-full information narrows the pay gap
-- statement:
--   **Proposition 3 (corrected: monotone firm or non-negative initial gap).** Fix a firm $A\subset\mathcal A$ and two populations $I$, $J$ with skill distribution $p$, common signal structure $\langle S,\pi\rangle$ and perceptions $q_I\succsim_{LR}q_J$. Assume that $A$ is monotone ($A\subset\mathcal A_M$) or, more generally, that the right-hand side of (⋆), $\eta:=W_A(p,q_I,\langle S,\pi\rangle)-W_A(p,q_J,\langle S,\pi\rangle)$, is non-negative (for a monotone firm $\eta\ge0$ by Lemma 1(a)). There is $\varepsilon\ge0$ such that every signal structure $\langle S',\pi'\rangle$ within $\varepsilon$ of full information satisfies (⋆); and $\varepsilon$ can be taken $>0$ unless $\eta=0$.
--
--   The paper states this for every firm $A\subset\mathcal A$ with no condition on $\eta$; that version is false exactly when $\eta<0$ (a fully informative $\langle S',\pi'\rangle$ is within $\varepsilon$ of full information for every $\varepsilon\ge0$ and gives left-hand side $0$). Counterexample: $\Theta=\{0,1\}$, $A=\{a\}$ with $a(\theta)=1-\theta$, $p(1)=1/2$, $q_I(1)=3/4$, $q_J(1)=1/4$, $\langle S,\pi\rangle$ uninformative: $\eta=q_I(0)-q_J(0)=-1/2$, while the fully informative structure gives left-hand side $0>-1/2$. The proof (Appendix E) derives $\eta\ge0$ from Lemma 1, which holds only for monotone firms; the rest of the proof uses only $\eta\ge0$.
--
--   Differences from the source:
--   - correction: any firm A ⊂ 𝒜, no condition on the initial gap → hypothesis A ⊂ 𝒜_M or η := W_A(p,q_I,⟨S,π⟩) − W_A(p,q_J,⟨S,π⟩) ⩾ 0; reason: the printed claim fails exactly when η < 0 (a fully informative ⟨S′,π′⟩ gives LHS 0 > η), e.g. Θ = {0,1}, A = {1 − θ}, p(1) = 1/2, q_I(1) = 3/4, q_J(1) = 1/4, ⟨S,π⟩ uninformative gives η = −1/2; the proof (Appendix E, p. 32) obtains η ⩾ 0 from Lemma 1 (monotone firms) and uses nothing else about A, so the hypothesis excludes only the false cases
--   - reading: “Furthermore, ε may be chosen to be strictly positive, except if the right-hand side of (⋆) is equal to zero” → one ε with (RHS of (⋆) ≠ 0 → 0 < ε); reason: the clause asserts positivity when RHS ≠ 0, not that ε must be 0 when RHS = 0 (the proof takes ε = 0 then but does not claim necessity; with q_I = q_J every ε works)
--   - encoding: skill types Θ: a finite subset of ℝ with |Θ| ⩾ 2 → a finite linearly ordered type Θ with [Nontrivial Θ]; reason: only the order of Θ enters any definition; every finite linear order is order-isomorphic to a finite subset of ℝ, and Nontrivial is |Θ| ⩾ 2
--   - encoding: any signal structure ⟨S′,π′⟩ (finite S′) → every finite signal type S′ in an arbitrary universe; reason: no restriction on S′; the finite signal set is a type
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Proposition 3, p. 24 (PDF 24); proof in Appendix E, p. 32

import Mathlib
import Definitions.hex_be.hex_03.Def_StatDiscrimInfo_WithinEps
import Definitions.hex_99.hex_65.Def_StatDiscrimInfo_NarrowsGap
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder

universe u v w

namespace StatDiscrimInfo

/-- **Proposition 3, corrected: monotone firm or non-negative initial gap** (arXiv:2508.20053v3,
Proposition 3, p. 24; proof in Appendix E, p. 32). Fix a firm `A` and two populations `I`, `J` with
skill distribution `p`, common signal structure `⟨S,π⟩` and perceptions `q_I ≿_LR q_J`, and assume
that `A` is monotone (`A ⊂ 𝒜_M`) or, more generally, that the right-hand side of (⋆),
`η := W_A(p, q_I, ⟨S,π⟩) − W_A(p, q_J, ⟨S,π⟩)`, is non-negative (for a monotone firm `η ⩾ 0` holds
by Lemma 1(a)). There is an `ε ⩾ 0` such that every signal structure `⟨S',π'⟩` within `ε` of full
information satisfies (⋆); moreover `ε > 0` can be chosen unless `η = 0`.

The printed statement allows any firm `A ⊂ 𝒜` and is false exactly when `η < 0`, which needs a
non-monotone firm: with `Θ = {0,1}`, `A = {a}`, `a(θ) = 1 − θ`, `p(1) = 1/2`, `q_I(1) = 3/4`,
`q_J(1) = 1/4` and `⟨S,π⟩` uninformative, `η = −1/2`, while a fully informative `⟨S',π'⟩` (within
`ε` of full information for every `ε ⩾ 0`) gives left-hand side `0`. -/
theorem proposition_3 {Θ : Type u} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    {S : Type v} [Fintype S]
    (A : Firm Θ) (p qI qJ : FullSupportDist Θ) (σ : SignalStructure Θ S)
    (hIJ : LRge qI qJ)
    (hA : A.IsMonotone ∨ 0 ≤ avgPay A p qI σ - avgPay A p qJ σ) :
    ∃ ε : ℝ, 0 ≤ ε ∧
      (∀ (S' : Type w) [Fintype S'] (σ' : SignalStructure Θ S'),
        WithinEps ε σ' → NarrowsGap A p qI qJ σ σ') ∧
      (avgPay A p qI σ - avgPay A p qJ σ ≠ 0 → 0 < ε) := by sorry

end StatDiscrimInfo
