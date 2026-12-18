-- Prove2me | Theorems.hex_19.hex_7d.Thm_StatDiscrimInfo_proposition_1
-- name    : StatDiscrimInfo.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:01.953761+00:00
-- url     : https://prove2.me/theorems/197d3539-fe8b-5918-b3e8-1451f48737e2
-- title:
--   Proposition 1 — under (i)-(v), slightly more information narrows the pay gap (⋆)
-- statement:
--   **Proposition 1.** Fix a firm $A$ and two populations $I$, $J$ with skill distribution $p$, common signal structure $\langle S,\pi\rangle$ and perceptions $q_I\succsim_{LR}q_J$, and $\langle S',\pi'\rangle\succsim_G\langle S,\pi\rangle$. Assume (i) $A\subset\mathcal A_M$; (ii) $\langle S',\pi'\rangle$ is MLR; (iii) $q_I\succsim_{LR}p$; (iv) $p\succsim_{LR}q_J$; (v) $\langle S',\pi'\rangle$ is slightly more informative than $\langle S,\pi\rangle$ at both $q_I$ and $q_J$. Then (⋆): $W_A(p,q_I,\langle S',\pi'\rangle)-W_A(p,q_J,\langle S',\pi'\rangle)\le W_A(p,q_I,\langle S,\pi\rangle)-W_A(p,q_J,\langle S,\pi\rangle)$.
--
--   Differences from the source:
--   - encoding: skill types Θ: a finite subset of ℝ with |Θ| ⩾ 2 → a finite linearly ordered type Θ with [Nontrivial Θ]; reason: only the order of Θ enters any definition; every finite linear order is order-isomorphic to a finite subset of ℝ, and Nontrivial is |Θ| ⩾ 2
--   - encoding: MLR signal set S′ ⊂ ℝ → a finite type S′ with a linear order; reason: MLR uses only the order of the signals; every finite linear order is order-isomorphic to a finite subset of ℝ
--   - reading: (v) slightly more informative at both q_I and q_J → Definition 2 for given garbling kernels and surplus-maximizing selections â_I, â′_I at q_I and â_J, â′_J at q_J, all universally quantified; reason: Definition 2 depends on the kernel and the selections at each perception; the theorem holds for every admissible choice satisfying (v)
--   - generalization: one garbling kernel g for both perceptions → separate kernels g_I (at q_I) and g_J (at q_J), which may coincide; reason: the proof applies Theorem 1 at each perception separately; taking g_I = g_J = g recovers the source
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Proposition 1, pp. 21-22 (PDF 21-22); proof in Appendix C, p. 29

import Mathlib
import Definitions.hex_56.hex_4f.Def_StatDiscrimInfo_SlightlyMoreInformative
import Definitions.hex_99.hex_65.Def_StatDiscrimInfo_NarrowsGap
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder

namespace StatDiscrimInfo

/-- **Proposition 1** (arXiv:2508.20053v3, Proposition 1, pp. 21-22). Fix a firm `A`, two
populations `I`, `J` with skill distribution `p`, common signal structure `⟨S,π⟩` and perceptions
`q_I ≿_LR q_J`, and `⟨S',π'⟩ ≿_G ⟨S,π⟩`. Assume (i) `A ⊂ 𝒜_M`, (ii) `⟨S',π'⟩` is MLR,
(iii) `q_I ≿_LR p`, (iv) `p ≿_LR q_J`, (v) `⟨S',π'⟩` is slightly more informative than `⟨S,π⟩` at
both `q_I` and `q_J` (for garbling kernels `g_I`, `g_J` and surplus-maximizing selections
`â_I, â'_I` at `q_I` and `â_J, â'_J` at `q_J`). Then (⋆):
`W_A(p, q_I, ⟨S',π'⟩) − W_A(p, q_J, ⟨S',π'⟩) ⩽ W_A(p, q_I, ⟨S,π⟩) − W_A(p, q_J, ⟨S,π⟩)`. -/
theorem proposition_1 {Θ : Type*} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    {S S' : Type*} [Fintype S] [Fintype S'] [LinearOrder S']
    (A : Firm Θ) (p qI qJ : FullSupportDist Θ) (σ : SignalStructure Θ S)
    (σ' : SignalStructure Θ S') (hIJ : LRge qI qJ)
    (gI gJ : S → S' → ℝ) (hgI : IsGarbling σ' σ gI) (hgJ : IsGarbling σ' σ gJ)
    (âI âJ : S → Θ → ℝ) (âI' âJ' : S' → Θ → ℝ)
    (hâI : IsSelection A qI σ âI) (hâI' : IsSelection A qI σ' âI')
    (hâJ : IsSelection A qJ σ âJ) (hâJ' : IsSelection A qJ σ' âJ')
    (h1 : A.IsMonotone) (h2 : IsMLR σ') (h3 : LRge qI p) (h4 : LRge p qJ)
    (h5 : SlightlyMoreInformative gI âI âI' ∧ SlightlyMoreInformative gJ âJ âJ') :
    NarrowsGap A p qI qJ σ σ' := by sorry

end StatDiscrimInfo
