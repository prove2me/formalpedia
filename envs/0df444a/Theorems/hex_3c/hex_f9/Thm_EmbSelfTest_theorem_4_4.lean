-- Prove2me | Theorems.hex_3c.hex_f9.Thm_EmbSelfTest_theorem_4_4
-- name    : EmbSelfTest.theorem_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:47:26.200781+00:00
-- url     : https://prove2.me/theorems/3cf9c635-f66a-54d2-a5d8-c01689aa7b3e
-- title:
--   Theorem 4.4 — G_emb self-tests a correlation in C_qa(4,4,3,3) \ C_qs(4,4,3,3)
-- statement:
--   The generalized nonlocal game $G_{emb}$ (Definition 3.8; $|X|=|Y|=4$, $|A|=|B|=3$) has a unique optimal commuting operator correlation $\hat p$: some commuting operator strategy has expected score $\omega_{qc}(G_{emb})$, and every such strategy has correlation $\hat p$. This correlation is a commuting operator self-test (a unique state on $\mathcal A^{(4,3)}_{POVM}\otimes_{\max}\mathcal A^{(4,3)}_{POVM}$ realizes it) and
--   $$\hat p\in C_{qa}(4,4,3,3)\setminus C_{qs}(4,4,3,3):$$
--   it is a limit of finite-dimensional tensor-product correlations but is realized by no tensor-product model $H_A\otimes H_B$, even with infinite-dimensional $H_A$, $H_B$.
--
--   Differences from the source:
--   - reading: 'has a unique optimal commuting operator correlation p̂' → there is a commuting operator strategy with score ω_qc(G_emb) and correlation p̂, and every strategy with score ω_qc(G_emb) has correlation p̂; reason: existence of an optimum is part of "has"; the proof of Proposition 3.9 shows the value, and Theorem 4.4 asserts its attainment
--   - encoding: C_qs(4,4,3,3) with the Hilbert-space tensor product H_A ⊗ H_B → Cqs.{u}: a Hilbert space H with τ : H_A × H_B → H bilinear, ⟨u ⊗ v, u' ⊗ v'⟩ = ⟨u,u'⟩⟨v,v'⟩, dense span, and M ⊗ 1, 1 ⊗ N determined on elementary tensors; reason: Mathlib has no completed Hilbert tensor product; the characterization determines H_A ⊗ H_B up to unitary
--   - encoding: C_q(4,4,3,3) and its closure C_qa → finite-dimensional models on Fin dA × Fin dB with Kronecker products; closure in A → B → X → Y → ℝ; reason: canonical identifications
--   - encoding: |X| = |Y| = 4, |A| = |B| = 3 → X = Y = Fin 2 × Sub, A = B = Option (Fin 2); reason: the concrete sets of Definition 3.8
--   - encoding: ω_qc(G) = supremum of the expected score over commuting operator strategies; optimal = attaining ω_qc → qcValue G = sSup of score G S.corr over models S in universe u; S.IsOptimal G :⇔ score G S.corr = qcValue G; reason: same supremum; the set is nonempty and bounded for the games used
--   - encoding: the universal C*-algebra A_POVM^(X,A) ⊗max A_POVM^(Y,B) with generators m^x_a ⊗ 1, 1 ⊗ n^y_b → any unital C*-algebra (C, m, n) with the universal property IsPOVMMaxTensor (commuting POVM families, universal for commuting POVM pairs in unital C*-algebras of the same universe); m^x_a ⊗ n^y_b = m^x_a n^y_b; reason: Mathlib has no universal C*-algebras or maximal tensor products; any two presentations are canonically isomorphic, so no instance changes
--   - encoding: Hilbert spaces of arbitrary dimension → Hilbert spaces (and presentations) in one fixed universe u; the statement is universe-polymorphic; reason: Lean needs a universe for the type of a Hilbert space; every universe contains spaces of every cardinality relevant to the statement
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Theorem 4.4, p. 20

import Mathlib
import Definitions.hex_f9.hex_8e.Def_EmbSelfTest_POVMAlg
import Definitions.hex_14.hex_83.Def_EmbSelfTest_Correlations
import Definitions.hex_d2.hex_2a.Def_EmbSelfTest_EmbGame

namespace EmbSelfTest

universe u

/-- Theorem 4.4 (arXiv:2609.38083v2, p. 20). The generalized nonlocal game `G_emb` has a unique
optimal commuting operator correlation `p̂` (some commuting operator strategy attains `ω_qc`, and
every optimal strategy has correlation `p̂`). This correlation is a commuting operator self-test
and belongs to `C_qa(4, 4, 3, 3) \ C_qs(4, 4, 3, 3)`. -/
theorem theorem_4_4 :
    ∃ phat : Correlation EQ EQ Ans Ans,
      ((∃ S : COModel.{u} EQ EQ Ans Ans, S.IsOptimal embGame ∧ S.corr = phat) ∧
        ∀ S : COModel.{u} EQ EQ Ans Ans, S.IsOptimal embGame → S.corr = phat) ∧
      IsCOSelfTest.{u} phat ∧
      phat ∈ Cqa EQ EQ Ans Ans ∧
      phat ∉ Cqs.{u} EQ EQ Ans Ans := by sorry

end EmbSelfTest
