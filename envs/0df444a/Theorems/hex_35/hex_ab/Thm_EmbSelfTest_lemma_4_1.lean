-- Prove2me | Theorems.hex_35.hex_ab.Thm_EmbSelfTest_lemma_4_1
-- name    : EmbSelfTest.lemma_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:42.126+00:00
-- url     : https://prove2.me/theorems/35ab9b8b-c312-537c-9902-a5588c2c72d8
-- title:
--   Lemma 4.1 — consistency test: M^(0,F)_0 ψ = N^(0,tCHSH)_0 ψ
-- statement:
--   Let $S=(\psi\in H,M^{\tilde x}_a,N^{\tilde y}_b)$ be an optimal commuting operator strategy for $G_{emb}$ (any commuting POVM model whose expected score is $\omega_{qc}(G_{emb})$). Then $M^{(0,F)}_0\psi=N^{(0,tCHSH)}_0\psi$.
--
--   Differences from the source:
--   - encoding: ω_qc(G) = supremum of the expected score over commuting operator strategies; optimal = attaining ω_qc → qcValue G = sSup of score G S.corr over models S in universe u; S.IsOptimal G :⇔ score G S.corr = qcValue G; reason: same supremum; the set is nonempty and bounded for the games used
--   - encoding: answer 0 and questions (0, F), (0, tCHSH) → some 0 : Option (Fin 2); (0, Sub.F), (0, Sub.tCHSH); reason: relabelling
--   - encoding: Hilbert spaces of arbitrary dimension → Hilbert spaces (and presentations) in one fixed universe u; the statement is universe-polymorphic; reason: Lean needs a universe for the type of a Hilbert space; every universe contains spaces of every cardinality relevant to the statement
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Lemma 4.1, p. 17

import Mathlib
import Definitions.hex_f6.hex_c5.Def_EmbSelfTest_Models
import Definitions.hex_d2.hex_2a.Def_EmbSelfTest_EmbGame

namespace EmbSelfTest

universe u

/-- Lemma 4.1 (arXiv:2609.38083v2, p. 17). In every optimal commuting operator strategy
`S = (|ψ⟩ ∈ H, M^x̃_a, N^ỹ_b)` for `G_emb`, `M^(0,F)_0 |ψ⟩ = N^(0,tCHSH)_0 |ψ⟩`. -/
theorem lemma_4_1 (S : COModel.{u} EQ EQ Ans Ans) (hS : S.IsOptimal embGame) :
    S.M (0, Sub.F) (some 0) S.ψ = S.N (0, Sub.tCHSH) (some 0) S.ψ := by sorry

end EmbSelfTest
