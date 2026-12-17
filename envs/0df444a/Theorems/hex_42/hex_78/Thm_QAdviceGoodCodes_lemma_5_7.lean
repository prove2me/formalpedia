-- Prove2me | Theorems.hex_42.hex_78.Thm_QAdviceGoodCodes_lemma_5_7
-- name    : QAdviceGoodCodes.lemma_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:18.253714+00:00
-- url     : https://prove2.me/theorems/427861e4-5698-5b98-99a5-8cf36d035c43
-- title:
--   Lemma 5.7 (p. 14): Fourier transform of the normalized indicator of a linear code
-- statement:
--   Let $C\subseteq\Sigma^n=(\mathbb F_q^s)^n$ be an $\mathbb F_q$-linear code ($s\ge1$) and $f:\Sigma^n\to\mathbb C$. Then $f(u)=1/\sqrt{|C|}$ for $u\in C$ and $0$ otherwise **if and only if** $\hat f(u)=1/\sqrt{|C^\perp|}$ for $u\in C^\perp$ and $0$ otherwise.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.09385v2, Lemma 5.7, p. 14

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Lemma 5.7 (Fourier transform of a linear code)** (arXiv:2602.09385v2, p. 14). For every
`F_q`-linear code `C ⊆ Σ^n = (F_q^s)^n` and every `f : Σ^n → ℂ`:
`f = 𝟙_C/√|C|` if and only if `f̂ = 𝟙_{C^⊥}/√|C^⊥|`. -/
theorem lemma_5_7 {F : Type} [Field F] [Fintype F] [DecidableEq F] {n s : ℕ} (hs : 1 ≤ s)
    (C : Submodule F (Word (Fin n) s F)) (f : Word (Fin n) s F → ℂ) :
    f = codeInd (C : Set (Word (Fin n) s F)) ↔
      fourier f = codeInd (dual (C : Set (Word (Fin n) s F))) := by sorry

end QAdviceGoodCodes
