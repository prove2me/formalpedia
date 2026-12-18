-- Prove2me | Theorems.hex_42.hex_90.Thm_UncloneableBit_lemma_13
-- name    : UncloneableBit.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:19.362288+00:00
-- url     : https://prove2.me/theorems/42905fa4-c26c-59bf-8a5e-cad2412e6c72
-- title:
--   Lemma 13: the $U^{\otimes n}\otimes\overline U^{\otimes n}$-invariant vectors are spanned by $\bigotimes_i|\phi^+\rangle_{i,n+\sigma(i)}$, $\sigma\in S_n$
-- statement:
--   For every $d\ge1$ and $n\in\mathbb N$, the subspace of $(\mathbb C^d)^{\otimes2n}$ of vectors $v$ with $(U^{\otimes n}\otimes\overline U^{\otimes n})v=v$ for all $U\in\mathcal U(d)$ equals the span of the vectors $\bigotimes_{i=1}^n|\phi^+\rangle_{i,n+\sigma(i)}$, $\sigma\in S_n$.
--
--   Differences from the source:
--   - encoding: (ℂ^d)^{⊗2n} and ⊗_i |ϕ+⟩_{i,n+σ(i)} → functions on (Fin n → Fin d) × (Fin n → Fin d) and the vector with components ∏_i ϕ⁺(x_i, y_{σ(i)}); reason: the first n factors carry U, the last n carry Ū; factor i is paired with factor n + σ(i)
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Lemma 13, p. 13

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

namespace UncloneableBit

/-- Lemma 13, arXiv:2603.08916v2, p. 13: the space of vectors of `(ℂ^d)^{⊗2n}` invariant under the
representation `U ↦ U^{⊗n} ⊗ Ū^{⊗n}` of `U(d)` is spanned by the states
`⊗_{i=1}^n |ϕ⁺⟩_{i, n+σ(i)}`, `σ ∈ S_n` (equality of subspaces). -/
theorem lemma_13 (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    {v : (Fin n → Fin d) × (Fin n → Fin d) → ℂ |
        ∀ U : Matrix.unitaryGroup (Fin d) ℂ, tensorRepMat n n (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ v = v} =
      (Submodule.span ℂ (Set.range (pairedPhiPlus (Fin d) n)) :
        Set ((Fin n → Fin d) × (Fin n → Fin d) → ℂ)) := by sorry

end UncloneableBit
