-- Prove2me | Theorems.hex_28.hex_df.Thm_KDistinctLB_lemma_3_21
-- name    : KDistinctLB.lemma_3_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:12.554952+00:00
-- url     : https://prove2.me/theorems/28df5334-f096-5634-9afd-7d8e9d4e9697
-- title:
--   Lemma 3.21 — commutator identity $\Upsilon^+_\mu O_{i,c}-O_{i,c}\Upsilon^+_\mu=O_{i,c}\Upsilon^{\partial i}_\mu-\Upsilon^{\partial i}_\mu O_{i,c}$
-- statement:
--   For a knowledge system $L^+$ on the types of a hidden computational problem, every type $\mu$, $i\in[n]$ and $c\in\mathbb Z_q$, the following identity holds between operators $\mathcal X\to\mathcal Y_\mu$:
--   $$\Upsilon^+_\mu O_{i,c}-O_{i,c}\Upsilon^+_\mu=O_{i,c}\Upsilon^{\partial i}_\mu-\Upsilon^{\partial i}_\mu O_{i,c}. \tag{3.44}$$
--
--   Differences from the source:
--   - generalization: inputs form a set Y ⊆ M × ℤ_q^n with a distribution p → inputs form a finite family indexed by a type I (type typ j, string str j, probability prob j); reason: a set Y is the case of an injective family; the relaxed basis |μ,z⟩ of Section 4.2 is such a family, and every statement holds for repeated inputs with the same proof
--   - generalization: p is a probability distribution with every p_μ > 0 → no hypothesis on p; reason: the identity holds for any real weights by the same computation
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 23, Lemma 3.21

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge

open Classical

namespace KDistinctLB

/-- **Lemma 3.21** (arXiv:2604.05133v2, p. 23, Eq. (3.44)). For a knowledge system `L⁺`, all
`μ ∈ M`, `i ∈ [n]` and `c ∈ ℤ_q`, as operators `X → Y_μ`:
`Υ⁺_μ O_{i,c} − O_{i,c} Υ⁺_μ = O_{i,c} Υ^{∂i}_μ − Υ^{∂i}_μ O_{i,c}`. -/
theorem lemma_3_21 {n q : ℕ} [NeZero q] {M I R : Type*} [Fintype M] [Fintype I]
    [Fintype R] (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n)))
    (hL : IsKnowledgeSystem L) (μ : M) (i : Fin n) (c : ZMod q) :
    P.knowOpT L μ * oracleX i c - P.oracleY i c * P.knowOpT L μ =
      P.oracleY i c * P.knowOpT (Ldel L i) μ - P.knowOpT (Ldel L i) μ * oracleX i c := by sorry

end KDistinctLB
