-- Prove2me | Theorems.hex_01.hex_66.Thm_KDistinctLB_lemma_6_6
-- name    : KDistinctLB.lemma_6_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:46.461877+00:00
-- url     : https://prove2.me/theorems/01665e37-f490-579c-ae8c-5541d1384e52
-- title:
--   Lemma 6.6 — $\|\Psi^\partial_2\psi\|\le\sqrt{|M_1|/|M_2|}\,\|\Upsilon^+_1\psi\|$
-- statement:
--   Let $M_2$ and $M_1$ be the orbits of highlighted partitions $\mu_2$ and $\mu_1$ (uniformly distributed, relaxed setting), where $\mu_1$ is obtained from $\mu_2$ by splitting off one element of its highlighted block. Then for every $\psi\in\mathcal X\otimes\mathcal A$,
--   $$\|\Psi^\partial_2\psi\|\le\sqrt{\frac{|M_1|}{|M_2|}}\;\|\Upsilon^+_1\psi\| .$$
--
--   Differences from the source:
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 37, Lemma 6.6

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

namespace KDistinctLB

/-- **Lemma 6.6** (arXiv:2604.05133v2, p. 37). Let `M₂`, `M₁` be the orbits of highlighted
partitions `μ₂`, `μ₁`, where `μ₁` is obtained from `μ₂` by splitting off one element of its
highlighted block (uniform distributions). Then for every `ψ ∈ X ⊗ A`,
`‖Ψ^∂_2ψ‖ ≤ √(|M₁|/|M₂|) ‖Υ⁺_1ψ‖`. -/
theorem lemma_6_6 {n q : ℕ} [NeZero q] (μ₂ μ₁ : HPart n) (i : Fin n)
    (hhl : IsHighlighted μ₂) (hs : IsSplitOff μ₂ μ₁ i) {W : Type*} [Fintype W] [DecidableEq W]
    (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)) :
    ‖app ((hlUniform (q := q) (horbit μ₂)).psiDel (W := W) (hlKS (horbit μ₂))) ψ‖ ≤
      Real.sqrt ((horbit μ₁).card / (horbit μ₂).card) *
        ‖app (liftA ((hlUniform (q := q) (horbit μ₁)).knowOp (hlKS (horbit μ₁)))) ψ‖ := by sorry

end KDistinctLB
