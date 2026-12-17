-- Prove2me | Theorems.hex_09.hex_d7.Thm_KDistinctLB_proposition_3_19
-- name    : KDistinctLB.proposition_3_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:57.966081+00:00
-- url     : https://prove2.me/theorems/09d7b09c-404a-5da0-b386-e46ac7db0e29
-- title:
--   Proposition 3.19 — initial knowledge is zero; unitaries on $\mathcal A$ preserve $\|\Upsilon^{\triangle}\psi\|$
-- statement:
--   For a hidden computational problem:
--
--   1. (a) for every knowledge system $L^+$ the initial knowledge vanishes, $\|\Upsilon^+\psi_0\|=0$;
--   2. (b) for every unitary $U$ on $\mathcal A$, every $\psi\in\mathcal X\otimes\mathcal A$ and every pseudo-knowledge operator $\Upsilon^\triangle$, $\|\Upsilon^\triangle U\psi\|=\|\Upsilon^\triangle\psi\|$.
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - generalization: inputs form a set Y ⊆ M × ℤ_q^n with a distribution p → inputs form a finite family indexed by a type I (type typ j, string str j, probability prob j); reason: a set Y is the case of an injective family; the relaxed basis |μ,z⟩ of Section 4.2 is such a family, and every statement holds for repeated inputs with the same proof
--   - generalization: p is a probability distribution with every p_μ > 0 → no hypothesis on p; reason: the identity holds for any real weights by the same computation
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 23, Proposition 3.19

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge

open Classical

namespace KDistinctLB

/-- **Proposition 3.19** (arXiv:2604.05133v2, p. 23). (a) The initial knowledge `‖Υ⁺ψ₀‖` is zero.
(b) For any unitary `U` on `A`, any `ψ ∈ X ⊗ A` and any pseudo-knowledge operator `Υ^△`,
`‖Υ^△Uψ‖ = ‖Υ^△ψ‖`. -/
theorem proposition_3_19 {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M]
    [Fintype I] [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R) :
    (∀ (L : M → Set (Finset (Fin n))), IsKnowledgeSystem L → ∀ A : QueryAlg n q W R,
      ‖app (liftA (P.knowOp L)) (A.psi 0)‖ = 0) ∧
    (∀ (L : M → Set (Finset (Fin n))) (U : Matrix.unitaryGroup (Reg n q W) ℂ)
      (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)),
      ‖app (liftA (P.knowOp L)) (app (onA (U : Matrix (Reg n q W) (Reg n q W) ℂ)) ψ)‖ =
        ‖app (liftA (P.knowOp L)) ψ‖) := by sorry

end KDistinctLB
