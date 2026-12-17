-- Prove2me | Theorems.hex_0a.hex_fd.Thm_KDistinctLB_eq_3_30
-- name    : KDistinctLB.eq_3_30
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:21.553825+00:00
-- url     : https://prove2.me/theorems/0afd689f-a762-51e7-a995-da6c9d796e7a
-- title:
--   Eq. (3.30) — $\Upsilon\psi_t$, $\Upsilon_\mu\psi_t$, $\Upsilon\psi'_t$, $\Upsilon_\mu\psi'_t$ are unit vectors
-- statement:
--   For a hidden computational problem whose input distribution $p$ is a probability distribution with every type probability $p_\mu>0$, for all types $\mu$ and all $t$:
--   $$\|\Upsilon\psi_t\|=\|\Upsilon_\mu\psi_t\|=\|\Upsilon\psi'_t\|=\|\Upsilon_\mu\psi'_t\|=1 .$$
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - generalization: inputs form a set Y ⊆ M × ℤ_q^n with a distribution p → inputs form a finite family indexed by a type I (type typ j, string str j, probability prob j); reason: a set Y is the case of an injective family; the relaxed basis |μ,z⟩ of Section 4.2 is such a family, and every statement holds for repeated inputs with the same proof
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 16, Equation (3.30)

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

open Classical

namespace KDistinctLB

/-- **Eq. (3.30)** (arXiv:2604.05133v2, p. 16). For a probability distribution on the inputs
in which every type has positive probability, for all `μ ∈ M` and all `t`:
`‖Υψ_t‖ = ‖Υ_μψ_t‖ = ‖Υψ'_t‖ = ‖Υ_μψ'_t‖ = 1`. -/
theorem eq_3_30 {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I]
    [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R)
    (hP : P.IsDistribution) (hpos : P.TypesPos) (A : QueryAlg n q W R) (μ : M) (t : ℕ) :
    ‖app (liftA P.Ups) (A.psi t)‖ = 1 ∧ ‖app (liftA (P.UpsT μ)) (A.psi t)‖ = 1 ∧
      ‖app (liftA P.Ups) (A.psi' t)‖ = 1 ∧ ‖app (liftA (P.UpsT μ)) (A.psi' t)‖ = 1 := by sorry

end KDistinctLB
