-- Prove2me | solution 1 for SingularityLab.MatrixODE.trace_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:29:46.951599+00:00
-- url     : https://prove2.me/submissions/e2bc2861-e9e1-42bd-a60f-d6fd336fca35

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {d : ℕ}













variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}















/-- **Shear decomposition** `tr(B²) = θ²/d + ‖Σ‖²_F` for symmetric `B`. -/
private theorem __p2m_sourceProof_d84626da92a1dfe0 (hd : (d : ℝ) ≠ 0) {A₀ P₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB : (expTensor A₀ P₀)ᵀ = expTensor A₀ P₀) :
    (expTensor A₀ P₀ * expTensor A₀ P₀).trace =
      theta A₀ P₀ ^ 2 / d + frobSq (shear A₀ P₀) := by
  set B := expTensor A₀ P₀ with hBdef
  set θ := theta A₀ P₀ with hθ
  have hθ' : θ = ∑ i, B i i := rfl
  have hsymm : ∀ i j, B j i = B i j := fun i j => by
    have := congrFun (congrFun hB i) j
    simpa [Matrix.transpose_apply] using this
  have hl : (B * B).trace = ∑ i, ∑ j, B i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm i j]; ring
  have hr : frobSq (shear A₀ P₀) = ∑ i, ∑ j, B i j ^ 2 - θ ^ 2 / d := by
    simp only [frobSq, shear, ← hBdef, ← hθ, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have : ∀ i j : Fin d, (B i j - θ / d * (if i = j then 1 else 0)) ^ 2 =
        B i j ^ 2 - 2 * (θ / d) * (if i = j then B i j else 0) +
          (θ / d) ^ 2 * (if i = j then 1 else 0) := by
      intro i j; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hθ']
    field_simp
    ring
  rw [hl, hr]
  ring











end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.__p2m_sourceProof_d84626da92a1dfe0) := @SingularityLab.MatrixODE.__p2m_sourceProof_d84626da92a1dfe0
