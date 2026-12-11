-- Prove2me | solution 1 for SingularityLab.MatrixODE.sum_indexForm_wide_le
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:46:04.781979+00:00
-- url     : https://prove2.me/submissions/eb4bcc5d-b37c-4013-8408-da23a97b3e43

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}





private theorem contDiff_plateau : ContDiff ℝ 1 plateau := by
  unfold plateau
  have h := Real.smoothTransition.contDiff (n := 1)
  exact (h.comp (contDiff_id.add contDiff_const)).mul (h.comp (contDiff_const.sub contDiff_id))

private theorem differentiable_plateau : Differentiable ℝ plateau :=
  contDiff_plateau.differentiable one_ne_zero

private theorem continuous_deriv_plateau : Continuous (deriv plateau) :=
  contDiff_plateau.continuous_deriv le_rfl



















@[fun_prop]
private theorem continuous_bumpAt (t₀ r : ℝ) : Continuous (bumpAt t₀ r) :=
  differentiable_plateau.continuous.comp ((continuous_id.sub continuous_const).div_const r)

@[fun_prop]
private theorem continuous_bumpAt' (t₀ r : ℝ) : Continuous (bumpAt' t₀ r) :=
  (continuous_deriv_plateau.comp ((continuous_id.sub continuous_const).div_const r)).div_const r













private theorem indexIntegrand_smul_single (K : Matrix (Fin d) (Fin d) ℝ) (f f' : ℝ) (k : Fin d) :
    indexIntegrand K (f • Pi.single k 1) (f' • Pi.single k 1) = f' ^ 2 - f ^ 2 * K k k := by
  simp [indexIntegrand, Matrix.mulVec_smul, dotProduct_single]
  ring














end SingularityLab.MatrixODE

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}



















private theorem continuous_indexIntegrand_bump {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K)
    (t₀ R : ℝ) (c : Fin d → ℝ) :
    Continuous fun t => indexIntegrand (K t) (bumpAt t₀ R t • c) (bumpAt' t₀ R t • c) := by
  unfold indexIntegrand
  refine (((continuous_bumpAt' t₀ R).smul continuous_const).dotProduct
    ((continuous_bumpAt' t₀ R).smul continuous_const)).sub ?_
  exact (hKc.matrix_mulVec ((continuous_bumpAt t₀ R).smul continuous_const)).dotProduct
    ((continuous_bumpAt t₀ R).smul continuous_const)

/-- **Trace identity with the averaged term kept**:
`Σ_k I(f_R e_k) = d ∫ f_R'² − Q_{tr K}(t₀,R) ≤ 4 d M²/R − Q_{tr K}(t₀,R)`. -/
private theorem __p2m_sourceProof_e75027fca9e457f6 {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K) {M : ℝ}
    (hM : ∀ u, |deriv plateau u| ≤ M) (t₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∑ k : Fin d, indexForm K (fun t => bumpAt t₀ R t • Pi.single k 1)
      (fun t => bumpAt' t₀ R t • Pi.single k 1) (t₀ - 2 * R) (t₀ + 2 * R) ≤
      4 * d * M ^ 2 / R - plateauQ (fun t => (K t).trace) t₀ R := by
  classical
  have hKtr : Continuous fun t => (K t).trace := by
    simp only [Matrix.trace, Matrix.diag]
    exact continuous_finsetSum _ fun k _ =>
      (continuous_apply k).comp ((continuous_apply k).comp hKc)
  unfold indexForm
  rw [← intervalIntegral.integral_finsetSum fun k _ =>
    (continuous_indexIntegrand_bump hKc t₀ R _).intervalIntegrable _ _]
  have hpt : ∀ t, ∑ k : Fin d, indexIntegrand (K t) (bumpAt t₀ R t • Pi.single k 1)
      (bumpAt' t₀ R t • Pi.single k 1) =
        d * bumpAt' t₀ R t ^ 2 - bumpAt t₀ R t ^ 2 * (K t).trace := by
    intro t
    simp only [indexIntegrand_smul_single, Finset.sum_sub_distrib, Matrix.trace,
      Matrix.diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  simp_rw [hpt]
  have hc1 : Continuous fun t => (d : ℝ) * bumpAt' t₀ R t ^ 2 :=
    continuous_const.mul ((continuous_bumpAt' t₀ R).pow 2)
  have hc2 : Continuous fun t => bumpAt t₀ R t ^ 2 * (K t).trace :=
    ((continuous_bumpAt t₀ R).pow 2).mul hKtr
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hle : ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), (d : ℝ) * bumpAt' t₀ R t ^ 2 ≤
      4 * d * M ^ 2 / R := by
    calc ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), (d : ℝ) * bumpAt' t₀ R t ^ 2
        ≤ ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), (d : ℝ) * (M / R) ^ 2 := by
          refine intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ => ?_
          have h1 : bumpAt' t₀ R t ^ 2 ≤ (M / R) ^ 2 := by
            have : |bumpAt' t₀ R t| ≤ M / R := by
              simp only [bumpAt', abs_div, abs_of_pos hR]
              exact div_le_div_of_nonneg_right (hM _) hR.le
            exact sq_le_sq' (by linarith [neg_abs_le (bumpAt' t₀ R t)])
              (le_trans (le_abs_self _) this)
          exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
      _ = 4 * d * M ^ 2 / R := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          field_simp
          ring
  rw [plateauQ]
  linarith







end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.__p2m_sourceProof_e75027fca9e457f6) := @SingularityLab.MatrixODE.__p2m_sourceProof_e75027fca9e457f6
