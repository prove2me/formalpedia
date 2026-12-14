-- Prove2me | solution 1 for QDriftCompiler.eq_A3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:40.371329+00:00
-- url     : https://prove2.me/submissions/779fb34e-4a50-4d2c-a7a5-fe4021aeff1d

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix MatrixOrder ComplexOrder Kronecker ENNReal
open QDriftCompiler QAlgorithms

noncomputable section

private lemma traceNorm_sqrt {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    traceNorm A = (CFC.sqrt (Aᴴ * A)).trace.re := by
  rw [traceNorm, CFC.sqrt_eq_cfc,
    cfc_nnreal_eq_real _ _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg]
  unfold Real.sqrt
  rfl

private lemma traceNorm_tensor_state {d : ℕ} (A σ : Op d) (hσ : IsDensity σ) :
    traceNorm (A ⊗ₖ σ) = traceNorm A := by
  have hs : CFC.sqrt ((A ⊗ₖ σ)ᴴ * (A ⊗ₖ σ)) = CFC.sqrt (Aᴴ * A) ⊗ₖ σ := by
    have hR := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
    refine CFC.sqrt_unique ?_ (hR.kronecker hσ.1).nonneg
    rw [Matrix.conjTranspose_kronecker, hσ.1.isHermitian.eq, ← Matrix.mul_kronecker_mul,
      CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg,
      Matrix.mul_kronecker_mul]
  rw [traceNorm_sqrt, hs, Matrix.trace_kronecker, hσ.2, mul_one, traceNorm_sqrt]

private lemma tensorId_apply_tensor {d : ℕ} (P : SuperOp d) (A B : Op d) :
    tensorId P (A ⊗ₖ B) = P A ⊗ₖ B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have hblock : (Matrix.of fun u v => (A ⊗ₖ B) (u, k) (v, l)) = B k l • A := by
    ext u v
    simp [mul_comm]
  change P (Matrix.of fun u v => (A ⊗ₖ B) (u, k) (v, l)) i j = P A i j * B k l
  rw [hblock, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem solution {d : ℕ} (E N : SuperOp d) (σ : Op d) (hσ : IsDensity σ) :
    ENNReal.ofReal (traceDist (E σ) (N σ)) ≤ diamondDist E N := by
  have hunit : traceNorm (σ ⊗ₖ σ) = 1 := by
    rw [traceNorm_tensor_state σ σ hσ, traceNorm_sqrt, hσ.1.isHermitian.eq,
      CFC.sqrt_mul_self σ hσ.1.nonneg, hσ.2, Complex.one_re]
  rw [traceDist, diamondDist, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat]
  apply ENNReal.div_le_div_right
  unfold diamondNorm
  refine le_iSup_of_le (σ ⊗ₖ σ) (le_iSup_of_le hunit ?_)
  rw [tensorId_apply_tensor, traceNorm_tensor_state _ _ hσ, LinearMap.sub_apply]
