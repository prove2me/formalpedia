-- Prove2me | solution 1 for FoxmanQFT.fact_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:31:17.822329+00:00
-- url     : https://prove2.me/submissions/dd4d623a-5588-44bd-853d-11f6b2e43607

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

open scoped Matrix.Norms.L2Operator

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (ε : ℝ)
    (hG : QAlgorithms.specNorm (G - 1) ≤ ε) :
    ∀ j : ι, ∑ i : ι, ‖(G - 1) i j‖ ≤ ε * Real.sqrt (Fintype.card ι) := by
  intro j
  set N : Matrix ι ι ℂ := G - 1 with hN
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) N with hT
  have hTN : QAlgorithms.specNorm N = ‖T‖ := rfl
  have hε : 0 ≤ ε := (norm_nonneg T).trans (hTN ▸ hG)
  -- the column `j` of `N` is `N` applied to the basis vector `e_j`
  have hcol : ∑ i, ‖N i j‖ ^ 2 ≤ ε ^ 2 := by
    have hx := (T (EuclideanSpace.single j (1 : ℂ))).norm_sq_eq
    simp only [hT, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single,
      Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at hx
    have hle : ‖T (EuclideanSpace.single j (1 : ℂ))‖ ≤ ε := by
      calc ‖T (EuclideanSpace.single j (1 : ℂ))‖
          ≤ ‖T‖ * ‖EuclideanSpace.single j (1 : ℂ)‖ := T.le_opNorm _
        _ = ‖T‖ := by rw [PiLp.norm_single, norm_one, mul_one]
        _ ≤ ε := hTN ▸ hG
    rw [← hx]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hcs : (∑ i, ‖N i j‖) ^ 2 ≤ Fintype.card ι * ∑ i, ‖N i j‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => ‖N i j‖)
    simpa [Finset.card_univ] using this
  refine (sq_le_sq₀ (Finset.sum_nonneg fun i _ => norm_nonneg _) (by positivity)).mp ?_
  calc (∑ i, ‖N i j‖) ^ 2 ≤ Fintype.card ι * ∑ i, ‖N i j‖ ^ 2 := hcs
    _ ≤ Fintype.card ι * ε ^ 2 := by gcongr
    _ = (ε * Real.sqrt (Fintype.card ι)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
