-- Prove2me | solution 1 for QKPSDP.lemma_4_10_ii
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:35:12.047721+00:00
-- url     : https://prove2.me/submissions/5b21ba60-8f31-40a1-8b20-b9a3d11364b3

import Mathlib
import Definitions.hex_b6.hex_8b.Def_QKPSDP_Assumption1
import Definitions.hex_33.hex_17.Def_QKPSDP_IsRegularFOSP
import Definitions.hex_57.hex_4d.Def_QKPSDP_QG
import Definitions.hex_08.hex_19.Def_QKPSDP_mr

open Matrix

theorem qkpsdp_sylvester_ii {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    A.rank + B.rank ≤ n + (A * B).rank := by
  set f := A.mulVecLin
  set p := LinearMap.range B.mulVecLin
  have hAB : (A * B).rank = Module.finrank ℝ (LinearMap.range (f.domRestrict p)) := by
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_domRestrict]
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have hker : Module.finrank ℝ (LinearMap.ker (f.domRestrict p)) ≤
      Module.finrank ℝ (LinearMap.ker f) := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict (LinearMap.ker f)
        (p.subtype ∘ₗ (LinearMap.ker (f.domRestrict p)).subtype) ?_) ?_
    · intro x
      rw [LinearMap.mem_ker]
      exact LinearMap.mem_ker.mp x.2
    · intro x y hxy
      apply Subtype.ext; apply Subtype.ext
      simpa using congrArg Subtype.val hxy
  have hB : B.rank = Module.finrank ℝ p := rfl
  have hA : A.rank = Module.finrank ℝ (LinearMap.range f) := rfl
  simp only [Module.finrank_fin_fun] at h2
  omega

theorem qkpsdp_rank_add_le_ii {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank ℝ (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank ℝ ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

theorem solution {n r : ℕ} [NeZero r] (C : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (τ : ℝ)
    (ha : QKPSDP.Assumption1 a τ) (hr : 3 ≤ r) (G : SimpleGraph (Fin n)) (hCG : C ∈ QKPSDP.QG G)
    (hrG : n + 4 ≤ r + QKPSDP.mr G) (R : Matrix (Fin n) (Fin r) ℝ)
    (hR : QKPSDP.IsRegularFOSP C a τ R) :
    R.rank + 2 ≤ r := by
  obtain ⟨-, -, μ, lam, h32⟩ := hR
  set M := -C - diagonal μ - lam • vecMulVec a a
  -- (50): Sylvester applied to M * R, which has rank ≤ 1 by (32)
  have h50 : M.rank + R.rank ≤ n + 1 := by
    have hAR : M * R = vecMulVec ((-(1 / 2) : ℝ) • (μ + (lam * τ) • a)) (QKPSDP.e1 r) := by
      simp only [M]
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul]
      ext i j
      have := congrFun (congrFun h32 i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        vecMulVec_apply, Matrix.zero_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this ⊢
      linarith
    have h1 : (M * R).rank ≤ 1 := by
      rw [hAR]; exact rank_vecMulVec_le _ _
    have := qkpsdp_sylvester_ii M R
    omega
  -- −C − diag μ lies in Q(G), so mr G ≤ its rank
  have hQ : -C - diagonal μ ∈ QKPSDP.QG G := by
    refine ⟨?_, fun i j hij => ?_⟩
    · have hs : C.IsSymm := hCG.1
      unfold Matrix.IsSymm at hs ⊢
      rw [Matrix.transpose_sub, Matrix.transpose_neg, hs, Matrix.diagonal_transpose]
    · rw [← hCG.2 i j hij]
      simp [Matrix.diagonal_apply_ne _ hij]
  have hmr : QKPSDP.mr G ≤ (-C - diagonal μ).rank := Nat.sInf_le ⟨_, hQ, rfl⟩
  have hsub : (-C - diagonal μ).rank ≤ M.rank + 1 := by
    have h := qkpsdp_rank_add_le_ii M (lam • vecMulVec a a)
    have hv : (lam • vecMulVec a a).rank ≤ 1 := by
      rw [← Matrix.vecMulVec_smul]
      exact rank_vecMulVec_le _ _
    have : M + lam • vecMulVec a a = -C - diagonal μ := by simp [M]
    rw [this] at h
    omega
  omega
