-- Prove2me | solution 1 for EllipsoidFitting.proposition_3_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:55:34.18608+00:00
-- url     : https://prove2.me/submissions/8cceb100-b161-4c5b-8090-a1ce0b2c08ec

import Mathlib
import Definitions.hex_17.hex_a3.Def_EllipsoidFitting_dualIter

set_option autoImplicit false

open Matrix

open EllipsoidFitting

namespace P2M_d397fbc8

variable {m d : ℕ}

lemma cm_add (v : Fin m → Fin d → ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    constraintMap v (A + B) = constraintMap v A + constraintMap v B := by
  funext t
  simp [constraintMap, Matrix.add_mulVec, dotProduct_add]

lemma cm_smul (v : Fin m → Fin d → ℝ) (a : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    constraintMap v (a • A) = a • constraintMap v A := by
  funext t
  simp [constraintMap, Matrix.smul_mulVec, dotProduct_smul]

noncomputable def Lmap (v : Fin m → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin m → ℝ) where
  toFun := constraintMap v
  map_add' := cm_add v
  map_smul' := cm_smul v

lemma lift_add (v : Fin m → Fin d → ℝ) (w w' : Fin m → ℝ) :
    liftMap v (w + w') = liftMap v w + liftMap v w' := by
  simp [liftMap, add_smul, Finset.sum_add_distrib]

lemma lift_smul (v : Fin m → Fin d → ℝ) (a : ℝ) (w : Fin m → ℝ) :
    liftMap v (a • w) = a • liftMap v w := by
  simp [liftMap, Finset.smul_sum, smul_smul]

noncomputable def Lstar (v : Fin m → Fin d → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun := liftMap v
  map_add' := lift_add v
  map_smul' := lift_smul v

noncomputable def PS (v : Fin m → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  (Lstar v).comp ((Matrix.mulVecLin (EllipsoidFitting.gram v)⁻¹).comp (Lmap v))

lemma PS_apply (v : Fin m → Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    PS v X = projS v X := rfl

noncomputable def Pperp (v : Fin m → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.id - PS v

lemma Pperp_apply (v : Fin m → Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    Pperp v X = projSperp v X := rfl

lemma perp_add (v : Fin m → Fin d → ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    projSperp v (A + B) = projSperp v A + projSperp v B := by
  rw [← Pperp_apply, map_add, Pperp_apply, Pperp_apply]

lemma perp_sub (v : Fin m → Fin d → ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    projSperp v (A - B) = projSperp v A - projSperp v B := by
  rw [← Pperp_apply, map_sub, Pperp_apply, Pperp_apply]

lemma perp_smul (v : Fin m → Fin d → ℝ) (a : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    projSperp v (a • A) = a • projSperp v A := by
  rw [← Pperp_apply, map_smul, Pperp_apply]

lemma cm_lift (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    constraintMap v (liftMap v w) = EllipsoidFitting.gram v *ᵥ w := by
  funext t
  simp only [constraintMap, liftMap, EllipsoidFitting.gram]
  rw [Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sum, dotProduct_smul, mulVec]
  conv_rhs => rw [dotProduct]
  apply Finset.sum_congr rfl
  intro x _
  simp only [of_apply, op_smul_eq_mul, smul_eq_mul]
  rw [dotProduct_comm (v x) (v t)]
  ring

lemma lift_mem (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) : liftMap v w ∈ imageS v :=
  (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨w, rfl⟩

lemma projS_mem (v : Fin m → Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    projS v X ∈ imageS v :=
  lift_mem v _

lemma perp_of_mem (v : Fin m → Fin d → ℝ) (hM : IsUnit (EllipsoidFitting.gram v).det)
    (X : Matrix (Fin d) (Fin d) ℝ) (hX : X ∈ imageS v) : projSperp v X = 0 := by
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hX
  change projSperp v (liftMap v w) = 0
  rw [projSperp, projS, cm_lift, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM,
    Matrix.one_mulVec, sub_self]

lemma perp_idem (v : Fin m → Fin d → ℝ) (hM : IsUnit (EllipsoidFitting.gram v).det)
    (X : Matrix (Fin d) (Fin d) ℝ) : projSperp v (projSperp v X) = projSperp v X := by
  have h : projSperp v X = X - projS v X := rfl
  conv_lhs => rw [h]
  rw [perp_sub, perp_of_mem v hM _ (projS_mem v X), sub_zero]

lemma dualW_succ (v : Fin m → Fin d → ℝ) (c cR : ℝ) (i : ℕ) :
    dualW v c cR (i + 1) = dualW v c cR i + correctDual v (dualH v c cR i) := rfl

lemma dualH_succ (v : Fin m → Fin d → ℝ) (c cR : ℝ) (i : ℕ) :
    dualH v c cR (i + 1) = Ghigh c (dualW v c cR (i + 1)) - Ghigh c (dualW v c cR i) := rfl

lemma dualW_zero (v : Fin m → Fin d → ℝ) (c cR : ℝ) :
    dualW v c cR 0 = c • cR • perturbR v := rfl

lemma dualH_zero (v : Fin m → Fin d → ℝ) (c cR : ℝ) :
    dualH v c cR 0 = Ghigh c (dualW v c cR 0) := rfl

lemma invariant (v : Fin m → Fin d → ℝ) (c cR : ℝ) (i : ℕ) :
    Ghigh c (dualW v c cR i) - dualH v c cR i + dualW v c cR i ∈ imageS v := by
  induction i with
  | zero =>
    rw [dualH_zero, sub_self, zero_add, dualW_zero, perturbR]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (lift_mem v _))
  | succ i ih =>
    have e : Ghigh c (dualW v c cR (i + 1)) - dualH v c cR (i + 1) + dualW v c cR (i + 1) =
        (Ghigh c (dualW v c cR i) - dualH v c cR i + dualW v c cR i) +
          (1 / gammaRatio d m) • projS v (dualH v c cR i) := by
      rw [dualH_succ, dualW_succ, correctDual]; abel
    rw [e]
    exact Submodule.add_mem _ ih (Submodule.smul_mem _ _ (projS_mem v _))

end P2M_d397fbc8

theorem solution {m d : ℕ} (v : Fin m → Fin d → ℝ) (c : ℝ) (hc : c ≠ 0) (cR : ℝ)
    (hM : IsUnit (gram v).det) (i : ℕ) :
    projSperp v ((1 / c) • cfc Fpos (dualW v c cR i) - projSperp v 1) =
        (1 / c) • projSperp v (dualH v c cR i) ∧
      (1 / c) • cfc Fpos (dualW v c cR i) - 1 - (1 / c) • dualH v c cR i ∈ imageS v := by
  have hinv := P2M_d397fbc8.invariant v c cR i
  have hY : (1 / c) • cfc Fpos (dualW v c cR i) - 1 - (1 / c) • dualH v c cR i =
      (1 / c) • (Ghigh c (dualW v c cR i) - dualH v c cR i + dualW v c cR i) := by
    rw [Ghigh, smul_add, smul_sub, smul_sub, smul_sub, smul_smul, one_div, inv_mul_cancel₀ hc,
      one_smul]
    abel
  have hYmem : (1 / c) • cfc Fpos (dualW v c cR i) - 1 - (1 / c) • dualH v c cR i ∈ imageS v := by
    rw [hY]; exact Submodule.smul_mem _ _ hinv
  refine ⟨?_, hYmem⟩
  have hF : (1 / c) • cfc Fpos (dualW v c cR i) =
      ((1 / c) • cfc Fpos (dualW v c cR i) - 1 - (1 / c) • dualH v c cR i) + 1 +
        (1 / c) • dualH v c cR i := by
    abel
  rw [hF, P2M_d397fbc8.perp_sub, P2M_d397fbc8.perp_add, P2M_d397fbc8.perp_add,
    P2M_d397fbc8.perp_smul, P2M_d397fbc8.perp_of_mem v hM _ hYmem, P2M_d397fbc8.perp_idem v hM]
  abel
