-- Prove2me | solution 1 for CaiZhuInfo.Matrix.reciprocal_rank_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:58:49.27196+00:00
-- url     : https://prove2.me/submissions/650d0303-3e8b-44f5-88fa-414f0dc2bd77

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct

open scoped Classical

namespace CZ_RANKK
open CaiZhuInfo.Matrix

variable {F : Type} [Field F] [Fintype F]

theorem card_mat (t s : ℕ) :
    Fintype.card (Matrix (Fin t) (Fin s) F) = Fintype.card F ^ (t * s) := by
  rw [show Fintype.card (Matrix (Fin t) (Fin s) F) = Fintype.card (Fin t → Fin s → F) from rfl]
  simp [← pow_mul, mul_comm]

theorem ker_card {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [Fintype V] [Fintype W] (f : V →ₗ[F] W) (hf : Function.Surjective f) :
    (Finset.univ.filter fun v => f v = 0).card * Fintype.card W = Fintype.card V := by
  have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  have h2 : Nat.card (V ⧸ LinearMap.ker f) = Nat.card W :=
    Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv
  have h3 : Nat.card (LinearMap.ker f) = (Finset.univ.filter fun v => f v = 0).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => LinearMap.mem_ker)
  rw [← h3, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← h2, ← h1]

theorem rank_pos {t s : ℕ} (A : Mat F t s) (hA : A ≠ 0) : 1 ≤ A.rank := by
  by_contra h
  push Not at h
  have h0 : A.rank = 0 := by omega
  have hb : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
  rw [LinearMap.range_eq_bot] at hb
  apply hA
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply', hb, map_zero]

/-- kernel of `v ↦ Aᵀ v` has `q^(t - rank A)` elements -/
theorem ker_vec_card {t s : ℕ} (A : Mat F t s) :
    ((Finset.univ.filter fun v : Fin t → F => A.transpose.mulVec v = 0).card : ℝ) =
      (Fintype.card F : ℝ) ^ (t - A.rank) := by
  set f := A.transpose.mulVecLin
  have h3 : Nat.card (LinearMap.ker f) =
      (Finset.univ.filter fun v : Fin t → F => A.transpose.mulVec v = 0).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [LinearMap.mem_ker]; rfl)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hr : Module.finrank F (LinearMap.range f) = A.rank := by
    rw [← Matrix.rank_transpose A]; rfl
  rw [hr, Module.finrank_fin_fun] at hrn
  have hk : Nat.card (LinearMap.ker f) = Nat.card F ^ Module.finrank F (LinearMap.ker f) :=
    Module.natCard_eq_pow_finrank
  rw [← h3, hk, Nat.card_eq_fintype_card]
  push_cast
  congr 1
  omega

def psi {t s : ℕ} (v : Fin t → F) : Mat F t s →ₗ[F] (Fin s → F) where
  toFun A := A.transpose.mulVec v
  map_add' A B := by
    funext j; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    funext j; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem psi_surj {t s : ℕ} (v : Fin t → F) (hv : v ≠ 0) : Function.Surjective (psi (s := s) v) := by
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  intro w
  refine ⟨Matrix.of fun i j => if i = i0 then w j / v i0 else 0, ?_⟩
  funext j
  simp only [psi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single i0]
  · simp [div_mul_cancel₀ _ hi0]
  · intro i _ hi; simp [hi]
  · simp

theorem count_v {t s : ℕ} (v : Fin t → F) (hv : v ≠ 0) :
    ((Finset.univ.filter fun A : Mat F t s => A.transpose.mulVec v = 0).card : ℝ) *
      (Fintype.card F : ℝ) ^ s = (Fintype.card F : ℝ) ^ (t * s) := by
  have h := ker_card (psi (s := s) v) (psi_surj v hv)
  rw [card_mat] at h
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  exact_mod_cast h

theorem kappa_le {t s : ℕ} (ht : 0 < t) (hts : t ≤ s) : kappa F t s ≤ 2 := by
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq1 : (1 : ℝ) < q := by
    rw [hqdef]; exact_mod_cast Fintype.one_lt_card
  have hq0 : 0 < q := by linarith
  set X : ℝ := q ^ (t * s)
  set Y : ℝ := q ^ s
  set Z : ℝ := q ^ t
  have hY0 : 0 < Y := pow_pos hq0 _
  have hZY : Z ≤ Y := pow_le_pow_right₀ hq1.le hts
  have hYX : Y ≤ X := pow_le_pow_right₀ hq1.le (Nat.le_mul_of_pos_left s ht)
  have hX1 : 1 < X := one_lt_pow₀ hq1 (Nat.mul_ne_zero (by omega) (by omega))
  -- double counting
  set Nn : Mat F t s → ℕ := fun A => t - A.rank
  have hS1 : (∑ A : Mat F t s, q ^ (Nn A)) * Y = X * Y + (Z - 1) * X := by
    have e1 : ∑ A : Mat F t s, q ^ (Nn A) = ∑ A : Mat F t s,
        ((Finset.univ.filter fun v : Fin t → F => A.transpose.mulVec v = 0).card : ℝ) :=
      Finset.sum_congr rfl fun A _ => (ker_vec_card A).symm
    have e2 : ∑ A : Mat F t s,
        ((Finset.univ.filter fun v : Fin t → F => A.transpose.mulVec v = 0).card : ℝ) =
        ∑ v : Fin t → F,
        ((Finset.univ.filter fun A : Mat F t s => A.transpose.mulVec v = 0).card : ℝ) := by
      simp only [Finset.card_filter]
      push_cast
      exact Finset.sum_comm
    rw [e1, e2, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), add_mul, Finset.sum_mul]
    have h0 : ((Finset.univ.filter fun A : Mat F t s => A.transpose.mulVec (0 : Fin t → F) = 0).card : ℝ)
        = X := by
      simp only [Matrix.mulVec_zero, Finset.filter_true, Finset.card_univ]
      rw [card_mat]; push_cast; rfl
    rw [h0]
    have hrest : ∀ v ∈ (Finset.univ : Finset (Fin t → F)).erase 0,
        ((Finset.univ.filter fun A : Mat F t s => A.transpose.mulVec v = 0).card : ℝ) * Y = X :=
      fun v hv => count_v v (Finset.ne_of_mem_erase hv)
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    have : ((Fintype.card F ^ t - 1 : ℕ) : ℝ) = Z - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos)]; push_cast; rfl
    rw [this]
  -- Bernoulli
  have hbern : ∀ A : Mat F t s, (q - 1) * (Nn A : ℝ) ≤ q ^ (Nn A) - 1 := by
    intro A
    have := one_add_mul_le_pow (a := q - 1) (by linarith) (Nn A)
    simp only [add_sub_cancel] at this
    linarith
  set SN : ℝ := ∑ A : Mat F t s, (Nn A : ℝ)
  have hSN0 : 0 ≤ SN := Finset.sum_nonneg fun A _ => Nat.cast_nonneg _
  have hcardX : (Fintype.card (Mat F t s) : ℝ) = X := by rw [card_mat]; push_cast; rfl
  have hSq : (q - 1) * SN ≤ (∑ A : Mat F t s, q ^ (Nn A)) - X := by
    have := Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) => hbern A
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hcardX] at this
    exact this
  have hSNle : SN ≤ X - 1 := by
    have h1 : (q - 1) * SN * Y ≤ (Z - 1) * X := by nlinarith
    have hq2 : (2 : ℝ) ≤ q := by
      rw [hqdef]
      have : 1 < Fintype.card F := Fintype.one_lt_card
      exact_mod_cast this
    have h2 : SN * Y ≤ (q - 1) * SN * Y := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ q - 2) hSN0) hY0.le]
    have h3 : (Z - 1) * X ≤ (X - 1) * Y := by nlinarith
    have h4 : SN * Y ≤ (X - 1) * Y := by linarith
    exact le_of_mul_le_mul_right h4 hY0
  -- the tests
  unfold kappa
  simp only
  set T := Finset.univ.filter fun A : Mat F t s => A ≠ 0
  have hT : (T.card : ℝ) = X - 1 := by
    have : T = Finset.univ.erase 0 := by
      ext A; simp [T]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_mat,
      Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos)]
    push_cast; rfl
  have hterm : ∀ A ∈ T, (t : ℝ) / (A.rank : ℝ) ≤ 1 + (Nn A : ℝ) := by
    intro A hA
    have hA0 : A ≠ 0 := by simpa [T] using hA
    have h1 : 1 ≤ A.rank := rank_pos A hA0
    have h2 : A.rank ≤ t := Matrix.rank_le_height A
    have hNn : (Nn A : ℝ) = t - A.rank := by
      simp only [Nn]; rw [Nat.cast_sub h2]
    rw [hNn, div_le_iff₀ (by exact_mod_cast h1)]
    have h1' : (1 : ℝ) ≤ A.rank := by exact_mod_cast h1
    have h2' : (A.rank : ℝ) ≤ t := by exact_mod_cast h2
    nlinarith
  have hsum : ∑ A ∈ T, (t : ℝ) / (A.rank : ℝ) ≤ (T.card : ℝ) + SN := by
    calc ∑ A ∈ T, (t : ℝ) / (A.rank : ℝ) ≤ ∑ A ∈ T, (1 + (Nn A : ℝ)) := Finset.sum_le_sum hterm
      _ = T.card + ∑ A ∈ T, (Nn A : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ T.card + SN := by
          gcongr
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => Nat.cast_nonneg _
  have hTpos : (0 : ℝ) < T.card := by rw [hT]; linarith
  rw [div_le_iff₀ hTpos]
  linarith

end CZ_RANKK

theorem solution {F : Type} [Field F] [Fintype F]
    (t s : ℕ) (ht : 0 < t) (hts : t ≤ s) : CaiZhuInfo.Matrix.kappa F t s ≤ 2 :=
  CZ_RANKK.kappa_le ht hts
