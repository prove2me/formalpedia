-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_2_5_binary_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:56:41.075721+00:00
-- url     : https://prove2.me/submissions/237835f9-cae8-4050-a238-db32146825ae

import Mathlib

set_option autoImplicit false

theorem det_bool (T : Matrix Bool Bool ℂ) :
    T.det = T false false * T true true - T false true * T true false := by
  rw [← Matrix.det_reindex_self finTwoEquiv.symm T, Matrix.det_fin_two]
  simp [Matrix.reindex_apply, finTwoEquiv]

theorem rank_eq_zero_imp (B : Matrix Bool Bool ℂ) (h : B.rank = 0) : B = 0 := by
  unfold Matrix.rank at h
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  have := congrFun (congrArg (fun f => f (Pi.single j 1)) h) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this

theorem det_zero_iff_outer (B : Matrix Bool Bool ℂ) (hB : B ≠ 0) :
    B.det = 0 ↔ ∃ u v : Bool → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ B = Matrix.vecMulVec u v := by
  constructor
  · intro hdet
    rw [det_bool] at hdet
    by_cases ha : B false false = 0
    · by_cases hb : B false true = 0
      · refine ⟨fun i => if i then 1 else 0, fun j => B true j, ?_, ?_, ?_⟩
        · intro h; have := congrFun h true; simp at this
        · intro h
          apply hB
          ext i j
          cases i
          · cases j
            · exact ha
            · exact hb
          · exact congrFun h j
        · ext i j
          cases i <;> cases j <;> simp [Matrix.vecMulVec_apply, ha, hb]
      · have hc : B true false = 0 := by
          have : B false true * B true false = 0 := by rw [ha] at hdet; linear_combination -hdet
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hb
          · exact h
        refine ⟨fun i => if i then B true true / B false true else 1, fun j => B false j, ?_, ?_, ?_⟩
        · intro h; have := congrFun h false; simp at this
        · intro h; exact hb (congrFun h true)
        · ext i j
          cases i <;> cases j <;> simp [Matrix.vecMulVec_apply, ha, hc] <;> field_simp
    · refine ⟨fun i => if i then B true false / B false false else 1, fun j => B false j, ?_, ?_, ?_⟩
      · intro h; have := congrFun h false; simp at this
      · intro h; exact ha (congrFun h false)
      · ext i j
        cases i <;> cases j <;> simp [Matrix.vecMulVec_apply] <;> field_simp
        linear_combination hdet
  · rintro ⟨u, v, -, -, rfl⟩
    rw [det_bool]
    simp only [Matrix.vecMulVec_apply]
    ring

theorem solution (B : Matrix Bool Bool ℂ) (hB : B ≠ 0) :
    (B.det = 0 ↔ ∃ u v : Bool → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ B = Matrix.vecMulVec u v) ∧
    (B.det = 0 ↔ B.rank = 1) := by
  refine ⟨det_zero_iff_outer B hB, ?_⟩
  constructor
  · intro hdet
    obtain ⟨u, v, -, -, huv⟩ := (det_zero_iff_outer B hB).mp hdet
    have hle : B.rank ≤ 1 := by rw [huv]; exact Matrix.rank_vecMulVec_le u v
    have hne : B.rank ≠ 0 := fun h => hB (rank_eq_zero_imp B h)
    omega
  · intro hr
    by_contra hdet
    have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet)
    have := Matrix.rank_of_isUnit B hu
    rw [hr] at this
    simp at this
