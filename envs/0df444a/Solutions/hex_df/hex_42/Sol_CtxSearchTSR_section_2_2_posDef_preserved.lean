-- Prove2me | solution 1 for CtxSearchTSR.section_2_2_posDef_preserved
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:33:15.910269+00:00
-- url     : https://prove2.me/submissions/5b386bd0-3383-445c-a75c-cf14d710d51b

import Mathlib
import Definitions.hex_9f.hex_92.Def_CtxSearchTSR_Algorithm2
import Definitions.hex_1c.hex_66.Def_CtxSearchTSR_Potentials
open Matrix

open CtxSearchTSR

namespace CtxSearchTSRPD

theorem sym {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) : Rᵀ = R := by
  have h := hR.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem mulVec_eq_vecMul {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef)
    (x : Fin d → ℝ) : R *ᵥ x = x ᵥ* R := by
  have h := Matrix.mulVec_transpose R x
  rwa [sym R hR] at h

theorem outer_mulVec {d : ℕ} (u v w : Fin d → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  simp

theorem cross {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x v : Fin d → ℝ) :
    x ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (R *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← mulVec_eq_vecMul R hR, dotProduct_comm]

theorem expand {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x v : Fin d → ℝ)
    (t : ℝ) :
    (v + t • x) ⬝ᵥ (R *ᵥ (v + t • x)) =
      v ⬝ᵥ (R *ᵥ v) + 2 * t * (v ⬝ᵥ (R *ᵥ x)) + t ^ 2 * (x ⬝ᵥ (R *ᵥ x)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    cross R hR x v]
  ring

theorem nonneg_qf {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (y : Fin d → ℝ) :
    0 ≤ y ⬝ᵥ (R *ᵥ y) := by
  have h := hR.posSemidef.dotProduct_mulVec_nonneg y
  simpa using h

theorem a_pos {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) : 0 < x ⬝ᵥ (R *ᵥ x) := by
  have h := hR.dotProduct_mulVec_pos hx
  simpa using h

theorem cs {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) (v : Fin d → ℝ) :
    (v ⬝ᵥ (R *ᵥ x)) ^ 2 ≤ (v ⬝ᵥ (R *ᵥ v)) * (x ⬝ᵥ (R *ᵥ x)) := by
  have ha := a_pos R hR x hx
  have h := nonneg_qf R hR (v + (-(v ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ (R *ᵥ x))) • x)
  rw [expand R hR] at h
  have e : v ⬝ᵥ (R *ᵥ v) + 2 * (-(v ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ (R *ᵥ x))) * (v ⬝ᵥ (R *ᵥ x)) +
      (-(v ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ (R *ᵥ x))) ^ 2 * (x ⬝ᵥ (R *ᵥ x)) =
      v ⬝ᵥ (R *ᵥ v) - (v ⬝ᵥ (R *ᵥ x)) ^ 2 / (x ⬝ᵥ (R *ᵥ x)) := by
    field_simp
    ring
  rw [e] at h
  exact (div_le_iff₀ ha).mp (by linarith)

theorem herm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (c : ℝ)
    (u : Fin d → ℝ) : (A - c • Matrix.vecMulVec u u).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, hA.eq]
  congr 1
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

theorem qf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u v : Fin d → ℝ) :
    v ⬝ᵥ ((A - c • Matrix.vecMulVec u u) *ᵥ v) = v ⬝ᵥ (A *ᵥ v) - c * (v ⬝ᵥ u) ^ 2 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, outer_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm u v]
  ring

theorem psd {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) :
    (R - (x ⬝ᵥ (R *ᵥ x))⁻¹ • Matrix.vecMulVec (R *ᵥ x) (R *ᵥ x)).PosSemidef := by
  have ha := a_pos R hR x hx
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (herm R hR.1 _ _)
  intro v
  rw [star_trivial, qf, sub_nonneg, inv_mul_le_iff₀ ha]
  have := cs R hR x hx v
  linarith [mul_comm (v ⬝ᵥ (R *ᵥ v)) (x ⬝ᵥ (R *ᵥ x))]

theorem E4 {d : ℕ} (R V : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) :
    R - (4 * a)⁻¹ • V - (3 / 4 : ℝ) • R = (1 / 4 : ℝ) • (R - a⁻¹ • V) := by
  rw [mul_inv]
  module

theorem E6 {d : ℕ} (R V : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) :
    R - (4 * a)⁻¹ • V = (3 / 4 : ℝ) • R + (1 / 4 : ℝ) • (R - a⁻¹ • V) := by
  rw [mul_inv]
  module

theorem pd_minus {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) :
    (R - (4 * (x ⬝ᵥ (R *ᵥ x)))⁻¹ • Matrix.vecMulVec (R *ᵥ x) (R *ᵥ x)).PosDef := by
  rw [E6]
  exact (hR.smul (by norm_num)).add_posSemidef ((psd R hR x hx).smul (by norm_num))

theorem upd_minus {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) (m : Fin d → ℝ) (e Y : ℝ) (hq : e * Y = -1) :
    (update ⟨m, R⟩ x e Y).R =
      R - (4 * (x ⬝ᵥ (R *ᵥ x)))⁻¹ • Matrix.vecMulVec (R *ᵥ x) (R *ᵥ x) := by
  have ha := a_pos R hR x hx
  show R + (e * Y / (x ⬝ᵥ (R *ᵥ x) * (3 - e * Y))) • Matrix.vecMulVec (R *ᵥ x) (R *ᵥ x) = _
  have hc : (-1 : ℝ) / (x ⬝ᵥ (R *ᵥ x) * (3 - -1)) = -(4 * (x ⬝ᵥ (R *ᵥ x)))⁻¹ := by
    field_simp
    norm_num
  rw [hq, hc, neg_smul, sub_eq_add_neg]

theorem upd_pd {d : ℕ} (s : State d) (x : Fin d → ℝ) (e Y : ℝ) (hR : s.R.PosDef)
    (he : e = 1 ∨ e = -1) (hY : Y = 1 ∨ Y = -1) : (update s x e Y).R.PosDef := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hu : dirU s.R 0 = 0 := by unfold dirU; simp
    have h : (update s 0 e Y).R = s.R := by
      show s.R + _ • Matrix.vecMulVec (dirU s.R 0) (dirU s.R 0) = s.R
      rw [hu]
      simp
    rw [h]
    exact hR
  · have ha := a_pos s.R hR x hx
    have hq : e * Y = 1 ∨ e * Y = -1 := by
      rcases he with rfl | rfl <;> rcases hY with rfl | rfl <;> norm_num
    rcases hq with hq | hq
    · have h : (update s x e Y).R = s.R + (1 / (x ⬝ᵥ (s.R *ᵥ x) * (3 - 1))) •
          Matrix.vecMulVec (s.R *ᵥ x) (s.R *ᵥ x) := by
        show s.R + (e * Y / (x ⬝ᵥ (s.R *ᵥ x) * (3 - e * Y))) •
          Matrix.vecMulVec (s.R *ᵥ x) (s.R *ᵥ x) = _
        rw [hq]
      rw [h]
      have hV : (Matrix.vecMulVec (s.R *ᵥ x) (s.R *ᵥ x)).PosSemidef := by
        have := Matrix.posSemidef_vecMulVec_self_star (s.R *ᵥ x)
        simpa using this
      have hc : (0 : ℝ) ≤ 1 / (x ⬝ᵥ (s.R *ᵥ x) * (3 - 1)) := by
        have : 0 < x ⬝ᵥ (s.R *ᵥ x) * (3 - 1) := by nlinarith
        positivity
      exact hR.add_posSemidef (hV.smul hc)
    · have h := upd_minus s.R hR x hx s.m e Y hq
      have h' : (update s x e Y).R =
          s.R - (4 * (x ⬝ᵥ (s.R *ᵥ x)))⁻¹ • Matrix.vecMulVec (s.R *ᵥ x) (s.R *ᵥ x) := h
      rw [h']
      exact pd_minus s.R hR x hx

theorem init_pd (d : ℕ) : (State.init d).R.PosDef := by
  show ((Real.sqrt (d : ℝ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun x hx => absurd (Subsingleton.elim x 0) hx)
    ext i
    exact i.elim0
  · exact Matrix.PosDef.one.smul (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)))

theorem signOf_pm (b : Bool) : signOf b = 1 ∨ signOf b = -1 := by
  cases b <;> simp [signOf]

theorem sgn0_pm (v : ℝ) : sgn0 v = 1 ∨ sgn0 v = -1 := by
  unfold sgn0
  split_ifs
  · left; rfl
  · right; rfl

end CtxSearchTSRPD

theorem solution {d : ℕ} :
    (∀ (s : State d) (x : Fin d → ℝ) (e Y : ℝ), s.R.PosDef → (e = 1 ∨ e = -1) →
        (Y = 1 ∨ Y = -1) → (update s x e Y).R.PosDef) ∧
      (∀ (z : Fin d → ℝ) (X : ContextStrategy d) (ε : ℕ → Bool) (t : ℕ),
        (run z X ε t).R.PosDef) := by
  open CtxSearchTSRPD in
  refine ⟨fun s x e Y hR he hY => upd_pd s x e Y hR he hY, fun z X ε t => ?_⟩
  induction t with
  | zero => exact init_pd d
  | succ t ih =>
    show (step z (run z X ε t) (X t (fun i => ε i.val)) (ε t)).R.PosDef
    exact upd_pd _ _ _ _ ih (signOf_pm _) (sgn0_pm _)
