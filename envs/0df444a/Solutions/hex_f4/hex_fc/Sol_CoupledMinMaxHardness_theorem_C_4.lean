-- Prove2me | solution 1 for CoupledMinMaxHardness.theorem_C_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:08:51.922869+00:00
-- url     : https://prove2.me/submissions/3a59f3e2-a417-4ce1-a3d8-5f2897a0a432

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false


open scoped Matrix

namespace CoupledMinMaxHardness.MSC4

noncomputable def M4 : MMFun 1 where
  f x y := 4 / 5 * ((x 0 - 1) ^ 2 - (y 0 - 1 / 2) ^ 2 + 1 / 4)
  gx x _ := fun _ => 4 / 5 * (2 * x 0 - 2)
  gy _ y := fun _ => -(4 / 5 * (2 * y 0 - 1))

def piece : BPiece 1 := ⟨0, fun _ => 1, fun _ => 1, -1⟩

def g4 : List (BPiece 1) := [piece]

theorem gval_g4 (x y : Fin 1 → ℝ) : gval g4 x y = x 0 + y 0 - 1 := by
  simp [g4, gval, piece, BPiece.eval, dot]; ring

theorem sum1 (u : Fin 1 → ℝ) : ∑ i, u i = u 0 := by simp

theorem nrm2_1 (u v : Fin 1 → ℝ) : nrm2 u v = Real.sqrt (u 0 ^ 2 + v 0 ^ 2) := by
  simp [nrm2]

theorem abs_le_nrm2_l (u v : Fin 1 → ℝ) : |u 0| ≤ nrm2 u v := by
  rw [nrm2_1]; apply Real.abs_le_sqrt; nlinarith [sq_nonneg (v 0)]

theorem abs_le_nrm2_r (u v : Fin 1 → ℝ) : |v 0| ≤ nrm2 u v := by
  rw [nrm2_1]; apply Real.abs_le_sqrt; nlinarith [sq_nonneg (u 0)]

theorem cube1 (x : Fin 1 → ℝ) (hx : x ∈ cube 1) : 0 ≤ x 0 ∧ x 0 ≤ 1 :=
  ⟨hx.1 0, hx.2 0⟩

theorem lip : M4.LipschitzOn 4 := by
  intro x hx y hy x' hx' y' hy'
  obtain ⟨a1, a2⟩ := cube1 x hx; obtain ⟨b1, b2⟩ := cube1 y hy
  obtain ⟨c1, c2⟩ := cube1 x' hx'; obtain ⟨e1, e2⟩ := cube1 y' hy'
  have h1 := abs_le_nrm2_l (x - x') (y - y')
  have h2 := abs_le_nrm2_r (x - x') (y - y')
  simp only [Pi.sub_apply] at h1 h2
  simp only [M4]
  have e : 4 / 5 * ((x 0 - 1) ^ 2 - (y 0 - 1 / 2) ^ 2 + 1 / 4) -
      4 / 5 * ((x' 0 - 1) ^ 2 - (y' 0 - 1 / 2) ^ 2 + 1 / 4) =
      4 / 5 * ((x 0 + x' 0 - 2) * (x 0 - x' 0)) - 4 / 5 * ((y 0 + y' 0 - 1) * (y 0 - y' 0)) := by
    ring
  rw [e]
  have k1 : |x 0 + x' 0 - 2| * |x 0 - x' 0| ≤ 2 * |x 0 - x' 0| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith
  have k2 : |y 0 + y' 0 - 1| * |y 0 - y' 0| ≤ 1 * |y 0 - y' 0| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith
  have hA : |4 / 5 * ((x 0 + x' 0 - 2) * (x 0 - x' 0))| ≤ 4 / 5 * (2 * |x 0 - x' 0|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4 / 5)]
    exact mul_le_mul_of_nonneg_left k1 (by norm_num)
  have hB : |4 / 5 * ((y 0 + y' 0 - 1) * (y 0 - y' 0))| ≤ 4 / 5 * (1 * |y 0 - y' 0|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4 / 5)]
    exact mul_le_mul_of_nonneg_left k2 (by norm_num)
  have hs := abs_sub (4 / 5 * ((x 0 + x' 0 - 2) * (x 0 - x' 0)))
    (4 / 5 * ((y 0 + y' 0 - 1) * (y 0 - y' 0)))
  have h0 := abs_nonneg (x 0 - x' 0)
  linarith

theorem smooth : M4.SmoothOn 2 := by
  intro x _ y _ x' _ y' _
  simp only [M4, nrm2_1, Pi.sub_apply]
  have e : 2 * Real.sqrt ((x 0 - x' 0) ^ 2 + (y 0 - y' 0) ^ 2) =
      Real.sqrt (4 * ((x 0 - x' 0) ^ 2 + (y 0 - y' 0) ^ 2)) := by
    rw [Real.sqrt_mul (by norm_num)]
    congr 1
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (x 0 - x' 0), sq_nonneg (y 0 - y' 0)]

theorem grad : M4.GradientOn := by
  intro p _
  apply HasFDerivAt.hasFDerivWithinAt
  have hx := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) p.1).comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hy := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) p.2).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have h := (((hx.sub_const 1).pow 2).sub ((hy.sub_const (1 / 2)).pow 2)).add_const (1 / 4)
    |>.const_mul (4 / 5 : ℝ)
  refine HasFDerivAt.congr_fderiv (f := fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => M4.f q.1 q.2) h
    (ContinuousLinearMap.ext fun q => ?_)
  simp [gradCLM, M4]
  ring

end CoupledMinMaxHardness.MSC4

open CoupledMinMaxHardness CoupledMinMaxHardness.MSC4 in
theorem solution :
    ∃ (d : ℕ) (M : MMFun d) (g : List (BPiece d)) (G L : ℝ),
      M.Promise G L ∧ ConstraintOK g ∧ IsJointlyConvex g g ∧ (JointSet g).Nonempty ∧
      ∃ x y : Fin d → ℝ,
        (∀ ε > 0, ∀ δ > 0, IsLocalSol M g g ε δ 0 x y) ∧
        ∃ βbar > 0, ∃ p ∈ JointSet g, M.pseudoPair x y p.1 p.2 < -βbar := by
  refine ⟨1, M4, g4, 4, 2, ⟨lip, smooth, grad⟩, ⟨by simp [g4], fun x hx y hy => ?_⟩,
    ⟨rfl, fun h hh => ?_⟩, ⟨(0, 0), ?_⟩, fun _ => 1, fun _ => 0, fun ε hε δ _ => ?_,
    1 / 2, by norm_num, ((fun _ => 0), (fun _ => 1)), ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := cube1 x hx; obtain ⟨b1, b2⟩ := cube1 y hy
    rw [gval_g4]; constructor <;> linarith
  · simp [g4] at hh; subst hh; rfl
  · refine ⟨⟨le_refl _, zero_le_one⟩, ⟨le_refl _, zero_le_one⟩, ?_⟩
    rw [gval_g4]; norm_num
  · have hc1 : (fun _ : Fin 1 => (1 : ℝ)) ∈ cube 1 := ⟨zero_le_one, le_refl _⟩
    have hc0 : (fun _ : Fin 1 => (0 : ℝ)) ∈ cube 1 := ⟨le_refl _, zero_le_one⟩
    refine ⟨hc1, hc0, by rw [gval_g4]; norm_num, by rw [gval_g4]; norm_num,
      fun x' _ _ => ?_, fun y' hy' _ => ?_⟩
    · simp only [M4]; nlinarith [sq_nonneg (x' 0 - 1)]
    · have h1 := hy'.2; rw [gval_g4] at h1
      have h0 := (cube1 y' hy'.1).1
      have : y' 0 = 0 := by simp at h1; linarith
      simp only [M4, this]; linarith
  · refine ⟨⟨le_refl _, zero_le_one⟩, ⟨zero_le_one, le_refl _⟩, ?_⟩
    rw [gval_g4]; norm_num
  · simp [MMFun.pseudoPair, M4, dot]; norm_num
