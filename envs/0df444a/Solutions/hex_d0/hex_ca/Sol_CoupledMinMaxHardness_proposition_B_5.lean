-- Prove2me | solution 1 for CoupledMinMaxHardness.proposition_B_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:58:51.146463+00:00
-- url     : https://prove2.me/submissions/ceb58e9c-7a68-4fbd-8a7b-60b9e3a5d892

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false


open scoped Matrix

namespace CoupledMinMaxHardness.MSH

theorem nrm_eq {d : ℕ} (u : Fin d → ℝ) :
    nrm u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]; unfold nrm
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_; simp [sq_abs]

theorem nrm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ nrm u := Real.sqrt_nonneg _

theorem nrm_add_le {d : ℕ} (u v : Fin d → ℝ) : nrm (u + v) ≤ nrm u + nrm v := by
  rw [nrm_eq, nrm_eq, nrm_eq, WithLp.toLp_add]; exact norm_add_le _ _

theorem nrm_sub_le {d : ℕ} (u v : Fin d → ℝ) : nrm (u - v) ≤ nrm u + nrm v := by
  rw [nrm_eq, nrm_eq, nrm_eq, WithLp.toLp_sub]; exact norm_sub_le _ _

theorem nrm_neg {d : ℕ} (u : Fin d → ℝ) : nrm (-u) = nrm u := by
  unfold nrm; simp

theorem nrm_sub_comm {d : ℕ} (u v : Fin d → ℝ) : nrm (u - v) = nrm (v - u) := by
  rw [← neg_sub, nrm_neg]

theorem nrm_smul {d : ℕ} (a : ℝ) (u : Fin d → ℝ) : nrm (a • u) = |a| * nrm u := by
  rw [nrm_eq, nrm_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem abs_le_nrm {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : |u i| ≤ nrm u := by
  unfold nrm
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem nrm_eq_zero {d : ℕ} (u : Fin d → ℝ) (h : nrm u = 0) : u = 0 := by
  rw [nrm_eq, norm_eq_zero] at h
  have := congrArg (WithLp.ofLp) h
  simpa using this

theorem abs_dot_le {d : ℕ} (u v : Fin d → ℝ) : |dot u v| ≤ nrm u * nrm v := by
  unfold dot nrm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  apply Real.abs_le_sqrt
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem nrm_cube_sub_le {d : ℕ} (u v : Fin d → ℝ) (hu : u ∈ cube d) (hv : v ∈ cube d) :
    nrm (u - v) ≤ Real.sqrt d := by
  unfold nrm
  apply Real.sqrt_le_sqrt
  have : ∀ i, (u - v) i ^ 2 ≤ 1 := by
    intro i
    have b1 := hu.1 i; have b2 := hu.2 i; have b3 := hv.1 i; have b4 := hv.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at b1 b2 b3 b4
    simp only [Pi.sub_apply]; nlinarith
  calc ∑ i, (u - v) i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => this i
    _ = d := by simp

end CoupledMinMaxHardness.MSH


open scoped Matrix

namespace CoupledMinMaxHardness.MSB5
open CoupledMinMaxHardness.MSH

theorem foldl_le_iff {d : ℕ} (x y : Fin d → ℝ) (c : ℝ) :
    ∀ (hs : List (BPiece d)) (init : ℝ),
      hs.foldl (fun acc h' => max acc (h'.eval x y)) init ≤ c ↔
        init ≤ c ∧ ∀ h ∈ hs, h.eval x y ≤ c
  | [], init => by simp
  | h :: hs, init => by
      rw [List.foldl_cons, foldl_le_iff x y c hs]
      simp only [max_le_iff, List.mem_cons, forall_eq_or_imp]
      tauto

theorem gval_le_iff {d : ℕ} (g : List (BPiece d)) (hg : g ≠ []) (x y : Fin d → ℝ) (c : ℝ) :
    gval g x y ≤ c ↔ ∀ h ∈ g, h.eval x y ≤ c := by
  cases g with
  | nil => exact absurd rfl hg
  | cons h hs =>
      simp only [gval, foldl_le_iff x y c hs, List.mem_cons, forall_eq_or_imp]

theorem dot_comb_left {d : ℕ} (x x' v : Fin d → ℝ) (a b : ℝ) :
    dot (a • x + b • x') v = a * dot x v + b * dot x' v := by
  unfold dot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem dot_comb_right {d : ℕ} (x x' v : Fin d → ℝ) (a b : ℝ) :
    dot v (a • x + b • x') = a * dot v x + b * dot v x' := by
  unfold dot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem eval_comb {d : ℕ} (h : BPiece d) (x x' y : Fin d → ℝ) (a b : ℝ) (hab : a + b = 1) :
    h.eval (a • x + b • x') y = a * h.eval x y + b * h.eval x' y := by
  unfold BPiece.eval
  rw [dot_comb_left, dot_comb_right]
  have : dot h.b2 y + h.c = (a + b) * (dot h.b2 y + h.c) := by rw [hab, one_mul]
  linear_combination this

end CoupledMinMaxHardness.MSB5

open CoupledMinMaxHardness CoupledMinMaxHardness.MSH CoupledMinMaxHardness.MSB5 in
theorem solution {d : ℕ} (M : MMFun d) (G L : ℝ) (hM : M.Promise G L)
    (g1 g2 : List (BPiece d)) (hg1 : ConstraintOK g1) (hg2 : ConstraintOK g2)
    (ε δ ν : ℝ) (hδ : 0 < δ) (x y : Fin d → ℝ) (hsol : IsLocalSol M g1 g2 ε δ ν x y)
    (hconv : ∀ y' ∈ cube d, ConvexOn ℝ (cube d) (fun x' => M.f x' y')) :
    ∀ x' ∈ K1 g1 ν y, M.f x y ≤ M.f x' y + ε * max (Real.sqrt d) δ / δ := by
  intro x' hx'
  obtain ⟨hx, hy, hg1x, -, hloc, -⟩ := hsol
  set m := max (Real.sqrt d) δ with hm
  have hmpos : 0 < m := lt_of_lt_of_le hδ (le_max_right _ _)
  set t := δ / m with ht
  have ht0 : 0 < t := div_pos hδ hmpos
  have ht1 : t ≤ 1 := (div_le_one hmpos).mpr (le_max_right _ _)
  set xt := (1 - t) • x + t • x' with hxt
  have hxt_cube : xt ∈ cube d :=
    (convex_Icc (0 : Fin d → ℝ) 1) hx hx'.1 (by linarith) ht0.le (by ring)
  have hxt_K : xt ∈ K1 g1 ν y := by
    refine ⟨hxt_cube, ?_⟩
    rw [gval_le_iff g1 hg1.1] at hg1x ⊢
    have hx'g := (gval_le_iff g1 hg1.1 x' y ν).mp hx'.2
    intro h hh
    rw [hxt, eval_comb h x x' y (1 - t) t (by ring)]
    have e1 := mul_le_mul_of_nonneg_left (hg1x h hh) (by linarith : (0:ℝ) ≤ 1 - t)
    have e2 := mul_le_mul_of_nonneg_left (hx'g h hh) ht0.le
    linarith
  have hdist : nrm (xt - x) ≤ δ := by
    have : xt - x = t • (x' - x) := by
      rw [hxt]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, nrm_smul, abs_of_pos ht0]
    have hc := nrm_cube_sub_le x' x hx'.1 hx
    calc t * nrm (x' - x) ≤ t * Real.sqrt d := mul_le_mul_of_nonneg_left hc ht0.le
      _ ≤ t * m := mul_le_mul_of_nonneg_left (le_max_left _ _) ht0.le
      _ = δ := by rw [ht]; field_simp
  have h1 := hloc xt hxt_K hdist
  have h2 := (hconv y hy).2 hx hx'.1 (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
  simp only [smul_eq_mul] at h2
  have h3 : t * M.f x y ≤ t * M.f x' y + ε := by rw [← hxt] at h2; linarith
  have h4 : ε * m / δ = ε / t := by rw [ht]; field_simp
  rw [h4]
  have h5 : M.f x y ≤ M.f x' y + ε / t := by
    have : t * (M.f x y - M.f x' y) ≤ ε := by linarith
    have := (le_div_iff₀' ht0).mpr this
    linarith
  exact h5
