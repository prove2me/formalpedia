-- Prove2me | solution 1 for CoupledMinMaxHardness.lemma_D_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:53:37.464328+00:00
-- url     : https://prove2.me/submissions/6bfa97fb-f7da-4e03-a0a2-60228352a3eb

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry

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

namespace CoupledMinMaxHardness.MSD4
open CoupledMinMaxHardness.MSH

theorem sup'_le_add {n : ℕ} [NeZero n] (f g : Fin n → ℝ) (c : ℝ) (h : ∀ i, f i ≤ g i + c) :
    Finset.univ.sup' Finset.univ_nonempty f ≤ Finset.univ.sup' Finset.univ_nonempty g + c :=
  Finset.sup'_le _ _ fun i _ => (h i).trans (by
    have := Finset.le_sup' g (Finset.mem_univ i); linarith)

theorem abs_sup'_sub_le {n : ℕ} [NeZero n] (f g : Fin n → ℝ) :
    |Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.sup' Finset.univ_nonempty g| ≤
      nrm (f - g) := by
  rw [abs_sub_le_iff]
  constructor
  · have := sup'_le_add f g (nrm (f - g)) fun i => by
      have := abs_le_nrm (f - g) i; rw [Pi.sub_apply] at this
      linarith [le_abs_self (f i - g i)]
    linarith
  · have := sup'_le_add g f (nrm (f - g)) fun i => by
      have := abs_le_nrm (f - g) i; rw [Pi.sub_apply] at this
      linarith [neg_abs_le (f i - g i)]
    linarith

end CoupledMinMaxHardness.MSD4

open CoupledMinMaxHardness CoupledMinMaxHardness.MSH CoupledMinMaxHardness.MSD4 in
theorem solution {d n : ℕ} [NeZero n] (A : (Fin d → ℝ) → Matrix (Fin n) (Fin d) ℝ)
    (b : (Fin d → ℝ) → Fin n → ℝ) (L : ℝ)
    (hArange : ∀ z ∈ cube d, ∀ i j, A z i j ∈ Set.Icc (0 : ℝ) 1)
    (hbrange : ∀ z ∈ cube d, ∀ i, b z i ∈ Set.Icc (0 : ℝ) 1)
    (hA : ∀ z ∈ cube d, ∀ z1 ∈ cube d, ∀ z2 ∈ cube d,
      nrm (A z1 *ᵥ z - A z2 *ᵥ z) ≤ L * nrm (z1 - z2))
    (hb : ∀ z1 ∈ cube d, ∀ z2 ∈ cube d, nrm (b z1 - b z2) ≤ L * nrm (z1 - z2)) :
    (∀ z ∈ cube d, ∀ z1 ∈ cube d, ∀ z2 ∈ cube d,
      |Finset.univ.sup' Finset.univ_nonempty (fun i => (A z1 *ᵥ z - b z1) i) -
          Finset.univ.sup' Finset.univ_nonempty (fun i => (A z2 *ᵥ z - b z2) i)| ≤
        2 * L * nrm (z1 - z2)) ∧
    ∀ z' : Fin d → ℝ, ConvexOn ℝ Set.univ
      (fun z => Finset.univ.sup' Finset.univ_nonempty (fun i => (A z' *ᵥ z - b z') i)) := by
  refine ⟨fun z hz z1 hz1 z2 hz2 => ?_, fun z' => ?_⟩
  · refine (abs_sup'_sub_le _ _).trans ?_
    have heq : ((fun i => (A z1 *ᵥ z - b z1) i) - fun i => (A z2 *ᵥ z - b z2) i) =
        (A z1 *ᵥ z - A z2 *ᵥ z) - (b z1 - b z2) := by
      ext i; simp only [Pi.sub_apply]; ring
    rw [heq]
    refine (nrm_sub_le _ _).trans ?_
    linarith [hA z hz z1 hz1 z2 hz2, hb z1 hz1 z2 hz2]
  · refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
    simp only [smul_eq_mul]
    apply Finset.sup'_le
    intro i _
    have h1 := Finset.le_sup' (fun i => (A z' *ᵥ x - b z') i) (Finset.mem_univ i)
    have h2 := Finset.le_sup' (fun i => (A z' *ᵥ y - b z') i) (Finset.mem_univ i)
    have hlin : (A z' *ᵥ (a • x + c • y) - b z') i =
        a * (A z' *ᵥ x - b z') i + c * (A z' *ᵥ y - b z') i := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : b z' i = (a + c) * b z' i := by rw [hac, one_mul]
      linarith
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hc)
