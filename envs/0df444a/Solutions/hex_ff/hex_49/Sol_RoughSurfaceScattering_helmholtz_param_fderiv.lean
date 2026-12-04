-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_param_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T00:54:45.024686+00:00
-- url     : https://prove2.me/submissions/c8af7e5d-99fa-40bf-bcfa-40987b2a02df

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace HPF

noncomputable def D (u : R2 × R2) (K : R2 × R2 → ℂ) : R2 × R2 → ℂ := fun q => fderiv ℝ K q u

lemma slice_x (K : R2 × R2 → ℂ) (x y : R2) (hK : DifferentiableAt ℝ K (x, y)) (a : R2) :
    fderiv ℝ (fun x' => K (x', y)) x a = fderiv ℝ K (x, y) (a, 0) := by
  have h : HasFDerivAt (fun x' : R2 => (x', y)) (ContinuousLinearMap.inl ℝ R2 R2) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have := (hK.hasFDerivAt.comp x h).fderiv
  simp only [Function.comp_def] at this
  rw [this]
  simp

lemma slice_y (K : R2 × R2 → ℂ) (x y : R2) (hK : DifferentiableAt ℝ K (x, y)) (b : R2) :
    fderiv ℝ (fun y' => K (x, y')) y b = fderiv ℝ K (x, y) (0, b) := by
  have h : HasFDerivAt (fun y' : R2 => (x, y')) (ContinuousLinearMap.inr ℝ R2 R2) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have := (hK.hasFDerivAt.comp y h).fderiv
  simp only [Function.comp_def] at this
  rw [this]
  simp

lemma dd_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℂ) (x : X)
    (hf : ContDiffAt ℝ 2 f x) (a b : X) :
    fderiv ℝ (fun x' => fderiv ℝ f x' b) x a = fderiv ℝ (fderiv ℝ f) x a b := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const b)]
  simp

lemma comm (H : R2 × R2 → ℂ) (q : R2 × R2) (hH : ContDiffAt ℝ 2 H q) (u w : R2 × R2) :
    D u (D w H) q = D w (D u H) q := by
  show fderiv ℝ (fun x' => fderiv ℝ H x' w) q u = fderiv ℝ (fun x' => fderiv ℝ H x' u) q w
  rw [dd_eq H q hH, dd_eq H q hH]
  exact hH.isSymmSndFDerivAt (by simp) u w

lemma cd_D (H : R2 × R2 → ℂ) (q : R2 × R2) (n : ℕ) (hH : ContDiffAt ℝ (n + 1) H q)
    (w : R2 × R2) : ContDiffAt ℝ n (D w H) q :=
  (hH.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma second_slice (K : R2 × R2 → ℂ) (x0 y0 : R2) (hK : ContDiffAt ℝ 2 K (x0, y0)) (a b : R2) :
    fderiv ℝ (fderiv ℝ (fun x' => K (x', y0))) x0 a b = D (a, 0) (D (b, 0) K) (x0, y0) := by
  have hι : ContDiffAt ℝ 2 (fun x' : R2 => (x', y0)) x0 := contDiffAt_id.prodMk contDiffAt_const
  have hs : ContDiffAt ℝ 2 (fun x' => K (x', y0)) x0 := hK.comp x0 hι
  rw [← dd_eq _ x0 hs]
  have hev : ∀ᶠ q in 𝓝 (x0, y0), ContDiffAt ℝ 2 K q := hK.eventually (by simp)
  have hev' : ∀ᶠ x' in 𝓝 x0, ContDiffAt ℝ 2 K (x', y0) :=
    ((continuous_id.prodMk continuous_const).tendsto x0).eventually hev
  have heq : (fun x' => fderiv ℝ (fun x'' => K (x'', y0)) x' b) =ᶠ[𝓝 x0]
      fun x' => D (b, 0) K (x', y0) := by
    filter_upwards [hev'] with x' hx'
    exact slice_x K x' y0 (hx'.differentiableAt (by norm_num)) b
  rw [heq.fderiv_eq]
  exact slice_x (D (b, 0) K) x0 y0
    ((cd_D K _ 1 hK (b, 0)).differentiableAt (by norm_num)) a


noncomputable abbrev bb (i : Fin 2) : R2 := (EuclideanSpace.basisFun (Fin 2) ℝ) i

lemma lapA (K : R2 × R2 → ℂ) (x0 y0 : R2) (hK : ContDiffAt ℝ 2 K (x0, y0)) :
    Laplacian.laplacian (fun x' => K (x', y0)) x0 =
      D (bb 0, 0) (D (bb 0, 0) K) (x0, y0) + D (bb 1, 0) (D (bb 1, 0) K) (x0, y0) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  rw [Fin.sum_univ_two]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [second_slice K x0 y0 hK, second_slice K x0 y0 hK]

lemma comm3 (Fj : R2 × R2 → ℂ) (p : R2 × R2) (hF : ContDiffAt ℝ 3 Fj p) (u w : R2 × R2) :
    D u (D u (D w Fj)) p = D w (D u (D u Fj)) p := by
  have hev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 Fj q := (hF.of_le (by norm_num)).eventually (by simp)
  have heq : D u (D w Fj) =ᶠ[𝓝 p] D w (D u Fj) := by
    filter_upwards [hev] with q hq
    exact comm Fj q hq u w
  have h1 : D u (D u (D w Fj)) p = D u (D w (D u Fj)) p := by
    show fderiv ℝ (D u (D w Fj)) p u = fderiv ℝ (D w (D u Fj)) p u
    rw [heq.fderiv_eq]
  rw [h1]
  exact comm (D u Fj) p (cd_D Fj p 2 hF u) u w

end HPF

theorem solution (F : R2 → R2 → ℂ) (κ : ℂ) (W : Set (R2 × R2)) (hW : IsOpen W)
    (hF : ∀ p ∈ W, ContDiffAt ℝ 3 (fun q : R2 × R2 => F q.1 q.2) p)
    (hH : ∀ p ∈ W, Laplacian.laplacian (fun x' => F x' p.2) p.1 + κ * F p.1 p.2 = 0) :
    ∀ p ∈ W, ∀ v : R2,
      Laplacian.laplacian (fun x' => fderiv ℝ (fun y' => F x' y') p.2 v) p.1 +
        κ * fderiv ℝ (fun y' => F p.1 y') p.2 v = 0 := by
  rintro ⟨x0, y0⟩ hp v
  set Fj : R2 × R2 → ℂ := fun q => F q.1 q.2 with hFj
  set w : R2 × R2 := (0, v)
  have hp3 := hF _ hp
  have hWn : ∀ᶠ q in 𝓝 (x0, y0), q ∈ W ∧ ContDiffAt ℝ 3 Fj q := by
    filter_upwards [hW.mem_nhds hp] with q hq
    exact ⟨hq, hF q hq⟩
  -- left side
  have hev' : ∀ᶠ x' in 𝓝 x0, (x', y0) ∈ W ∧ ContDiffAt ℝ 3 Fj (x', y0) :=
    ((continuous_id.prodMk continuous_const).tendsto x0).eventually hWn
  have hg : (fun x' => fderiv ℝ (fun y' => F x' y') y0 v) =ᶠ[𝓝 x0]
      fun x' => HPF.D w Fj (x', y0) := by
    filter_upwards [hev'] with x' hx'
    exact HPF.slice_y Fj x' y0 (hx'.2.differentiableAt (by norm_num)) v
  simp only
  rw [(InnerProductSpace.laplacian_congr_nhds hg).eq_of_nhds, hg.eq_of_nhds,
    HPF.lapA (HPF.D w Fj) x0 y0 (HPF.cd_D Fj _ 2 hp3 w),
    HPF.comm3 Fj _ hp3, HPF.comm3 Fj _ hp3]
  -- right side
  set S : R2 × R2 → ℂ := fun q => HPF.D (HPF.bb 0, 0) (HPF.D (HPF.bb 0, 0) Fj) q +
    HPF.D (HPF.bb 1, 0) (HPF.D (HPF.bb 1, 0) Fj) q + κ * Fj q with hS
  have hevy : ∀ᶠ y' in 𝓝 y0, (x0, y') ∈ W ∧ ContDiffAt ℝ 3 Fj (x0, y') :=
    ((continuous_const.prodMk continuous_id).tendsto y0).eventually hWn
  have hz : (fun y' => S (x0, y')) =ᶠ[𝓝 y0] fun _ => (0 : ℂ) := by
    filter_upwards [hevy] with y' hy'
    have := hH _ hy'.1
    simp only at this
    rw [HPF.lapA Fj x0 y' (hy'.2.of_le (by norm_num))] at this
    simpa [hS] using this
  have hd0 : fderiv ℝ (fun y' => S (x0, y')) y0 v = 0 := by
    rw [hz.fderiv_eq]; simp
  have hA0 : DifferentiableAt ℝ (HPF.D (HPF.bb 0, 0) (HPF.D (HPF.bb 0, 0) Fj)) (x0, y0) :=
    (HPF.cd_D _ _ 1 (HPF.cd_D Fj _ 2 hp3 _) _).differentiableAt (by norm_num)
  have hA1 : DifferentiableAt ℝ (HPF.D (HPF.bb 1, 0) (HPF.D (HPF.bb 1, 0) Fj)) (x0, y0) :=
    (HPF.cd_D _ _ 1 (HPF.cd_D Fj _ 2 hp3 _) _).differentiableAt (by norm_num)
  have hFd : DifferentiableAt ℝ Fj (x0, y0) := hp3.differentiableAt (by norm_num)
  have hSd : DifferentiableAt ℝ S (x0, y0) := ((hA0.add hA1).add (hFd.const_mul κ))
  rw [HPF.slice_y S x0 y0 hSd v] at hd0
  have e : fderiv ℝ S (x0, y0) = fderiv ℝ (HPF.D (HPF.bb 0, 0) (HPF.D (HPF.bb 0, 0) Fj)) (x0, y0) +
      fderiv ℝ (HPF.D (HPF.bb 1, 0) (HPF.D (HPF.bb 1, 0) Fj)) (x0, y0) +
      κ • fderiv ℝ Fj (x0, y0) := by
    rw [hS]
    exact ((hA0.hasFDerivAt.add hA1.hasFDerivAt).add (hFd.hasFDerivAt.const_mul κ)).fderiv
  rw [e] at hd0
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at hd0
  simp only [HPF.D]
  linear_combination hd0
