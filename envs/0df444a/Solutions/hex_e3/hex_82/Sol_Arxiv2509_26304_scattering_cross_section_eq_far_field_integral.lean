-- Prove2me | solution 1 for Arxiv2509_26304.scattering_cross_section_eq_far_field_integral
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T06:11:54.823538+00:00
-- url     : https://prove2.me/submissions/0603e952-3a9a-4663-8845-86d18acd6b9e

import Mathlib
import Definitions.hex_f8.hex_c9.Def_Arxiv2509_26304_Basic

open Filter Topology MeasureTheory Set

noncomputable section

namespace SolPEC
open Arxiv2509_26304

/-! ### Polar coordinates and the Helmholtz equation -/

def U (u : ℝ × ℝ → ℂ) (s θ : ℝ) : ℂ := u (polarPoint s θ)

def Us (u : ℝ × ℝ → ℂ) (s θ : ℝ) : ℂ :=
  fderiv ℝ u (polarPoint s θ) (Real.cos θ, Real.sin θ)

def Uss (u : ℝ × ℝ → ℂ) (s θ : ℝ) : ℂ :=
  fderiv ℝ (fderiv ℝ u) (polarPoint s θ) (Real.cos θ, Real.sin θ) (Real.cos θ, Real.sin θ)

def Ut (u : ℝ × ℝ → ℂ) (s θ : ℝ) : ℂ :=
  fderiv ℝ u (polarPoint s θ) (-(s * Real.sin θ), s * Real.cos θ)

def Utt (u : ℝ × ℝ → ℂ) (s θ : ℝ) : ℂ :=
  fderiv ℝ (fderiv ℝ u) (polarPoint s θ) (-(s * Real.sin θ), s * Real.cos θ)
      (-(s * Real.sin θ), s * Real.cos θ) +
    fderiv ℝ u (polarPoint s θ) (-(s * Real.cos θ), -(s * Real.sin θ))

lemma polar_mem {R s θ : ℝ} (hR : 0 < R) (hs : R < s) :
    polarPoint s θ ∈ exteriorDisc (0, 0) R := by
  simp only [exteriorDisc, polarPoint, mem_ofPred_eq, sub_zero]
  have h1 : (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 = s ^ 2 := by
    have := Real.cos_sq_add_sin_sq θ
    linear_combination s ^ 2 * this
  rw [h1]; nlinarith

lemma isOpen_ext (R : ℝ) : IsOpen (exteriorDisc (0, 0) R) := by
  unfold exteriorDisc
  exact isOpen_lt continuous_const (by fun_prop)

lemma continuous_polar : Continuous (fun p : ℝ × ℝ => polarPoint p.1 p.2) := by
  unfold polarPoint; fun_prop

lemma hasDerivAt_polar_s (s θ : ℝ) :
    HasDerivAt (fun s => polarPoint s θ) (Real.cos θ, Real.sin θ) s := by
  unfold polarPoint
  exact ((hasDerivAt_id s).mul_const _ |>.congr_deriv (by simp)).prodMk
    ((hasDerivAt_id s).mul_const _ |>.congr_deriv (by simp))

lemma hasDerivAt_polar_t (s θ : ℝ) :
    HasDerivAt (fun θ => polarPoint s θ) (-(s * Real.sin θ), s * Real.cos θ) θ := by
  unfold polarPoint
  exact ((Real.hasDerivAt_cos θ).const_mul s |>.congr_deriv (by ring)).prodMk
    ((Real.hasDerivAt_sin θ).const_mul s)

lemma hasDerivAt_vec_t (s θ : ℝ) :
    HasDerivAt (fun θ => ((-(s * Real.sin θ), s * Real.cos θ) : ℝ × ℝ))
      (-(s * Real.cos θ), -(s * Real.sin θ)) θ := by
  exact (((Real.hasDerivAt_sin θ).const_mul s).neg).prodMk
    ((Real.hasDerivAt_cos θ).const_mul s |>.congr_deriv (by ring))

section
variable {k R : ℝ} {u : ℝ × ℝ → ℂ}

lemma cdAt (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u) {p : ℝ × ℝ}
    (hp : p ∈ exteriorDisc (0, 0) R) : ContDiffAt ℝ 2 u p :=
  hu.1.contDiffAt ((isOpen_ext R).mem_nhds hp)

lemma hasFDeriv1 (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u) {p : ℝ × ℝ}
    (hp : p ∈ exteriorDisc (0, 0) R) : HasFDerivAt u (fderiv ℝ u p) p :=
  ((cdAt hu hp).differentiableAt (by norm_num)).hasFDerivAt

lemma hasFDeriv2 (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u) {p : ℝ × ℝ}
    (hp : p ∈ exteriorDisc (0, 0) R) :
    HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p := by
  have h := (cdAt hu hp).fderiv_right (m := 1) (by norm_num)
  exact (h.differentiableAt (by norm_num)).hasFDerivAt

lemma cont0 (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u) :
    ContinuousOn u (exteriorDisc (0, 0) R) := hu.1.continuousOn

lemma cont1 (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u) :
    ContinuousOn (fderiv ℝ u) (exteriorDisc (0, 0) R) :=
  hu.1.continuousOn_fderiv_of_isOpen (isOpen_ext R) (by norm_num)

lemma cont2 (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u) :
    ContinuousOn (fderiv ℝ (fderiv ℝ u)) (exteriorDisc (0, 0) R) :=
  (hu.1.fderiv_of_isOpen (m := 1) (isOpen_ext R) (by norm_num)).continuousOn_fderiv_of_isOpen
    (isOpen_ext R) le_rfl

end

section
variable {k R : ℝ} {u : ℝ × ℝ → ℂ}
variable (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u) (hR : 0 < R)
include hu hR

lemma hasDerivAt_U_s {s : ℝ} (hs : R < s) (θ : ℝ) :
    HasDerivAt (fun s => U u s θ) (Us u s θ) s :=
  (hasFDeriv1 hu (polar_mem (θ := θ) hR hs)).comp_hasDerivAt (f := fun s => polarPoint s θ) s (hasDerivAt_polar_s s θ)

lemma hasDerivAt_Us_s {s : ℝ} (hs : R < s) (θ : ℝ) :
    HasDerivAt (fun s => Us u s θ) (Uss u s θ) s := by
  have h1 := (hasFDeriv2 hu (polar_mem (θ := θ) hR hs)).comp_hasDerivAt (f := fun s => polarPoint s θ) s (hasDerivAt_polar_s s θ)
  have h2 := h1.clm_apply (hasDerivAt_const s ((Real.cos θ, Real.sin θ) : ℝ × ℝ))
  simpa [Us, Uss] using h2

lemma hasDerivAt_U_t {s : ℝ} (hs : R < s) (θ : ℝ) :
    HasDerivAt (fun θ => U u s θ) (Ut u s θ) θ :=
  (hasFDeriv1 hu (polar_mem (θ := θ) hR hs)).comp_hasDerivAt (f := fun θ => polarPoint s θ) θ (hasDerivAt_polar_t s θ)

lemma hasDerivAt_Ut_t {s : ℝ} (hs : R < s) (θ : ℝ) :
    HasDerivAt (fun θ => Ut u s θ) (Utt u s θ) θ := by
  have h1 := (hasFDeriv2 hu (polar_mem (θ := θ) hR hs)).comp_hasDerivAt (f := fun θ => polarPoint s θ) θ (hasDerivAt_polar_t s θ)
  have h2 := h1.clm_apply (hasDerivAt_vec_t s θ)
  simpa [Ut, Utt] using h2

lemma mapsTo_polar : MapsTo (fun p : ℝ × ℝ => polarPoint p.1 p.2) {p | R < p.1}
    (exteriorDisc (0, 0) R) := fun p hp => polar_mem hR hp

lemma contOn_U : ContinuousOn (Function.uncurry (U u)) {p : ℝ × ℝ | R < p.1} :=
  (cont0 hu).comp continuous_polar.continuousOn (mapsTo_polar hu hR)

lemma contOn_D1 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ u (polarPoint p.1 p.2))
    {p : ℝ × ℝ | R < p.1} :=
  (cont1 hu).comp continuous_polar.continuousOn (mapsTo_polar hu hR)

lemma contOn_D2 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ u) (polarPoint p.1 p.2))
    {p : ℝ × ℝ | R < p.1} :=
  (cont2 hu).comp continuous_polar.continuousOn (mapsTo_polar hu hR)

lemma contOn_Us : ContinuousOn (Function.uncurry (Us u)) {p : ℝ × ℝ | R < p.1} := by
  have := (contOn_D1 hu hR).clm_apply
    (g := fun p : ℝ × ℝ => ((Real.cos p.2, Real.sin p.2) : ℝ × ℝ)) (by fun_prop)
  exact this

lemma contOn_Uss : ContinuousOn (Function.uncurry (Uss u)) {p : ℝ × ℝ | R < p.1} := by
  have := ((contOn_D2 hu hR).clm_apply
    (g := fun p : ℝ × ℝ => ((Real.cos p.2, Real.sin p.2) : ℝ × ℝ)) (by fun_prop)).clm_apply
    (g := fun p : ℝ × ℝ => ((Real.cos p.2, Real.sin p.2) : ℝ × ℝ)) (by fun_prop)
  exact this

lemma contOn_Ut : ContinuousOn (Function.uncurry (Ut u)) {p : ℝ × ℝ | R < p.1} := by
  have := (contOn_D1 hu hR).clm_apply
    (g := fun p : ℝ × ℝ => ((-(p.1 * Real.sin p.2), p.1 * Real.cos p.2) : ℝ × ℝ)) (by fun_prop)
  exact this

lemma contOn_Utt : ContinuousOn (Function.uncurry (Utt u)) {p : ℝ × ℝ | R < p.1} := by
  have h1 := ((contOn_D2 hu hR).clm_apply
    (g := fun p : ℝ × ℝ => ((-(p.1 * Real.sin p.2), p.1 * Real.cos p.2) : ℝ × ℝ))
    (by fun_prop)).clm_apply
    (g := fun p : ℝ × ℝ => ((-(p.1 * Real.sin p.2), p.1 * Real.cos p.2) : ℝ × ℝ)) (by fun_prop)
  have h2 := (contOn_D1 hu hR).clm_apply
    (g := fun p : ℝ × ℝ => ((-(p.1 * Real.cos p.2), -(p.1 * Real.sin p.2)) : ℝ × ℝ))
    (by fun_prop)
  exact h1.add h2

/-- partial derivative identification -/
lemma partialX_eq {q : ℝ × ℝ} (hq : q ∈ exteriorDisc (0, 0) R) :
    partialX u q = fderiv ℝ u q (1, 0) := by
  have h : HasDerivAt (fun x : ℝ => ((x, q.2) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const _ _)
  have := (hasFDeriv1 hu hq).comp_hasDerivAt (f := fun x : ℝ => ((x, q.2) : ℝ × ℝ)) q.1 h
  exact this.deriv

lemma partialY_eq {q : ℝ × ℝ} (hq : q ∈ exteriorDisc (0, 0) R) :
    partialY u q = fderiv ℝ u q (0, 1) := by
  have h : HasDerivAt (fun y : ℝ => ((q.1, y) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) q.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id q.2)
  have := (hasFDeriv1 hu hq).comp_hasDerivAt (f := fun y : ℝ => ((q.1, y) : ℝ × ℝ)) q.2 h
  exact this.deriv

lemma lap_eq {p : ℝ × ℝ} (hp : p ∈ exteriorDisc (0, 0) R) :
    laplacian2 u p = fderiv ℝ (fderiv ℝ u) p (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ u) p (0, 1) (0, 1) := by
  have ho := (isOpen_ext R).mem_nhds hp
  unfold laplacian2
  congr 1
  · have h : HasDerivAt (fun x : ℝ => ((x, p.2) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
    have h2 := ((hasFDeriv2 hu hp).comp_hasDerivAt (f := fun x : ℝ => ((x, p.2) : ℝ × ℝ)) p.1
      h).clm_apply
      (hasDerivAt_const p.1 ((1, 0) : ℝ × ℝ))
    have hev : (fun x : ℝ => partialX u (x, p.2)) =ᶠ[𝓝 p.1]
        (fun x => fderiv ℝ u (x, p.2) (1, 0)) := by
      have : ∀ᶠ x in 𝓝 p.1, ((x, p.2) : ℝ × ℝ) ∈ exteriorDisc (0, 0) R :=
        h.continuousAt.preimage_mem_nhds (by simpa using ho)
      filter_upwards [this] with x hx
      exact partialX_eq hu hR hx
    have := (h2.congr_of_eventuallyEq hev).deriv
    simpa [partialX] using this
  · have h : HasDerivAt (fun y : ℝ => ((p.1, y) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2)
    have h2 := ((hasFDeriv2 hu hp).comp_hasDerivAt (f := fun y : ℝ => ((p.1, y) : ℝ × ℝ)) p.2
      h).clm_apply
      (hasDerivAt_const p.2 ((0, 1) : ℝ × ℝ))
    have hev : (fun y : ℝ => partialY u (p.1, y)) =ᶠ[𝓝 p.2]
        (fun y => fderiv ℝ u (p.1, y) (0, 1)) := by
      have : ∀ᶠ y in 𝓝 p.2, ((p.1, y) : ℝ × ℝ) ∈ exteriorDisc (0, 0) R :=
        h.continuousAt.preimage_mem_nhds (by simpa using ho)
      filter_upwards [this] with y hy
      exact partialY_eq hu hR hy
    have := (h2.congr_of_eventuallyEq hev).deriv
    simpa [partialY] using this

lemma polar_helmholtz {s : ℝ} (hs : R < s) (θ : ℝ) :
    Uss u s θ + Us u s θ / s + Utt u s θ / s ^ 2 + (k : ℂ) ^ 2 * U u s θ = 0 := by
  have hp := polar_mem (θ := θ) hR hs
  have hsym := (cdAt hu hp).isSymmSndFDerivAt (by simp)
  have hH := hu.2 _ hp
  rw [lap_eq hu hR hp] at hH
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by linarith)
  have dec : ∀ a b : ℝ, ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by
    intro a b; ext <;> simp
  have h12 := hsym.eq ((1, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ)
  simp only [Uss, Us, Utt, U]
  rw [dec (Real.cos θ), dec (-(s * Real.sin θ)), dec (-(s * Real.cos θ))]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    Complex.real_smul]
  generalize fderiv ℝ (fderiv ℝ u) (polarPoint s θ) (1, 0) (1, 0) = a11 at *
  generalize fderiv ℝ (fderiv ℝ u) (polarPoint s θ) (0, 1) (0, 1) = a22 at *
  generalize fderiv ℝ (fderiv ℝ u) (polarPoint s θ) (1, 0) (0, 1) = a21 at *
  generalize fderiv ℝ (fderiv ℝ u) (polarPoint s θ) (0, 1) (1, 0) = a12 at *
  generalize fderiv ℝ u (polarPoint s θ) (1, 0) = d1 at *
  generalize fderiv ℝ u (polarPoint s θ) (0, 1) = d2 at *
  have hcs' : Complex.cos θ ^ 2 + Complex.sin θ ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  push_cast
  field_simp
  linear_combination (s : ℂ) * hH + (s : ℂ) * (a11 + a22) * hcs'
end

/-! ### Parametric integrals over `θ ∈ [-π, π]` -/
section param
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {R : ℝ} {g g' : ℝ → ℝ → E}

lemma cont_slice (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) {p : ℝ × ℝ | R < p.1}) {x : ℝ}
    (hx : R < x) : Continuous (g x) :=
  hg.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => hx)

lemma cont_param (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) {p : ℝ × ℝ | R < p.1}) :
    ContinuousOn (fun s => ∫ θ in (-Real.pi)..Real.pi, g s θ) (Ioi R) := by
  intro s0 hs0
  have hs0' : R < s0 := hs0
  set c := (R + s0) / 2
  have hc : Continuous (Function.uncurry fun s θ => g (max s c) θ) :=
    hg.comp_continuous (by fun_prop : Continuous fun p : ℝ × ℝ => (max p.1 c, p.2))
      (fun p => show R < max p.1 c from lt_max_of_lt_right (by simp only [c]; linarith))
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc
    (-Real.pi) Real.pi
  apply ContinuousAt.continuousWithinAt
  have heq : (fun s => ∫ θ in (-Real.pi)..Real.pi, g (max s c) θ) =ᶠ[𝓝 s0]
      fun s => ∫ θ in (-Real.pi)..Real.pi, g s θ := by
    filter_upwards [Ioi_mem_nhds (show c < s0 by simp only [c]; linarith)] with s hs
    rw [max_eq_left (le_of_lt hs)]
  exact h1.continuousAt.congr heq

lemma deriv_param (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) {p : ℝ × ℝ | R < p.1})
    (hg' : ContinuousOn (fun p : ℝ × ℝ => g' p.1 p.2) {p : ℝ × ℝ | R < p.1})
    (hd : ∀ s, R < s → ∀ θ, HasDerivAt (fun s => g s θ) (g' s θ) s) {s0 : ℝ} (hs0 : R < s0) :
    HasDerivAt (fun s => ∫ θ in (-Real.pi)..Real.pi, g s θ)
      (∫ θ in (-Real.pi)..Real.pi, g' s0 θ) s0 := by
  set δ := (s0 - R) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hK : IsCompact (Metric.closedBall s0 δ ×ˢ Icc (-Real.pi) Real.pi) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hKsub : Metric.closedBall s0 δ ×ˢ Icc (-Real.pi) Real.pi ⊆ {p : ℝ × ℝ | R < p.1} := by
    rintro ⟨x, t⟩ ⟨hx, -⟩
    simp only [Metric.mem_closedBall, Real.dist_eq] at hx
    show R < x
    have := (abs_le.1 hx).1
    simp only [δ] at this; linarith
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg'.mono hKsub)
  have hball : ∀ x ∈ Metric.ball s0 δ, R < x := by
    intro x hx
    simp only [Metric.mem_ball, Real.dist_eq] at hx
    have := (abs_lt.1 hx).1
    simp only [δ] at this; linarith
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball s0 δ) (bound := fun _ => M) (Metric.ball_mem_nhds _ hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds s0 hδ] with x hx
    exact (cont_slice hg (hball x hx)).aestronglyMeasurable
  · exact (cont_slice hg hs0).intervalIntegrable _ _
  · exact (cont_slice hg' hs0).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ht x hx => ?_)
    apply hM (x, t)
    refine ⟨Metric.ball_subset_closedBall hx, ?_⟩
    have := uIoc_subset_uIcc ht
    rwa [uIcc_of_le (by linarith [Real.pi_pos])] at this
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun t _ x hx => hd x (hball x hx) t)

end param

/-! ### The flux identity -/
def fluxDensity (k : ℝ) (u : ℝ × ℝ → ℂ) (s θ : ℝ) : ℝ :=
  s * ‖Us u s θ‖ ^ 2 + ‖Ut u s θ‖ ^ 2 / s - k ^ 2 * s * ‖U u s θ‖ ^ 2

section flux
variable {k R : ℝ} {u : ℝ × ℝ → ℂ}
variable (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u) (hR : 0 < R)
include hu hR

lemma U_per (s : ℝ) : U u s Real.pi = U u s (-Real.pi) := by
  simp [U, polarPoint, Real.cos_neg, Real.sin_neg]

lemma Ut_per (s : ℝ) : Ut u s Real.pi = Ut u s (-Real.pi) := by
  simp [Ut, polarPoint, Real.cos_neg, Real.sin_neg]

lemma cU : ContinuousOn (fun p : ℝ × ℝ => U u p.1 p.2) {p : ℝ × ℝ | R < p.1} := contOn_U hu hR
lemma cUs : ContinuousOn (fun p : ℝ × ℝ => Us u p.1 p.2) {p : ℝ × ℝ | R < p.1} := contOn_Us hu hR
lemma cUss : ContinuousOn (fun p : ℝ × ℝ => Uss u p.1 p.2) {p : ℝ × ℝ | R < p.1} :=
  contOn_Uss hu hR
lemma cUt : ContinuousOn (fun p : ℝ × ℝ => Ut u p.1 p.2) {p : ℝ × ℝ | R < p.1} := contOn_Ut hu hR
lemma cUtt : ContinuousOn (fun p : ℝ × ℝ => Utt u p.1 p.2) {p : ℝ × ℝ | R < p.1} :=
  contOn_Utt hu hR

/-- integration by parts in `θ` -/
lemma ibp_theta {s : ℝ} (hs : R < s) :
    ∫ θ in (-Real.pi)..Real.pi, (star (U u s θ) * Utt u s θ + star (Ut u s θ) * Ut u s θ) = 0 := by
  have hUt := cont_slice (cUt hu hR) hs
  have hUtt := cont_slice (cUtt hu hR) hs
  have hU := cont_slice (cU hu hR) hs
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -Real.pi) (b := Real.pi) (u := fun θ => star (U u s θ)) (v := fun θ => Ut u s θ)
    (u' := fun θ => star (Ut u s θ)) (v' := fun θ => Utt u s θ)
    (fun θ _ => (hasDerivAt_U_t hu hR hs θ).star) (fun θ _ => hasDerivAt_Ut_t hu hR hs θ)
    ((continuous_star.comp hUt).intervalIntegrable _ _) (hUtt.intervalIntegrable _ _)
  have i1 : IntervalIntegrable (fun θ => star (U u s θ) * Utt u s θ) volume (-Real.pi) Real.pi :=
    ((continuous_star.comp hU).mul hUtt).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => star (Ut u s θ) * Ut u s θ) volume (-Real.pi) Real.pi :=
    ((continuous_star.comp hUt).mul hUt).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2, h, U_per hu hR, Ut_per hu hR]
  ring


lemma hasDerivAt_Q {s0 : ℝ} (hs0 : R < s0) :
    HasDerivAt (fun s : ℝ => ∫ θ in (-Real.pi)..Real.pi, (s : ℂ) * star (U u s θ) * Us u s θ)
      (((∫ θ in (-Real.pi)..Real.pi, fluxDensity k u s0 θ : ℝ)) : ℂ) s0 := by
  have hU := cU hu hR; have hUs := cUs hu hR; have hUss := cUss hu hR
  have hd := deriv_param (R := R)
    (g := fun (s θ : ℝ) => (s : ℂ) * star (U u s θ) * Us u s θ)
    (g' := fun (s θ : ℝ) => star (U u s θ) * Us u s θ + (s : ℂ) * star (Us u s θ) * Us u s θ +
      (s : ℂ) * star (U u s θ) * Uss u s θ)
    (by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) {p : ℝ × ℝ | R < p.1} := by fun_prop
      exact (h1.mul hU.star).mul hUs)
    (by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) {p : ℝ × ℝ | R < p.1} := by fun_prop
      exact ((hU.star.mul hUs).add ((h1.mul hUs.star).mul hUs)).add ((h1.mul hU.star).mul hUss))
    (by
      intro s hs θ
      have a : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := by
        simpa using (hasDerivAt_id s).ofReal_comp
      have b : HasDerivAt (fun x => star (U u x θ)) (star (Us u s θ)) s :=
        (hasDerivAt_U_s hu hR hs θ).star
      have h1 := (a.mul b).mul (hasDerivAt_Us_s hu hR hs θ)
      exact h1.congr_deriv (by simp only [Pi.mul_apply]; ring))
    hs0
  refine hd.congr_deriv ?_
  have hs0' : (s0 : ℂ) ≠ 0 := by exact_mod_cast (show s0 ≠ 0 by linarith)
  have hpt : ∀ θ, star (U u s0 θ) * Us u s0 θ + (s0 : ℂ) * star (Us u s0 θ) * Us u s0 θ +
      (s0 : ℂ) * star (U u s0 θ) * Uss u s0 θ =
      ((fluxDensity k u s0 θ : ℝ) : ℂ) - (1 / (s0 : ℂ)) *
        (star (U u s0 θ) * Utt u s0 θ + star (Ut u s0 θ) * Ut u s0 θ) := by
    intro θ
    have hh := polar_helmholtz hu hR hs0 θ
    have e1 : star (Us u s0 θ) * Us u s0 θ = ((‖Us u s0 θ‖ : ℂ) ^ 2) :=
      Complex.conj_mul' _
    have e2 : star (Ut u s0 θ) * Ut u s0 θ = ((‖Ut u s0 θ‖ : ℂ) ^ 2) :=
      Complex.conj_mul' _
    have e3 : star (U u s0 θ) * U u s0 θ = ((‖U u s0 θ‖ : ℂ) ^ 2) :=
      Complex.conj_mul' _
    have hUss' : Uss u s0 θ = -(Us u s0 θ / s0 + Utt u s0 θ / s0 ^ 2 + (k : ℂ) ^ 2 * U u s0 θ) := by
      linear_combination hh
    simp only [fluxDensity]
    push_cast
    rw [← e1, ← e2, ← e3, hUss']
    field_simp
    ring
  rw [intervalIntegral.integral_congr (fun θ _ => hpt θ)]
  have hc1 : Continuous fun θ => ((fluxDensity k u s0 θ : ℝ) : ℂ) := by
    have := cont_slice hU hs0; have := cont_slice hUs hs0; have := cont_slice (cUt hu hR) hs0
    simp only [fluxDensity]; fun_prop
  have hc2 : Continuous fun θ => star (U u s0 θ) * Utt u s0 θ + star (Ut u s0 θ) * Ut u s0 θ := by
    have := cont_slice hU hs0; have := cont_slice (cUtt hu hR) hs0
    have := cont_slice (cUt hu hR) hs0
    fun_prop
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    ((hc2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    ibp_theta hu hR hs0, intervalIntegral.integral_ofReal]
  ring
end flux

def Q (u : ℝ × ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi, (s : ℂ) * star (U u s θ) * Us u s θ

section flux2
variable {k R : ℝ} {u : ℝ × ℝ → ℂ}
variable (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u) (hR : 0 < R)
include hu hR

lemma hasDerivAt_Qre {s0 : ℝ} (hs0 : R < s0) :
    HasDerivAt (fun s => (Q u s).re) (∫ θ in (-Real.pi)..Real.pi, fluxDensity k u s0 θ) s0 := by
  have h := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt s0 (hasDerivAt_Q hu hR hs0)
  exact h

lemma hasDerivAt_Qim {s0 : ℝ} (hs0 : R < s0) :
    HasDerivAt (fun s => (Q u s).im) 0 s0 := by
  have h := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt s0 (hasDerivAt_Q hu hR hs0)
  have h0 : Complex.imCLM (((∫ θ in (-Real.pi)..Real.pi, fluxDensity k u s0 θ : ℝ)) : ℂ) = 0 := by
    simp
  rw [h0] at h
  exact h

lemma Qim_const {a b : ℝ} (ha : R < a) (hb : R < b) : (Q u b).im = (Q u a).im := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (Q u s).im)
    (f' := fun _ => (0 : ℝ)) (a := a) (b := b) (fun x hx => hasDerivAt_Qim hu hR (by
      rcases le_total a b with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1])) intervalIntegrable_const
  simp at h; linarith

lemma Us_eq_deriv {s : ℝ} (hs : R < s) (θ : ℝ) :
    deriv (fun s : ℝ => u (polarPoint s θ)) s = Us u s θ :=
  (hasDerivAt_U_s hu hR hs θ).deriv

lemma scatteredPower_eq (eta0 : ℝ) {r : ℝ} (hr : R < r) :
    scatteredPower eta0 k u r = eta0 / (2 * k) * (Q u r).im := by
  unfold scatteredPower Q
  have hc : Continuous fun θ => (r : ℂ) * star (U u r θ) * Us u r θ := by
    have := cont_slice (cU hu hR) hr; have := cont_slice (cUs hu hR) hr; fun_prop
  have him : (∫ θ in (-Real.pi)..Real.pi, (r : ℂ) * star (U u r θ) * Us u r θ).im =
      ∫ θ in (-Real.pi)..Real.pi, ((r : ℂ) * star (U u r θ) * Us u r θ).im :=
    (Complex.imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)).symm
  rw [him, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  simp only [Us_eq_deriv hu hR hr θ]
  have : (r : ℂ) * star (U u r θ) * Us u r θ = (r : ℂ) * ((starRingEnd ℂ) (U u r θ) * Us u r θ) := by
    rw [mul_assoc]; rfl
  rw [this, Complex.im_ofReal_mul]
  simp only [U]; ring
end flux2

lemma incident_eq (eta0 k α : ℝ) (heta0 : 0 < eta0) :
    incidentPowerDensity eta0 k α (0, 0) = eta0 / 2 := by
  unfold incidentPowerDensity timeAvgPoynting planeWaveEVec planeWaveHVec planeWaveH
  simp [Fin.sum_univ_three, cross_apply]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_re]
  rw [show (2⁻¹ * (eta0 * Real.cos α)) ^ 2 + (2⁻¹ * (eta0 * Real.sin α)) ^ 2 = (eta0 / 2) ^ 2 by
    have := Real.cos_sq_add_sin_sq α; linear_combination (eta0 / 2) ^ 2 * this]
  exact Real.sqrt_sq (by linarith)

/-! ### Cut-off polynomial -/
def ψ (L s : ℝ) : ℝ := (s - L) * (2 * L - s) / L ^ 2
def ψ' (L s : ℝ) : ℝ := (3 * L - 2 * s) / L ^ 2

lemma hasDerivAt_ψ (L s : ℝ) : HasDerivAt (ψ L) (ψ' L s) s := by
  unfold ψ ψ'
  have h := (((hasDerivAt_id s).sub_const L).mul ((hasDerivAt_id s).const_sub (2 * L))).div_const
    (L ^ 2)
  exact h.congr_deriv (by simp; ring)

lemma ψ_L (L : ℝ) : ψ L L = 0 := by simp [ψ]
lemma ψ_2L (L : ℝ) : ψ L (2 * L) = 0 := by simp [ψ]

lemma ψ_bounds {L s : ℝ} (hL : 0 < L) (hs : s ∈ Icc L (2 * L)) :
    0 ≤ ψ L s ∧ ψ L s ≤ 1 / 4 ∧ |ψ' L s| ≤ 1 / L := by
  obtain ⟨h1, h2⟩ := hs
  have hL2 : 0 < L ^ 2 := by positivity
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) hL2.le, ?_, ?_⟩
  · rw [ψ, div_le_iff₀ hL2]; nlinarith [sq_nonneg (s - 3 * L / 2)]
  · have ha : |3 * L - 2 * s| ≤ L := abs_le.2 ⟨by linarith, by linarith⟩
    rw [ψ', abs_div, abs_of_pos hL2, div_le_div_iff₀ hL2 hL]
    nlinarith

lemma int_ψsq {L : ℝ} (hL : 0 < L) : ∫ s in L..2 * L, ψ L s ^ 2 = L / 30 := by
  have hG : ∀ x ∈ uIcc L (2 * L), HasDerivAt
      (fun s => (L ^ 2 * (s - L) ^ 3 / 3 - L * (s - L) ^ 4 / 2 + (s - L) ^ 5 / 5) / L ^ 4)
      (ψ L x ^ 2) x := by
    intro x _
    have h := ((((((hasDerivAt_id x).sub_const L).pow 3).const_mul (L ^ 2)).div_const 3).sub
      (((((hasDerivAt_id x).sub_const L).pow 4).const_mul L).div_const 2)).add
      ((((hasDerivAt_id x).sub_const L).pow 5).div_const 5) |>.div_const (L ^ 4)
    refine h.congr_deriv ?_
    simp only [ψ, id]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG]
  · field_simp; ring
  · apply Continuous.intervalIntegrable; unfold ψ; fun_prop

/-! ### Far field -/
def P (k : ℝ) (F : ℝ → ℂ) (s θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) / ((Real.sqrt s : ℝ) : ℂ) * F θ

lemma norm_expI (k s : ℝ) : ‖Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))‖ = 1 := by
  rw [show Complex.I * (k : ℂ) * (s : ℂ) = ((k * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_P (k : ℝ) (F : ℝ → ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    ‖P k F s θ‖ = ‖F θ‖ / Real.sqrt s := by
  rw [P, norm_mul, norm_div, norm_expI, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

lemma rpow_eq {r : ℝ} (hr : 0 < r) : r ^ (-(3 : ℝ) / 2) = 1 / (r * Real.sqrt r) := by
  rw [show -(3 : ℝ) / 2 = -(1 + 1 / 2) by norm_num, Real.rpow_neg hr.le, Real.rpow_add hr,
    Real.rpow_one, Real.sqrt_eq_rpow]
  exact (one_div _).symm

lemma ff_bound {k : ℝ} {u : ℝ × ℝ → ℂ} {F : ℝ → ℂ} (hF : HasFarFieldAmplitude k u F) :
    ∃ C R₀ : ℝ, 0 < R₀ ∧ 0 ≤ C ∧ ∀ r : ℝ, R₀ ≤ r → ∀ θ : ℝ,
      ‖U u r θ - P k F r θ‖ ≤ C / (r * Real.sqrt r) := by
  obtain ⟨C, R₀, hR₀, h⟩ := hF
  have hC : 0 ≤ C := by
    have := h R₀ le_rfl 0
    rw [rpow_eq hR₀] at this
    have h2 : 0 ≤ C * (1 / (R₀ * Real.sqrt R₀)) := (norm_nonneg _).trans this
    have h3 : 0 < 1 / (R₀ * Real.sqrt R₀) := by positivity
    exact nonneg_of_mul_nonneg_left h2 h3
  refine ⟨C, R₀, hR₀, hC, fun r hr θ => ?_⟩
  have := h r hr θ
  rw [rpow_eq (by linarith)] at this
  simpa [U, P, div_eq_mul_one_div C] using this

lemma F_cont {k R : ℝ} {u : ℝ × ℝ → ℂ} (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u)
    (hR : 0 < R) {F : ℝ → ℂ} (hF : HasFarFieldAmplitude k u F) : Continuous F := by
  obtain ⟨C, R₀, hR₀, hC, h⟩ := ff_bound hF
  let f : ℕ → ℝ → ℂ := fun n θ =>
    Complex.exp (-(Complex.I * (k : ℂ) * (n : ℝ))) * ((Real.sqrt n : ℝ) : ℂ) * U u n θ
  have hT : TendstoUniformly f F atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max R₀ (C / ε))
    filter_upwards [eventually_ge_atTop N] with n hn θ
    have hn' : (max R₀ (C / ε)) < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have hnR : R₀ ≤ (n : ℝ) := le_trans (le_max_left _ _) hn'.le
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hR₀ hnR
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
    have key : F θ - f n θ = Complex.exp (-(Complex.I * (k : ℂ) * (n : ℝ))) *
        ((Real.sqrt n : ℝ) : ℂ) * (P k F n θ - U u n θ) := by
      simp only [f, P]
      have hs0 : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
      field_simp
      have hE : Complex.exp (-(Complex.I * (k : ℂ) * ((n : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * ((n : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination (-(F θ)) * hE
    rw [dist_eq_norm, key, norm_mul, norm_mul, norm_sub_rev]
    have he : ‖Complex.exp (-(Complex.I * (k : ℂ) * ((n : ℝ) : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (k : ℂ) * ((n : ℝ) : ℂ)) = Complex.I * ((-k : ℝ) : ℂ) * ((n : ℝ) : ℂ)
        by push_cast; ring]
      exact norm_expI _ _
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq, one_mul]
    calc Real.sqrt n * ‖U u n θ - P k F n θ‖ ≤ Real.sqrt n * (C / (n * Real.sqrt n)) :=
          mul_le_mul_of_nonneg_left (h n hnR θ) hsq.le
      _ = C / n := by field_simp
      _ < ε := by
          rw [div_lt_iff₀ hnpos]
          have := (div_lt_iff₀ hε).1 (lt_of_le_of_lt (le_max_right _ _) hn')
          linarith
  refine hT.continuous (Filter.Eventually.frequently ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : R < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have := cont_slice (cU hu hR) hnR
  simp only [f]
  fun_prop

def Kf (u : ℝ × ℝ → ℂ) (s : ℝ) : ℝ := ∫ θ in (-Real.pi)..Real.pi, s * ‖Us u s θ‖ ^ 2

section asym
variable {k R : ℝ} {u : ℝ × ℝ → ℂ}
variable (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u) (hR : 0 < R)
variable {F : ℝ → ℂ} {C CF R1 : ℝ}
  (hR1 : R < R1) (h1R1 : 1 ≤ R1) (hC : 0 ≤ C) (hCF : 0 ≤ CF)
  (hFb : ∀ θ ∈ Icc (-Real.pi) Real.pi, ‖F θ‖ ≤ CF)
  (hρ : ∀ s, R1 ≤ s → ∀ θ, ‖U u s θ - P k F s θ‖ ≤ C / (s * Real.sqrt s))
include hu hR hR1 h1R1 hC hCF hFb hρ

omit hu hR hR1 in
lemma U_bound {s : ℝ} (hs : R1 ≤ s) {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    s * ‖U u s θ‖ ^ 2 ≤ (CF + C) ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
  have h1 : ‖U u s θ‖ ≤ ‖P k F s θ‖ + C / (s * Real.sqrt s) := by
    have := norm_le_insert' (U u s θ) (P k F s θ)
    linarith [hρ s hs θ]
  rw [norm_P k F hs0] at h1
  have h2 : ‖U u s θ‖ * Real.sqrt s ≤ CF + C := by
    have e : (‖F θ‖ / Real.sqrt s + C / (s * Real.sqrt s)) * Real.sqrt s = ‖F θ‖ + C / s := by
      field_simp
    have h3 : C / s ≤ C := div_le_self hC (by linarith)
    calc ‖U u s θ‖ * Real.sqrt s ≤ (‖F θ‖ / Real.sqrt s + C / (s * Real.sqrt s)) * Real.sqrt s :=
          mul_le_mul_of_nonneg_right h1 hsq.le
      _ ≤ CF + C := by rw [e]; linarith [hFb θ hθ]
  have h4 : 0 ≤ ‖U u s θ‖ * Real.sqrt s := by positivity
  calc s * ‖U u s θ‖ ^ 2 = (‖U u s θ‖ * Real.sqrt s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hs0.le]; ring
    _ ≤ (CF + C) ^ 2 := pow_le_pow_left₀ h4 h2 2

omit hR1 h1R1 hC hCF hFb hρ in
lemma contOn_s {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) {p | R < p.1})
    {L : ℝ} (hL : R < L) :
    ContinuousOn (fun s => ∫ θ in (-Real.pi)..Real.pi, g s θ) (uIcc L (2 * L)) := by
  refine (cont_param hg).mono ?_
  intro x hx
  rw [uIcc_of_le (by linarith)] at hx
  exact lt_of_lt_of_le hL hx.1

lemma energy {L : ℝ} (hL : R1 ≤ L) :
    ∫ s in L..2 * L, ψ L s ^ 2 * Kf u s ≤
      4 * Real.pi * (CF + C) ^ 2 * (k ^ 2 / 16 + 2) * L := by
  have hL0 : 0 < L := by linarith
  have hRL : R < L := by linarith
  have hIcc : ∀ s ∈ Icc L (2 * L), R < s ∧ R1 ≤ s := fun s hs => ⟨by linarith [hs.1], by
    linarith [hs.1]⟩
  have huI : uIcc L (2 * L) = Icc L (2 * L) := uIcc_of_le (by linarith)
  set W' : ℝ → ℝ := fun s => 2 * ψ L s * ψ' L s * (Q u s).re +
    ψ L s ^ 2 * ∫ θ in (-Real.pi)..Real.pi, fluxDensity k u s θ
  have hderiv : ∀ x ∈ uIcc L (2 * L),
      HasDerivAt (fun s => ψ L s ^ 2 * (Q u s).re) (W' x) x := by
    intro x hx
    rw [huI] at hx
    have h := ((hasDerivAt_ψ L x).pow 2).mul (hasDerivAt_Qre hu hR (hIcc x hx).1)
    exact h.congr_deriv (by simp only [W', Pi.pow_apply]; push_cast; ring)
  have hcU := cU hu hR; have hcUs := cUs hu hR; have hcUt := cUt hu hR
  have hflux : ContinuousOn (fun p : ℝ × ℝ => fluxDensity k u p.1 p.2) {p | R < p.1} := by
    unfold fluxDensity
    have hne : ∀ p ∈ {p : ℝ × ℝ | R < p.1}, p.1 ≠ 0 := fun p hp => by
      have : R < p.1 := hp; linarith
    exact ((continuous_fst.continuousOn.mul (hcUs.norm.pow 2)).add
      ((hcUt.norm.pow 2).div continuous_fst.continuousOn hne)).sub
      ((continuousOn_const.mul continuous_fst.continuousOn).mul (hcU.norm.pow 2))
  have hQre : ContinuousOn (fun s => (Q u s).re) (uIcc L (2 * L)) := by
    intro x hx
    rw [huI] at hx
    exact (hasDerivAt_Qre hu hR (hIcc x hx).1).continuousAt.continuousWithinAt
  have hψc : Continuous (ψ L) := by unfold ψ; fun_prop
  have hψ'c : Continuous (ψ' L) := by unfold ψ'; fun_prop
  have hW'c : ContinuousOn W' (uIcc L (2 * L)) :=
    (((continuousOn_const.mul hψc.continuousOn).mul hψ'c.continuousOn).mul hQre).add
      ((hψc.continuousOn.pow 2).mul (contOn_s hu hR hflux hRL))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hW'c.intervalIntegrable)
  simp only [ψ_L, ψ_2L] at hFTC
  norm_num at hFTC
  have hKc : ContinuousOn (Kf u) (uIcc L (2 * L)) :=
    contOn_s hu hR (g := fun s θ => s * ‖Us u s θ‖ ^ 2)
      (continuous_fst.continuousOn.mul (hcUs.norm.pow 2)) hRL
  set c0 := (2 / L ^ 2 + k ^ 2 / 16) * (2 * Real.pi * (CF + C) ^ 2)
  -- pointwise inequality
  have hpt : ∀ s ∈ Icc L (2 * L), ψ L s ^ 2 * Kf u s ≤ 2 * W' s + 2 * c0 := by
    intro s hs
    obtain ⟨hRs, hR1s⟩ := hIcc s hs
    obtain ⟨hψ0, hψ1, hψ'⟩ := ψ_bounds hL0 hs
    have hs0 : 0 < s := by linarith
    have cU' := cont_slice hcU hRs; have cUs' := cont_slice hcUs hRs
    have cUt' := cont_slice hcUt hRs
    have hcflux : Continuous fun θ => fluxDensity k u s θ := by
      unfold fluxDensity; fun_prop
    set x : ℝ → ℝ := fun θ => ((s : ℂ) * star (U u s θ) * Us u s θ).re
    have hx : Continuous x := by simp only [x]; fun_prop
    have hQ : (Q u s).re = ∫ θ in (-Real.pi)..Real.pi, x θ := by
      have hc : Continuous fun θ => (s : ℂ) * star (U u s θ) * Us u s θ := by fun_prop
      exact (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)).symm
    set A := ψ L s; set A' := ψ' L s
    have hmono : ∫ θ in (-Real.pi)..Real.pi, A ^ 2 * (s * ‖Us u s θ‖ ^ 2) ≤
        ∫ θ in (-Real.pi)..Real.pi, ((2 * (2 * A * A')) * x θ + (2 * A ^ 2) * fluxDensity k u s θ +
          (2 * (2 * A' ^ 2 + k ^ 2 * A ^ 2)) * (s * ‖U u s θ‖ ^ 2)) := by
      apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      intro θ _
      have hxb : |x θ| ≤ s * (‖U u s θ‖ * ‖Us u s θ‖) := by
        simp only [x]
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, norm_star]
        ring_nf; rfl
      have hfl : s * ‖Us u s θ‖ ^ 2 - k ^ 2 * s * ‖U u s θ‖ ^ 2 ≤ fluxDensity k u s θ := by
        unfold fluxDensity
        have : 0 ≤ ‖Ut u s θ‖ ^ 2 / s := by positivity
        linarith
      set a := ‖U u s θ‖; set b := ‖Us u s θ‖
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      have h1 : |A * A' * x θ| ≤ |A| * |A'| * (s * (a * b)) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left hxb (by positivity)
      have h2 : 0 ≤ s * (|A| * b - 2 * |A'| * a) ^ 2 := by positivity
      have h3 : A ^ 2 = |A| ^ 2 := (sq_abs A).symm
      have h4 : A' ^ 2 = |A'| ^ 2 := (sq_abs A').symm
      have h5 := neg_abs_le (A * A' * x θ)
      have h7 := mul_le_mul_of_nonneg_left hfl (by positivity : (0:ℝ) ≤ 2 * A ^ 2)
      have h8 : A ^ 2 * (s * b ^ 2) + 4 * (A' ^ 2 * (s * a ^ 2)) ≥
          4 * (|A| * |A'| * (s * (a * b))) := by
        rw [h3, h4]; nlinarith [h2]
      have h9 : 2 * (2 * A' ^ 2 + k ^ 2 * A ^ 2) * (s * a ^ 2) =
          4 * (A' ^ 2 * (s * a ^ 2)) + 2 * A ^ 2 * (k ^ 2 * s * a ^ 2) := by ring
      have h10 : 2 * (2 * A * A') * x θ = 4 * (A * A' * x θ) := by ring
      rw [h9, h10]
      nlinarith [h1, h5, h7, h8]
    have e1 := intervalIntegral.integral_const_mul (a := -Real.pi) (b := Real.pi) (μ := volume)
      (2 * (2 * A * A')) x
    have e2 := intervalIntegral.integral_const_mul (a := -Real.pi) (b := Real.pi) (μ := volume)
      (2 * A ^ 2) (fun θ => fluxDensity k u s θ)
    have e3 := intervalIntegral.integral_const_mul (a := -Real.pi) (b := Real.pi) (μ := volume)
      (2 * (2 * A' ^ 2 + k ^ 2 * A ^ 2)) (fun θ => s * ‖U u s θ‖ ^ 2)
    have e4 := intervalIntegral.integral_const_mul (a := -Real.pi) (b := Real.pi) (μ := volume)
      (A ^ 2) (fun θ => s * ‖Us u s θ‖ ^ 2)
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), e1, e2, e3, e4, ← hQ] at hmono
    have hMb : ∫ θ in (-Real.pi)..Real.pi, s * ‖U u s θ‖ ^ 2 ≤ 2 * Real.pi * (CF + C) ^ 2 := by
      have := intervalIntegral.integral_mono_on (f := fun θ => s * ‖U u s θ‖ ^ 2)
        (g := fun _ => (CF + C) ^ 2) (μ := volume) (by linarith [Real.pi_pos])
        (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
        (fun θ hθ => U_bound h1R1 hC hCF hFb hρ hR1s hθ)
      rw [intervalIntegral.integral_const] at this
      simp only [smul_eq_mul, sub_neg_eq_add] at this; linarith
    have hc0 : 0 ≤ 2 * (2 * A' ^ 2 + k ^ 2 * A ^ 2) := by positivity
    have hA' : A' ^ 2 ≤ 1 / L ^ 2 := by
      rw [← sq_abs, one_div, ← inv_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [← one_div]) 2
    have hA : A ^ 2 ≤ 1 / 16 := by nlinarith
    have hfin : (2 * (2 * A' ^ 2 + k ^ 2 * A ^ 2)) *
        ∫ θ in (-Real.pi)..Real.pi, s * ‖U u s θ‖ ^ 2 ≤ 2 * c0 := by
      calc _ ≤ (2 * (2 * A' ^ 2 + k ^ 2 * A ^ 2)) * (2 * Real.pi * (CF + C) ^ 2) :=
            mul_le_mul_of_nonneg_left hMb hc0
        _ ≤ 2 * c0 := by
            simp only [c0]
            have : 0 ≤ 2 * Real.pi * (CF + C) ^ 2 := by positivity
            have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
            have h11 : 2 * A' ^ 2 + k ^ 2 * A ^ 2 ≤ 2 / L ^ 2 + k ^ 2 / 16 := by
              have := mul_le_mul_of_nonneg_left hA hk2
              have h12 : 2 * A' ^ 2 ≤ 2 / L ^ 2 := by
                have := mul_le_mul_of_nonneg_left hA' (by norm_num : (0:ℝ) ≤ 2)
                linarith [show 2 * (1 / L ^ 2) = 2 / L ^ 2 by ring]
              linarith
            have := mul_le_mul_of_nonneg_right h11 this
            linarith
    have hK : Kf u s = ∫ θ in (-Real.pi)..Real.pi, s * ‖Us u s θ‖ ^ 2 := rfl
    simp only [W']
    rw [hK]
    linarith
  calc ∫ s in L..2 * L, ψ L s ^ 2 * Kf u s ≤ ∫ s in L..2 * L, (2 * W' s + 2 * c0) :=
        intervalIntegral.integral_mono_on (by linarith)
          (((hψc.continuousOn.pow 2).mul hKc).intervalIntegrable)
          (((continuousOn_const.mul hW'c).add continuousOn_const).intervalIntegrable) hpt
    _ = 2 * c0 * L := by
        have i1 : IntervalIntegrable (fun s => 2 * W' s) volume L (2 * L) :=
          (continuousOn_const.mul hW'c).intervalIntegrable
        rw [intervalIntegral.integral_add i1 intervalIntegrable_const,
          intervalIntegral.integral_const_mul, hFTC]
        simp; ring
    _ ≤ 4 * Real.pi * (CF + C) ^ 2 * (k ^ 2 / 16 + 2) * L := by
        simp only [c0]
        have hL2 : 2 / L ^ 2 ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have : 0 ≤ Real.pi * (CF + C) ^ 2 * L := by positivity
        nlinarith
end asym

def Ps (k : ℝ) (F : ℝ → ℂ) (s θ : ℝ) : ℂ := (Complex.I * k - 1 / (2 * (s : ℂ))) * P k F s θ

lemma hasDerivAt_P (k : ℝ) (F : ℝ → ℂ) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    HasDerivAt (fun s => P k F s θ) (Ps k F s θ) s := by
  have e : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * k * s))
      (Complex.exp (Complex.I * k * s) * (Complex.I * k)) s := by
    have := ((hasDerivAt_id s).ofReal_comp.const_mul (Complex.I * (k : ℂ))).cexp
    exact this.congr_deriv (by simp)
  have q : HasDerivAt (fun s : ℝ => ((Real.sqrt s : ℝ) : ℂ)) (((1 / (2 * Real.sqrt s)) : ℝ) : ℂ) s :=
    (Real.hasDerivAt_sqrt hs.ne').ofReal_comp
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hne : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  have h := (e.div q hne).mul_const (F θ)
  refine h.congr_deriv ?_
  simp only [Ps, P]
  have hr2 : ((Real.sqrt s : ℝ) : ℂ) ^ 2 = (s : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hs.le]
  generalize Complex.exp (Complex.I * k * s) = E
  push_cast
  generalize ((Real.sqrt s : ℝ) : ℂ) = r at hr2 hne ⊢
  rw [← hr2]
  field_simp

lemma norm_sq_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]; exact Complex.conj_mul' z

lemma hpt_alg {k L s A A' Φ0 NF C CF Kf : ℝ} {X Y Z B B' : ℂ}
    (hL0 : 0 < L) (h1L : 1 ≤ L) (hsL : L ≤ s) (hs2 : s ≤ 2 * L) (hψ0 : 0 ≤ A) (hψ1 : A ≤ 1 / 4)
    (hψ' : |A'| ≤ 1 / L) (hk : 0 < k) (hC : 0 ≤ C) (hCF : 0 ≤ CF)
    (eΦ : Φ0 = s * X.im + s * Y.im)
    (f2 : B' = (-(Complex.I * k) - 1 / (2 * (s : ℂ))) * B + X)
    (f3 : (s : ℂ) * B = (NF : ℂ) + s * Z)
    (bZ : ‖Z‖ ≤ 2 * Real.pi * CF * C / s ^ 2)
    (bY : s * ‖Y‖ ≤ Kf / L + 2 * Real.pi * C ^ 2 * L / (4 * s ^ 2)) :
    |A ^ 2 * (Φ0 - k * NF) - ((2 * A * A' * s + A ^ 2) * B.im + A ^ 2 * s * B'.im)| ≤
      A ^ 2 * Kf / L + ((2 + k) * (2 * Real.pi * CF * C) + Real.pi * C ^ 2 / 32) / L := by
  have hs0 : 0 < s := by linarith
  have hc : (1 / (2 * (s : ℂ))) = ((1 / (2 * s) : ℝ) : ℂ) := by push_cast; ring
  rw [hc] at f2
  have eB' : B'.im = -k * B.re - 1 / (2 * s) * B.im + X.im := by
    rw [f2]
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have eBre : s * B.re = NF + s * Z.re := by
    have := congrArg Complex.re f3
    simpa [Complex.mul_re] using this
  have eBim : B.im = Z.im := by
    have := congrArg Complex.im f3
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im] at this
    have h2 : s * B.im = s * Z.im := by linarith
    exact mul_left_cancel₀ hs0.ne' h2
  have hhalf : s * (1 / (2 * s)) = 1 / 2 := by field_simp
  have hid : A ^ 2 * (Φ0 - k * NF) - ((2 * A * A' * s + A ^ 2) * B.im + A ^ 2 * s * B'.im) =
      A ^ 2 * (s * Y.im) + (-(2 * A * A' * s) * Z.im - A ^ 2 / 2 * Z.im +
        (k * A ^ 2 * s) * Z.re) := by
    rw [eB', eΦ, eBim]
    linear_combination (k * A ^ 2) * eBre + (A ^ 2 * Z.im) * hhalf
  rw [hid]
  have hA2 : A ^ 2 ≤ 1 / 16 := by nlinarith
  -- Y part
  have hYim : |A ^ 2 * (s * Y.im)| ≤ A ^ 2 * Kf / L + Real.pi * C ^ 2 / (32 * L) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg A), abs_mul, abs_of_pos hs0]
    have h1 : s * |Y.im| ≤ s * ‖Y‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm Y) hs0.le
    have hLs : L ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hL0.le hsL 2
    have h2 : 2 * Real.pi * C ^ 2 * L / (4 * s ^ 2) ≤ 2 * Real.pi * C ^ 2 / (4 * L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp : 0 ≤ 2 * Real.pi * C ^ 2 := by positivity
      have : L * L ^ 2 ≤ L * s ^ 2 := mul_le_mul_of_nonneg_left hLs hL0.le
      have := mul_le_mul_of_nonneg_left this hp
      nlinarith
    have h3 : s * |Y.im| ≤ Kf / L + 2 * Real.pi * C ^ 2 / (4 * L) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg A)
    have hp : 0 ≤ 2 * Real.pi * C ^ 2 / (4 * L) := by positivity
    have h5 : A ^ 2 * (2 * Real.pi * C ^ 2 / (4 * L)) ≤ 1 / 16 * (2 * Real.pi * C ^ 2 / (4 * L)) :=
      mul_le_mul_of_nonneg_right hA2 hp
    have h6 : 1 / 16 * (2 * Real.pi * C ^ 2 / (4 * L)) = Real.pi * C ^ 2 / (32 * L) := by
      field_simp; ring
    have h7 : A ^ 2 * (Kf / L + 2 * Real.pi * C ^ 2 / (4 * L)) =
        A ^ 2 * Kf / L + A ^ 2 * (2 * Real.pi * C ^ 2 / (4 * L)) := by ring
    linarith
  -- Z part
  have hZ' : ‖Z‖ ≤ 2 * Real.pi * CF * C / L ^ 2 := by
    refine bZ.trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ hL0.le hsL 2
  have hzi := Complex.abs_im_le_norm Z
  have hzr := Complex.abs_re_le_norm Z
  have hk0 : 0 ≤ k * A ^ 2 * s := by positivity
  have hAA : |2 * A * A' * s| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs0, abs_of_nonneg hψ0]
    have h1 : |A'| * s ≤ 2 := by
      calc |A'| * s ≤ 1 / L * (2 * L) := mul_le_mul hψ' hs2 hs0.le (by positivity)
        _ = 2 := by field_simp
    have h2 : A * (|A'| * s) ≤ 1 / 4 * 2 :=
      mul_le_mul hψ1 h1 (by positivity) (by norm_num)
    have : |(2:ℝ)| * A * |A'| * s = 2 * (A * (|A'| * s)) := by rw [abs_two]; ring
    rw [this]; linarith
  have hk3 : k * A ^ 2 * s ≤ k * L / 8 := by
    have h1 : A ^ 2 * s ≤ 1 / 16 * (2 * L) := mul_le_mul hA2 hs2 hs0.le (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 hk.le
    nlinarith
  have t1 : |-(2 * A * A' * s) * Z.im| ≤ 1 * ‖Z‖ := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul hAA hzi (abs_nonneg _) (by norm_num)
  have t2 : |A ^ 2 / 2 * Z.im| ≤ A ^ 2 / 2 * ‖Z‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A ^ 2 / 2)]
    exact mul_le_mul_of_nonneg_left hzi (by positivity)
  have t3 : |(k * A ^ 2 * s) * Z.re| ≤ (k * A ^ 2 * s) * ‖Z‖ := by
    rw [abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_left hzr hk0
  have tri : |-(2 * A * A' * s) * Z.im - A ^ 2 / 2 * Z.im + (k * A ^ 2 * s) * Z.re| ≤
      |-(2 * A * A' * s) * Z.im| + |A ^ 2 / 2 * Z.im| + |(k * A ^ 2 * s) * Z.re| := by
    have := abs_add_le (-(2 * A * A' * s) * Z.im - A ^ 2 / 2 * Z.im) ((k * A ^ 2 * s) * Z.re)
    have := abs_sub (-(2 * A * A' * s) * Z.im) (A ^ 2 / 2 * Z.im)
    linarith
  have hnZ := norm_nonneg Z
  have hcoef : (1 + A ^ 2 / 2 + k * A ^ 2 * s) * ‖Z‖ ≤ (2 + k * L / 8) * ‖Z‖ := by
    apply mul_le_mul_of_nonneg_right _ hnZ
    linarith
  have hZb : (2 + k * L / 8) * ‖Z‖ ≤ (2 + k * L / 8) * (2 * Real.pi * CF * C / L ^ 2) :=
    mul_le_mul_of_nonneg_left hZ' (by positivity)
  have hM : 0 ≤ 2 * Real.pi * CF * C := by positivity
  have hfin : (2 + k * L / 8) * (2 * Real.pi * CF * C / L ^ 2) ≤
      (2 + k) * (2 * Real.pi * CF * C) / L := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hL0]
    have h1 : (2 + k * L / 8) * L ≤ (2 + k) * L ^ 2 := by
      have a1 : L * 1 ≤ L * L := mul_le_mul_of_nonneg_left h1L hL0.le
      have a2 : 0 ≤ k * L ^ 2 := by positivity
      have e1 : (2 + k * L / 8) * L = 2 * (L * 1) + k * L ^ 2 / 8 := by ring
      have e2 : (2 + k) * L ^ 2 = 2 * (L * L) + k * L ^ 2 := by ring
      rw [e1, e2]; linarith
    have := mul_le_mul_of_nonneg_left h1 hM
    have e3 : (2 + k * L / 8) * (2 * Real.pi * CF * C) * L =
        2 * Real.pi * CF * C * ((2 + k * L / 8) * L) := by ring
    have e4 : (2 + k) * (2 * Real.pi * CF * C) * L ^ 2 =
        2 * Real.pi * CF * C * ((2 + k) * L ^ 2) := by ring
    rw [e3, e4]; exact this
  have hE1 : |-(2 * A * A' * s) * Z.im - A ^ 2 / 2 * Z.im + (k * A ^ 2 * s) * Z.re| ≤
      (2 + k) * (2 * Real.pi * CF * C) / L := by
    have : (1 + A ^ 2 / 2 + k * A ^ 2 * s) * ‖Z‖ =
        1 * ‖Z‖ + A ^ 2 / 2 * ‖Z‖ + (k * A ^ 2 * s) * ‖Z‖ := by ring
    linarith
  have hsum : A ^ 2 * Kf / L + Real.pi * C ^ 2 / (32 * L) + (2 + k) * (2 * Real.pi * CF * C) / L =
      A ^ 2 * Kf / L + ((2 + k) * (2 * Real.pi * CF * C) + Real.pi * C ^ 2 / 32) / L := by
    field_simp; ring
  have := abs_add_le (A ^ 2 * (s * Y.im))
    (-(2 * A * A' * s) * Z.im - A ^ 2 / 2 * Z.im + (k * A ^ 2 * s) * Z.re)
  linarith

lemma star_coef (k s : ℝ) (z : ℂ) :
    star ((Complex.I * k - 1 / (2 * (s : ℂ))) * z) =
      (-(Complex.I * k) - 1 / (2 * (s : ℂ))) * star z := by
  rw [star_mul', Complex.star_def]
  simp only [map_sub, map_mul, map_div₀, map_one, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

section asym2
variable {k R : ℝ} {u : ℝ × ℝ → ℂ}
variable (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u) (hR : 0 < R) (hk : 0 < k)
variable {F : ℝ → ℂ} {C CF R1 : ℝ} (hFc : Continuous F)
  (hR1 : R < R1) (h1R1 : 1 ≤ R1) (hC : 0 ≤ C) (hCF : 0 ≤ CF)
  (hFb : ∀ θ ∈ Icc (-Real.pi) Real.pi, ‖F θ‖ ≤ CF)
  (hρ : ∀ s, R1 ≤ s → ∀ θ, ‖U u s θ - P k F s θ‖ ≤ C / (s * Real.sqrt s))
include hu hR hk hFc hR1 h1R1 hC hCF hFb hρ

lemma main_est {L : ℝ} (hL : R1 ≤ L) (Φ0 : ℝ) (hΦ : ∀ s, R < s → (Q u s).im = Φ0) :
    |Φ0 - k * ∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ 2| * (L / 30) ≤
      4 * Real.pi * (CF + C) ^ 2 * (k ^ 2 / 16 + 2) +
        ((2 + k) * (2 * Real.pi * CF * C) + Real.pi * C ^ 2 / 32) := by
  set NF := ∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ 2
  set CE := 4 * Real.pi * (CF + C) ^ 2 * (k ^ 2 / 16 + 2)
  set c1 := (2 + k) * (2 * Real.pi * CF * C) + Real.pi * C ^ 2 / 32
  have hL0 : 0 < L := by linarith
  have hRL : R < L := by linarith
  have hIcc : ∀ s ∈ Icc L (2 * L), R < s ∧ R1 ≤ s := fun s hs => ⟨by linarith [hs.1], by
    linarith [hs.1]⟩
  have huI : uIcc L (2 * L) = Icc L (2 * L) := uIcc_of_le (by linarith)
  have hcU := cU hu hR; have hcUs := cUs hu hR
  have hdom : ∀ p ∈ {p : ℝ × ℝ | R < p.1}, 0 < p.1 := fun p hp => by
    have : R < p.1 := hp; linarith
  have hPc : ContinuousOn (fun p : ℝ × ℝ => P k F p.1 p.2) {p | R < p.1} := by
    unfold P
    refine ContinuousOn.mul ?_ (hFc.comp continuous_snd).continuousOn
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro p hp
    exact_mod_cast (Real.sqrt_pos.2 (hdom p hp)).ne'
  have hPsc : ContinuousOn (fun p : ℝ × ℝ => Ps k F p.1 p.2) {p | R < p.1} := by
    unfold Ps
    refine ContinuousOn.mul ?_ hPc
    refine continuousOn_const.sub (continuousOn_const.div (by fun_prop) ?_)
    intro p hp
    have := hdom p hp
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
  -- B and its derivative
  set B : ℝ → ℂ := fun s => ∫ θ in (-Real.pi)..Real.pi, star (P k F s θ) * U u s θ
  set B' : ℝ → ℂ := fun s => ∫ θ in (-Real.pi)..Real.pi,
    (star (Ps k F s θ) * U u s θ + star (P k F s θ) * Us u s θ)
  have hg'c : ContinuousOn (fun p : ℝ × ℝ =>
      star (Ps k F p.1 p.2) * U u p.1 p.2 + star (P k F p.1 p.2) * Us u p.1 p.2) {p | R < p.1} :=
    (hPsc.star.mul hcU).add (hPc.star.mul hcUs)
  have hB : ∀ s, R < s → HasDerivAt B (B' s) s := by
    intro s hs
    refine deriv_param (R := R) (g := fun s θ => star (P k F s θ) * U u s θ)
      (g' := fun s θ => star (Ps k F s θ) * U u s θ + star (P k F s θ) * Us u s θ)
      (hPc.star.mul hcU) hg'c ?_ hs
    intro s hs θ
    exact ((hasDerivAt_P k F (by linarith) θ).star.mul (hasDerivAt_U_s hu hR hs θ))
  have hBc : ContinuousOn B (uIcc L (2 * L)) := by
    intro x hx; rw [huI] at hx
    exact (hB x (hIcc x hx).1).continuousAt.continuousWithinAt
  have hB'c : ContinuousOn B' (uIcc L (2 * L)) := by
    refine (cont_param hg'c).mono ?_
    intro x hx; rw [huI] at hx; exact (hIcc x hx).1
  have hψc : Continuous (ψ L) := by unfold ψ; fun_prop
  have hψ'c : Continuous (ψ' L) := by unfold ψ'; fun_prop
  set W' : ℝ → ℝ := fun s => (2 * ψ L s * ψ' L s * s + ψ L s ^ 2) * (B s).im +
    ψ L s ^ 2 * s * (B' s).im
  have hderiv : ∀ x ∈ uIcc L (2 * L),
      HasDerivAt (fun s => ψ L s ^ 2 * s * (B s).im) (W' x) x := by
    intro x hx
    rw [huI] at hx
    have hi := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt x (hB x (hIcc x hx).1)
    have h := (((hasDerivAt_ψ L x).pow 2).mul (hasDerivAt_id x)).mul hi
    exact h.congr_deriv (by simp only [W', Pi.pow_apply, Function.comp, id,
      Complex.imCLM_apply, Pi.mul_apply]; ring)
  have hW'c : ContinuousOn W' (uIcc L (2 * L)) := by
    have hBi : ContinuousOn (fun s => (B s).im) (uIcc L (2 * L)) :=
      Complex.continuous_im.comp_continuousOn hBc
    have hB'i : ContinuousOn (fun s => (B' s).im) (uIcc L (2 * L)) :=
      Complex.continuous_im.comp_continuousOn hB'c
    exact ((((continuousOn_const.mul hψc.continuousOn).mul hψ'c.continuousOn).mul
      continuousOn_id).add (hψc.continuousOn.pow 2)).mul hBi |>.add
      (((hψc.continuousOn.pow 2).mul continuousOn_id).mul hB'i)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hW'c.intervalIntegrable
  simp only [ψ_L, ψ_2L] at hFTC
  norm_num at hFTC
  have hKc : ContinuousOn (Kf u) (uIcc L (2 * L)) :=
    contOn_s hu hR (g := fun s θ => s * ‖Us u s θ‖ ^ 2)
      (continuous_fst.continuousOn.mul (hcUs.norm.pow 2)) hRL
  -- pointwise estimate
  have hpt : ∀ s ∈ Icc L (2 * L),
      |ψ L s ^ 2 * (Φ0 - k * NF) - W' s| ≤ ψ L s ^ 2 * Kf u s / L + c1 / L := by
    intro s hs
    obtain ⟨hRs, hR1s⟩ := hIcc s hs
    obtain ⟨hψ0, hψ1, hψ'⟩ := ψ_bounds hL0 hs
    have hs0 : 0 < s := by linarith
    have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
    have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
    have cU' := cont_slice hcU hRs; have cUs' := cont_slice hcUs hRs
    have cP' := cont_slice hPc hRs; have cPs' := cont_slice hPsc hRs
    set X := ∫ θ in (-Real.pi)..Real.pi, star (P k F s θ) * Us u s θ with hXdef
    set Y := ∫ θ in (-Real.pi)..Real.pi, star (U u s θ - P k F s θ) * Us u s θ with hYdef
    set Z := ∫ θ in (-Real.pi)..Real.pi, star (P k F s θ) * (U u s θ - P k F s θ) with hZdef
    have ii : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume (-Real.pi) Real.pi :=
      fun hf => hf.intervalIntegrable _ _
    have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    -- f1
    have f1 : Q u s = s * X + s * Y := by
      simp only [Q, X, Y]
      rw [← mul_add, ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      simp only [star_sub]; ring
    -- f2
    have f2 : B' s = (-(Complex.I * k) - 1 / (2 * (s : ℂ))) * B s + X := by
      simp only [B', B, X]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (ii (by fun_prop)) (ii (by fun_prop))]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      simp only [Ps, star_coef]
      ring
    -- f3
    have f3 : (s : ℂ) * B s = (NF : ℂ) + s * Z := by
      have hpp : ∀ θ, star (P k F s θ) * U u s θ =
          ((‖F θ‖ ^ 2 / s : ℝ) : ℂ) + star (P k F s θ) * (U u s θ - P k F s θ) := by
        intro θ
        have : star (P k F s θ) * P k F s θ = ((‖F θ‖ ^ 2 / s : ℝ) : ℂ) := by
          rw [norm_sq_eq, norm_P k F hs0, div_pow, hss]
        rw [← this]; ring
      have hg : Continuous fun θ => ((‖F θ‖ ^ 2 / s : ℝ) : ℂ) := by fun_prop
      have hBs : B s = ((∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ 2 / s : ℝ) : ℂ) + Z := by
        show (∫ θ in (-Real.pi)..Real.pi, star (P k F s θ) * U u s θ) = _
        rw [intervalIntegral.integral_congr (fun θ _ => hpp θ),
          intervalIntegral.integral_add (ii hg) (ii (by fun_prop)), intervalIntegral.integral_ofReal]
      rw [hBs, intervalIntegral.integral_div]
      have : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      push_cast
      field_simp
      rfl
    -- bounds
    have bZ : ‖Z‖ ≤ 2 * Real.pi * CF * C / s ^ 2 := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
        (C := CF * C / s ^ 2) (f := fun θ => star (P k F s θ) * (U u s θ - P k F s θ)) (by
          intro θ hθ
          have hθ' : θ ∈ Icc (-Real.pi) Real.pi := by
            have := Set.uIoc_subset_uIcc hθ
            rwa [uIcc_of_le hpi] at this
          rw [norm_mul, norm_star, norm_P k F hs0]
          have hss' : Real.sqrt s * (s * Real.sqrt s) = s ^ 2 := by
            linear_combination s * hss
          calc ‖F θ‖ / Real.sqrt s * ‖U u s θ - P k F s θ‖
              ≤ CF / Real.sqrt s * (C / (s * Real.sqrt s)) :=
                mul_le_mul (div_le_div_of_nonneg_right (hFb θ hθ') hsq.le) (hρ s hR1s θ)
                  (norm_nonneg _) (by positivity)
            _ = CF * C / s ^ 2 := by
                rw [div_mul_div_comm, hss'])
      rw [abs_of_nonneg (by linarith [Real.pi_pos] : (0:ℝ) ≤ Real.pi - -Real.pi)] at this
      calc ‖Z‖ ≤ CF * C / s ^ 2 * (Real.pi - -Real.pi) := this
        _ = 2 * Real.pi * CF * C / s ^ 2 := by ring
    have bY : s * ‖Y‖ ≤ Kf u s / L + 2 * Real.pi * C ^ 2 * L / (4 * s ^ 2) := by
      have h1 : ‖Y‖ ≤ ∫ θ in (-Real.pi)..Real.pi, ‖star (U u s θ - P k F s θ) * Us u s θ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hpi
      have h2 : ∫ θ in (-Real.pi)..Real.pi, ‖star (U u s θ - P k F s θ) * Us u s θ‖ ≤
          ∫ θ in (-Real.pi)..Real.pi, (‖Us u s θ‖ ^ 2 / L + C ^ 2 * L / (4 * s ^ 3)) := by
        apply intervalIntegral.integral_mono_on hpi
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        intro θ _
        rw [norm_mul, norm_star]
        set b := ‖Us u s θ‖
        set c := C / (s * Real.sqrt s)
        have hc0 : 0 ≤ c := by positivity
        have hcb : ‖U u s θ - P k F s θ‖ * b ≤ c * b :=
          mul_le_mul_of_nonneg_right (hρ s hR1s θ) (norm_nonneg _)
        have hc2 : c ^ 2 = C ^ 2 / s ^ 3 := by
          simp only [c]; rw [div_pow, mul_pow, hss]; ring
        have key : b ^ 2 / L - c * b + L * c ^ 2 / 4 = (b - L * c / 2) ^ 2 / L := by
          field_simp; ring
        have : 0 ≤ (b - L * c / 2) ^ 2 / L := by positivity
        rw [show C ^ 2 * L / (4 * s ^ 3) = L * c ^ 2 / 4 by rw [hc2]; ring]
        linarith
      rw [intervalIntegral.integral_add (f := fun θ => ‖Us u s θ‖ ^ 2 / L)
          (g := fun _ => C ^ 2 * L / (4 * s ^ 3))
          (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
        intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul] at h2
      have hK : Kf u s = s * ∫ θ in (-Real.pi)..Real.pi, ‖Us u s θ‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
      rw [hK]
      set I := ∫ θ in (-Real.pi)..Real.pi, ‖Us u s θ‖ ^ 2
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hs0.le
      have e : s * (I / L + (Real.pi - -Real.pi) * (C ^ 2 * L / (4 * s ^ 3))) =
          s * I / L + 2 * Real.pi * C ^ 2 * L / (4 * s ^ 2) := by
        field_simp; ring
      linarith
    -- assemble
    have hΦs := hΦ s hRs
    rw [f1] at hΦs
    have eΦ : Φ0 = s * X.im + s * Y.im := by
      rw [← hΦs]; simp [Complex.mul_im]
    simp only [W']
    exact hpt_alg hL0 (h1R1.trans hL) hs.1 hs.2 hψ0 hψ1 hψ' hk hC hCF eΦ f2 f3 bZ bY
  -- integrate
  have hen := energy hu hR hR1 h1R1 hC hCF hFb hρ hL
  have hI1 : IntervalIntegrable (fun s => ψ L s ^ 2 * Kf u s / L + c1 / L) volume L (2 * L) :=
    ((((hψc.continuousOn.pow 2).mul hKc).div_const L).add continuousOn_const).intervalIntegrable
  have hI2 : IntervalIntegrable (fun s => ψ L s ^ 2 * (Φ0 - k * NF)) volume L (2 * L) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint1 : ∫ s in L..2 * L, (ψ L s ^ 2 * Kf u s / L + c1 / L) ≤ CE + c1 := by
    have i0 : IntervalIntegrable (fun s => ψ L s ^ 2 * Kf u s / L) volume L (2 * L) :=
      ((hψc.continuousOn.pow 2).mul hKc).div_const L |>.intervalIntegrable
    rw [intervalIntegral.integral_add i0 intervalIntegrable_const, intervalIntegral.integral_div,
      intervalIntegral.integral_const, smul_eq_mul]
    have : (2 * L - L) * (c1 / L) = c1 := by field_simp; ring
    have h2 : (∫ x in L..2 * L, ψ L x ^ 2 * Kf u x) / L ≤ CE := by
      rw [div_le_iff₀ hL0]; exact hen
    linarith
  have hlhs : ∫ s in L..2 * L, ψ L s ^ 2 * (Φ0 - k * NF) = (Φ0 - k * NF) * (L / 30) := by
    rw [intervalIntegral.integral_mul_const, int_ψsq hL0]; ring
  have up : ∫ s in L..2 * L, ψ L s ^ 2 * (Φ0 - k * NF) ≤
      ∫ s in L..2 * L, (W' s + (ψ L s ^ 2 * Kf u s / L + c1 / L)) :=
    intervalIntegral.integral_mono_on (by linarith) hI2 (hW'c.intervalIntegrable.add hI1)
      (fun s hs => by linarith [(abs_le.1 (hpt s hs)).2])
  have lo : ∫ s in L..2 * L, (W' s - (ψ L s ^ 2 * Kf u s / L + c1 / L)) ≤
      ∫ s in L..2 * L, ψ L s ^ 2 * (Φ0 - k * NF) :=
    intervalIntegral.integral_mono_on (by linarith) (hW'c.intervalIntegrable.sub hI1) hI2
      (fun s hs => by linarith [(abs_le.1 (hpt s hs)).1])
  rw [intervalIntegral.integral_add hW'c.intervalIntegrable hI1, hFTC] at up
  rw [intervalIntegral.integral_sub hW'c.intervalIntegrable hI1, hFTC] at lo
  rw [hlhs] at up lo
  have hL30 : 0 < L / 30 := by positivity
  rw [← abs_of_pos hL30, ← abs_mul, abs_le]
  constructor <;> linarith
end asym2

theorem flux_eq {k R : ℝ} {u : ℝ × ℝ → ℂ} (hu : IsHelmholtzOn k (exteriorDisc (0, 0) R) u)
    (hR : 0 < R) (hk : 0 < k) {F : ℝ → ℂ} (hF : HasFarFieldAmplitude k u F) {r : ℝ}
    (hr : R < r) : (Q u r).im = k * ∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ 2 := by
  obtain ⟨C, R₀, hR₀, hC, hb⟩ := ff_bound hF
  have hFc := F_cont hu hR hF
  obtain ⟨CF', hCF'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hFc.continuousOn (s := Icc (-Real.pi) Real.pi))
  set CF := max CF' 0
  have hFb : ∀ θ ∈ Icc (-Real.pi) Real.pi, ‖F θ‖ ≤ CF := fun θ hθ =>
    (hCF' θ hθ).trans (le_max_left _ _)
  set R1 := max (max R₀ (R + 1)) 1
  have hR1 : R < R1 := lt_of_lt_of_le (by linarith) ((le_max_right R₀ (R+1)).trans (le_max_left _ _))
  have h1R1 : 1 ≤ R1 := le_max_right _ _
  have hρ : ∀ s, R1 ≤ s → ∀ θ, ‖U u s θ - P k F s θ‖ ≤ C / (s * Real.sqrt s) := fun s hs θ =>
    hb s ((le_max_left _ _ |>.trans (le_max_left _ _)).trans hs) θ
  set Φ0 := (Q u r).im
  have hΦ : ∀ s, R < s → (Q u s).im = Φ0 := fun s hs => Qim_const hu hR hr hs
  set K0 := 4 * Real.pi * (CF + C) ^ 2 * (k ^ 2 / 16 + 2) +
        ((2 + k) * (2 * Real.pi * CF * C) + Real.pi * C ^ 2 / 32)
  have hmain : ∀ L, R1 ≤ L → |Φ0 - k * ∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ 2| * (L / 30) ≤ K0 :=
    fun L hL => main_est hu hR hk hFc hR1 h1R1 hC (le_max_right _ _) hFb hρ hL Φ0 hΦ
  by_contra hne
  have hd : 0 < |Φ0 - k * ∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ 2| := abs_pos.2 (sub_ne_zero.2 hne)
  set d := |Φ0 - k * ∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ 2|
  have hK0 : 0 ≤ K0 := le_trans (by positivity) (hmain R1 le_rfl)
  set L := max R1 (30 * (K0 + 1) / d)
  have h1 := hmain L (le_max_left _ _)
  have h2 : 30 * (K0 + 1) / d ≤ L := le_max_right _ _
  rw [div_le_iff₀ hd] at h2
  nlinarith
end SolPEC

open SolPEC in
theorem solution (eta0 k α : ℝ) (heta0 : 0 < eta0)
    (hk : 0 < k) (R : ℝ) (hR : 0 < R) (u : ℝ × ℝ → ℂ)
    (hu : Arxiv2509_26304.IsHelmholtzOn k (Arxiv2509_26304.exteriorDisc (0, 0) R) u) (F : ℝ → ℂ)
    (hF : Arxiv2509_26304.HasFarFieldAmplitude k u F) :
    ∀ r : ℝ, R < r →
      Arxiv2509_26304.scatteringCrossSection eta0 k α u r =
        ∫ θ in (-Real.pi)..Real.pi, ‖F θ‖ ^ 2 := by
  intro r hr
  unfold Arxiv2509_26304.scatteringCrossSection
  rw [scatteredPower_eq hu hR eta0 hr, incident_eq eta0 k α heta0, flux_eq hu hR hk hF hr]
  field_simp
