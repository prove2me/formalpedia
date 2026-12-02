-- Prove2me | solution 1 for CatalyticRD.crd2_omega_limit_equilibria
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-01T15:01:33.689183+00:00
-- url     : https://prove2.me/submissions/603ae134-897d-4a7b-8594-f89ab1e87b22

import Mathlib
import Definitions.hex_da.hex_97.Def_CatalyticRD_Setup
import Theorems.hex_57.hex_31.Thm_CatalyticRD_crd2_integral_laplacian_neumann
import Theorems.hex_4c.hex_cc.Thm_CatalyticRD_crd2_solution_pos

open MeasureTheory Set Filter Topology

namespace CRDOmega

open Laplacian InnerProductSpace
open scoped ContDiff

/-! ## Maximum principle tools and domain geometry -/

/-- One-dimensional second-derivative test at a local minimum (ported from the
interval-domain maximum principle of the Shen formalization). -/
lemma deriv_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ} (hmin : IsLocalMin f x₀)
    (hc : ContinuousAt f x₀) : 0 ≤ deriv (deriv f) x₀ := by
  by_contra hneg'
  have hneg : deriv (deriv f) x₀ < 0 := lt_of_not_ge hneg'
  have hd0 : deriv f x₀ = 0 := hmin.deriv_eq_zero
  have hmax : IsLocalMax f x₀ := isLocalMax_of_deriv_deriv_neg hneg hd0 hc
  have hconst : f =ᶠ[𝓝 x₀] (fun _ => f x₀) :=
    eventuallyEq_of_isMinFilter_of_isMaxFilter hmin hmax
  have hderiv_const : deriv f =ᶠ[𝓝 x₀] deriv (fun _ : ℝ => f x₀) := hconst.deriv
  have hderiv_zero : deriv f =ᶠ[𝓝 x₀] (fun _ : ℝ => (0 : ℝ)) := by
    refine hderiv_const.trans ?_
    filter_upwards with x using deriv_const x _
  have : deriv (deriv f) x₀ = deriv (fun _ : ℝ => (0 : ℝ)) x₀ := hderiv_zero.deriv_eq
  rw [this, deriv_const] at hneg
  exact lt_irrefl 0 hneg

/-- n-dimensional second-derivative test: the Laplacian is nonnegative at a local minimum. -/
lemma laplacian_nonneg_of_isLocalMin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    0 ≤ Δ f x := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_nonneg fun i _ => ?_
  set v := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))) i
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set h : ℝ → ℝ := fun s => f (x + s • v) with hh
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hcont : Continuous (fun s : ℝ => x + s • v) := by fun_prop
  have hminh : IsLocalMin h 0 := by
    have h0 : IsLocalMin f ((fun s : ℝ => x + s • v) 0) := by
      simp only [zero_smul, add_zero]; exact hmin
    exact IsLocalMin.comp_continuous (g := fun s : ℝ => x + s • v) h0 hcont.continuousAt
  have hch : ContinuousAt h 0 := by
    have h0 : ContinuousAt f ((fun s : ℝ => x + s • v) 0) := by
      simp only [zero_smul, add_zero]; exact hf.continuousAt
    exact ContinuousAt.comp (g := f) (f := fun s : ℝ => x + s • v) h0 hcont.continuousAt
  have key := deriv_deriv_nonneg_of_isLocalMin hminh hch
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev' : deriv h =ᶠ[𝓝 (0 : ℝ)] fun s => fderiv ℝ f (x + s • v) v := by
    have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      simpa using hcont.tendsto 0
    filter_upwards [ht.eventually hev] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hpath s)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have hfd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
        ((fun s : ℝ => x + s • v) 0) := by simpa using hfd.hasFDerivAt
    have hc := hfd'.comp_hasDerivAt (0 : ℝ) (hpath 0)
    simpa using hc.clm_apply (hasDerivAt_const (0 : ℝ) v)
  rw [hev'.deriv_eq, h2.deriv] at key
  exact key

/-- A function with a left-sided minimum at `t₀ > 0` has nonpositive derivative there. -/
lemma deriv_nonpos_of_left_min {f : ℝ → ℝ} {t₀ f' : ℝ} (ht₀ : 0 < t₀)
    (hf : HasDerivAt f f' t₀) (hmin : ∀ t ∈ Icc 0 t₀, f t₀ ≤ f t) : f' ≤ 0 := by
  have hseg : segment ℝ t₀ 0 ⊆ Icc 0 t₀ :=
    (convex_Icc 0 t₀).segment_subset (right_mem_Icc.2 ht₀.le) (left_mem_Icc.2 ht₀.le)
  have htan := sub_mem_posTangentConeAt_of_segment_subset hseg
  have hm : IsLocalMinOn f (Icc 0 t₀) t₀ := (isMinOn_iff.2 hmin).localize
  have := hm.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt htan
  simp at this
  nlinarith


section Geometry

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}

lemma phi_nonpos (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closure Ω) : φ y ≤ 0 := by
  have hcl : IsClosed {x | φ x ≤ 0} := isClosed_le hΩ.smooth.continuous continuous_const
  have hsub : Ω ⊆ {x | φ x ≤ 0} := by
    intro x hx
    rw [hΩ.eq_sublevel] at hx
    exact le_of_lt (show φ x < 0 from hx)
  exact closure_minimal hsub hcl hy

lemma phi_eq_zero (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω) : φ x₀ = 0 := by
  have h1 := phi_nonpos hΩ hx₀
  have h2 : ¬ φ x₀ < 0 := by
    intro h
    apply hx₀'
    rw [hΩ.eq_sublevel]
    exact h
  linarith [not_lt.1 h2]

lemma fderiv_gradient_self (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ φ x₀ (gradient φ x₀) = ‖gradient φ x₀‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => rw [gradient]
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

lemma inward_cone (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω) :
    -(gradient φ x₀) ∈ posTangentConeAt (closure Ω) x₀ := by
  set v := gradient φ x₀ with hvdef
  have hφ0 := phi_eq_zero hΩ hx₀ hx₀'
  have hv : v ≠ 0 := hΩ.gradient_ne_zero x₀ hφ0
  have hdiff : DifferentiableAt ℝ φ x₀ := hΩ.smooth.differentiable (by simp) x₀
  have hψ : HasDerivAt (fun t : ℝ => φ (x₀ + t • (-v))) (fderiv ℝ φ x₀ (-v)) 0 := by
    have hpath : HasDerivAt (fun t : ℝ => x₀ + t • (-v)) (-v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add x₀
    have hd' : HasFDerivAt φ (fderiv ℝ φ x₀) ((fun t : ℝ => x₀ + t • (-v)) 0) := by
      simp only [zero_smul, add_zero]
      exact hdiff.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℝ) hpath
  have hval : fderiv ℝ φ x₀ (-v) = -‖v‖ ^ 2 := by
    rw [map_neg, hvdef, fderiv_gradient_self]
  have hneg : fderiv ℝ φ x₀ (-v) < 0 := by
    rw [hval]
    have := norm_pos_iff.2 hv
    nlinarith
  have hslope := hψ.tendsto_slope_zero_right
  have hev := hslope (Iio_mem_nhds hneg)
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  simp only [Set.mem_preimage, Set.mem_Iio, zero_add, zero_smul, add_zero, hφ0, sub_zero,
    smul_eq_mul] at ht
  have htpos' : (0 : ℝ) < t := htpos
  apply subset_closure
  rw [hΩ.eq_sublevel]
  show φ (x₀ + t • -v) < 0
  by_contra h
  push Not at h
  have := mul_nonneg (inv_nonneg.2 htpos'.le) h
  linarith

lemma boundary_deriv_nonpos (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω)
    (hg : HasFDerivWithinAt g L (closure Ω) x₀) (hmin : ∀ y ∈ closure Ω, g x₀ ≤ g y) :
    L (gradient φ x₀) ≤ 0 := by
  have hm : IsLocalMinOn g (closure Ω) x₀ := (isMinOn_iff.2 hmin).localize
  have := hm.hasFDerivWithinAt_nonneg hg (inward_cone hΩ hx₀ hx₀')
  rw [map_neg] at this
  linarith

end Geometry

lemma contDiffAt_two_of_smooth {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ContDiff ℝ ∞ φ) (x : EuclideanSpace ℝ (Fin n)) : ContDiffAt ℝ 2 φ x :=
  (contDiff_infty.1 h 2).contDiffAt

/-! ## Bounds for `a` and `c`, and volumes of balls -/

/-- A penalized spatial and temporal maximum of a Neumann subsolution cannot occur at a positive
time. The penalty `ε φ` excludes the boundary and `η s` excludes the interior. -/
lemma penalized_max_contra {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : CatalyticRD.IsC12 Ω u) (hbc : ∀ t > 0, CatalyticRD.NeumannBC Ω φ (u t))
    {d ε η C t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ht₀ : 0 < t₀) (hx₀ : x₀ ∈ closure Ω) (hε : 0 < ε) (hd : 0 < d)
    (hmax : ∀ s ∈ Icc 0 t₀, ∀ y ∈ closure Ω,
      u s y - ε * φ y - η * s ≤ u t₀ x₀ - ε * φ x₀ - η * t₀)
    (hpde : x₀ ∈ Ω → deriv (fun s => u s x₀) t₀ ≤ d * Δ (u t₀) x₀)
    (hC : Δ φ x₀ ≤ C) (hη : d * ε * C < η) : False := by
  have hcd : ContDiffOn ℝ 2 (u t₀) (closure Ω) := hu.contDiffOn_space t₀ ht₀
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y => (-1) * u t₀ y + ε * φ y with hg
  have hgmin : ∀ y ∈ closure Ω, g x₀ ≤ g y := by
    intro y hy
    have := hmax t₀ ⟨ht₀.le, le_rfl⟩ y hy
    simp only [g]
    linarith
  by_cases hin : x₀ ∈ Ω
  · have hnhds : closure Ω ∈ 𝓝 x₀ := mem_of_superset (hΩ.isOpen.mem_nhds hin) subset_closure
    have hcu : ContDiffAt ℝ 2 (u t₀) x₀ := hcd.contDiffAt hnhds
    have hcφ : ContDiffAt ℝ 2 φ x₀ := contDiffAt_two_of_smooth hΩ.smooth x₀
    have hloc : IsLocalMin g x₀ := by
      filter_upwards [hnhds] with y hy using hgmin y hy
    have hgeq : g = ((-1 : ℝ) • u t₀) + (ε • φ) := by
      funext y
      simp [g, smul_eq_mul]
    have hgcd : ContDiffAt ℝ 2 g x₀ := by
      rw [hgeq]
      exact (hcu.const_smul (-1 : ℝ)).add (hcφ.const_smul ε)
    have hlap := laplacian_nonneg_of_isLocalMin hgcd hloc
    have hlap' : Δ g x₀ = (-1) * Δ (u t₀) x₀ + ε * Δ φ x₀ := by
      rw [hgeq, ContDiffAt.laplacian_add (f₁ := (-1 : ℝ) • u t₀) (f₂ := ε • φ)
        (hcu.const_smul (-1 : ℝ)) (hcφ.const_smul ε), laplacian_smul (-1 : ℝ) hcu,
        laplacian_smul ε hcφ]
      simp [smul_eq_mul]
    have hdt : HasDerivAt (fun s => η * s - u s x₀) (η - deriv (fun s => u s x₀) t₀) t₀ := by
      have h1 : HasDerivAt (fun s : ℝ => η * s) η t₀ := by
        simpa using (hasDerivAt_id t₀).const_mul η
      exact h1.sub (hu.differentiableAt_time x₀ hx₀ t₀ ht₀).hasDerivAt
    have htime := deriv_nonpos_of_left_min ht₀ hdt (by
      intro s hs
      have := hmax s hs x₀ hx₀
      linarith)
    have h3 : Δ (u t₀) x₀ ≤ ε * C := by
      have h5 : ε * Δ φ x₀ ≤ ε * C := mul_le_mul_of_nonneg_left hC hε.le
      have h6 : 0 ≤ (-1) * Δ (u t₀) x₀ + ε * Δ φ x₀ := hlap' ▸ hlap
      linarith
    have h4 : d * Δ (u t₀) x₀ ≤ d * (ε * C) := mul_le_mul_of_nonneg_left h3 hd.le
    have h7 := hpde hin
    have h8 : d * (ε * C) = d * ε * C := by ring
    linarith
  · have hU : HasFDerivWithinAt (u t₀) (fderivWithin ℝ (u t₀) (closure Ω) x₀) (closure Ω) x₀ :=
      ((hcd x₀ hx₀).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    have hΦ : HasFDerivWithinAt φ (fderiv ℝ φ x₀) (closure Ω) x₀ :=
      (hΩ.smooth.differentiable (by simp) x₀).hasFDerivAt.hasFDerivWithinAt
    have hG : HasFDerivWithinAt g
        ((-1 : ℝ) • fderivWithin ℝ (u t₀) (closure Ω) x₀ + ε • fderiv ℝ φ x₀) (closure Ω) x₀ :=
      (hU.const_mul (-1 : ℝ)).add (hΦ.const_mul ε)
    have hb := boundary_deriv_nonpos hΩ hx₀ hin hG hgmin
    have hfr : x₀ ∈ frontier Ω := by
      rw [hΩ.isOpen.frontier_eq]
      exact ⟨hx₀, hin⟩
    have hN := hbc t₀ ht₀ x₀ hfr
    have hv : gradient φ x₀ ≠ 0 := hΩ.gradient_ne_zero x₀ (phi_eq_zero hΩ hx₀ hin)
    simp only [add_apply, smul_apply, smul_eq_mul, hN,
      fderiv_gradient_self] at hb
    have := mul_pos hε (pow_pos (norm_pos_iff.2 hv) 2)
    linarith

/-- The larger of `a` and `c` never exceeds a common upper bound of the initial data. -/
theorem ac_le_of_initial_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {d₁ d₂ d₃ : ℝ} (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) {a₀ b₀ c₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {a b c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : CatalyticRD.IsClassicalSolution Ω φ d₁ d₂ d₃ a₀ b₀ c₀ a b c)
    (hb : ∀ t ≥ 0, ∀ x ∈ closure Ω, 0 ≤ b t x) {K : ℝ}
    (hKa : ∀ x ∈ closure Ω, a₀ x ≤ K) (hKc : ∀ x ∈ closure Ω, c₀ x ≤ K) :
    ∀ t ≥ 0, ∀ x ∈ closure Ω, a t x ≤ K ∧ c t x ≤ K := by
  intro T hT x hx
  have hφc : Continuous φ := hΩ.smooth.continuous
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  obtain ⟨P, hP⟩ := hcl.exists_bound_of_continuousOn hφc.continuousOn
  have hlapcont : Continuous (Δ φ) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have h2 : Continuous (iteratedFDeriv ℝ 2 φ) :=
      (contDiff_infty.1 hΩ.smooth 2).continuous_iteratedFDeriv'
    fun_prop
  obtain ⟨C, hC⟩ := hcl.exists_bound_of_continuousOn hlapcont.continuousOn
  have hCle : ∀ y ∈ closure Ω, Δ φ y ≤ |C| := fun y hy =>
    ((le_abs_self _).trans (hC y hy)).trans (le_abs_self C)
  have hPle : ∀ y ∈ closure Ω, |φ y| ≤ |P| := fun y hy => (hP y hy).trans (le_abs_self P)
  set S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc 0 T ×ˢ closure Ω with hSdef
  have hS : IsCompact S := isCompact_Icc.prod hcl
  have hSsub : S ⊆ Ici 0 ×ˢ closure Ω := prod_mono Icc_subset_Ici_self subset_rfl
  have hTx : (T, x) ∈ S := ⟨⟨hT, le_rfl⟩, hx⟩
  set D := d₁ + d₃ with hD
  have hDpos : 0 < D := by positivity
  set L := 2 * |P| + (D * |C| + 1) * T with hL
  have hL0 : 0 ≤ L := by positivity
  -- the penalized bound, for every `ε > 0`
  have main : ∀ ε > 0, max (a T x) (c T x) ≤ K + ε * L := by
    intro ε hε
    set η := ε * (D * |C| + 1) with hη
    set w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p =>
      max (a p.1 p.2) (c p.1 p.2) - ε * φ p.2 - η * p.1 with hw
    have hwc : ContinuousOn w S := by
      have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
          max (a p.1 p.2) (c p.1 p.2)) S :=
        (hsol.reg_a.continuousOn.mono hSsub).sup (hsol.reg_c.continuousOn.mono hSsub)
      have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => ε * φ p.2) S := by
        fun_prop
      have h3 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => η * p.1) S := by
        fun_prop
      exact (h1.sub h2).sub h3
    obtain ⟨⟨t₀, x₀⟩, ⟨ht₀S, hx₀⟩, hmax⟩ := hS.exists_isMaxOn ⟨_, hTx⟩ hwc
    have hx₀' : x₀ ∈ closure Ω := hx₀
    have ht₀0 : 0 ≤ t₀ := ht₀S.1
    have hmaxw : ∀ s ∈ Icc 0 t₀, ∀ y ∈ closure Ω, w (s, y) ≤ w (t₀, x₀) := fun s hs y hy =>
      hmax (⟨⟨hs.1, hs.2.trans ht₀S.2⟩, hy⟩ : (s, y) ∈ S)
    have hbt := hb t₀ ht₀0 x₀ hx₀'
    have hsmall : ∀ d : ℝ, 0 < d → d ≤ D → d * ε * |C| < η := by
      intro d _ hdD
      have h1 : d * (ε * |C|) ≤ D * (ε * |C|) :=
        mul_le_mul_of_nonneg_right hdD (by positivity)
      have h2 : η = D * (ε * |C|) + ε := by rw [hη]; ring
      have h3 : d * ε * |C| = d * (ε * |C|) := by ring
      linarith
    have ht₀ : t₀ = 0 := by
      by_contra hne
      have htpos : 0 < t₀ := lt_of_le_of_ne ht₀0 (Ne.symm hne)
      rcases le_total (c t₀ x₀) (a t₀ x₀) with hca | hac
      · refine penalized_max_contra hΩ hsol.reg_a hsol.bc_a htpos hx₀' hε hd₁ (η := η)
          (C := |C|) ?_ ?_ (hCle x₀ hx₀') (hsmall d₁ hd₁ (by linarith))
        · intro s hs y hy
          have h1 := hmaxw s hs y hy
          simp only [w, max_eq_left hca] at h1
          linarith [le_max_left (a s y) (c s y)]
        · intro hin
          have h1 := hsol.eq_a t₀ htpos x₀ hin
          have h2 : b t₀ x₀ * (c t₀ x₀ - a t₀ x₀) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hbt (by linarith)
          linarith
      · refine penalized_max_contra hΩ hsol.reg_c hsol.bc_c htpos hx₀' hε hd₃ (η := η)
          (C := |C|) ?_ ?_ (hCle x₀ hx₀') (hsmall d₃ hd₃ (by linarith))
        · intro s hs y hy
          have h1 := hmaxw s hs y hy
          simp only [w, max_eq_right hac] at h1
          linarith [le_max_right (a s y) (c s y)]
        · intro hin
          have h1 := hsol.eq_c t₀ htpos x₀ hin
          have h2 : 0 ≤ b t₀ x₀ * (c t₀ x₀ - a t₀ x₀) := mul_nonneg hbt (by linarith)
          linarith
    subst ht₀
    have h1 : w (T, x) ≤ w (0, x₀) := hmax hTx
    simp only [w, hsol.init_a x₀ hx₀', hsol.init_c x₀ hx₀', mul_zero, sub_zero] at h1
    have h2 : max (a₀ x₀) (c₀ x₀) ≤ K := max_le (hKa x₀ hx₀') (hKc x₀ hx₀')
    have h3 : ε * φ x ≤ ε * |P| :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hPle x hx)) hε.le
    have h4 : ε * (-φ x₀) ≤ ε * |P| :=
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hPle x₀ hx₀')) hε.le
    have h5 : ε * L = ε * |P| + ε * |P| + η * T := by rw [hL, hη]; ring
    linarith
  have hfin : max (a T x) (c T x) ≤ K := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h1 := main (δ / (L + 1)) (by positivity)
    have h2 : δ / (L + 1) * L ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  exact ⟨(le_max_left _ _).trans hfin, (le_max_right _ _).trans hfin⟩

/-- Balls centred in the closure of a bounded open set meet the set in uniformly positive
volume. -/
theorem exists_uniform_ball_volume {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (ho : IsOpen Ω) (hbd : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : ℝ, 0 < v ∧ ∀ x ∈ closure Ω, v ≤ volume.real (Metric.ball x ρ ∩ Ω) := by
  have hcl : IsCompact (closure Ω) := hbd.isCompact_closure
  have hpos : ∀ z ∈ closure Ω, 0 < volume.real (Metric.ball z (ρ / 2) ∩ Ω) := by
    intro z hz
    have hne : (Metric.ball z (ρ / 2) ∩ Ω).Nonempty :=
      mem_closure_iff_nhds.1 hz _ (Metric.ball_mem_nhds z (by positivity))
    have h1 : 0 < volume (Metric.ball z (ρ / 2) ∩ Ω) :=
      (Metric.isOpen_ball.inter ho).measure_pos volume hne
    exact ENNReal.toReal_pos h1.ne' (hbd.subset inter_subset_right).measure_lt_top.ne
  obtain ⟨t, htsub, htcov⟩ := hcl.elim_nhds_subcover (fun z => Metric.ball z (ρ / 2))
    (fun z _ => Metric.ball_mem_nhds z (by positivity))
  rcases t.eq_empty_or_nonempty with ht | ht
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have := htcov hx
    simp [ht] at this
  · obtain ⟨z₀, hz₀, hmin⟩ :=
      t.exists_min_image (fun z => volume.real (Metric.ball z (ρ / 2) ∩ Ω)) ht
    refine ⟨_, hpos z₀ (htsub z₀ hz₀), fun x hx => ?_⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htcov hx)
    refine (hmin z hz).trans ?_
    refine measureReal_mono ?_ (hbd.subset inter_subset_right).measure_lt_top.ne
    refine inter_subset_inter_left _ fun y hy => ?_
    have h1 : dist y z < ρ / 2 := hy
    have h2 : dist x z < ρ / 2 := hxz
    have h3 := dist_triangle_right y x z
    exact Metric.mem_ball.2 (by linarith)

/-! ## Energy identity -/

/-- The closure of a smooth bounded domain is a set of unique differentiability. -/
theorem uniqueDiffOn_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) :
    UniqueDiffOn ℝ (closure Ω) := by
  intro x hx
  by_cases hin : x ∈ Ω
  · exact uniqueDiffWithinAt_of_mem_nhds
      (mem_of_superset (hΩ.isOpen.mem_nhds hin) subset_closure)
  have hφ0 := phi_eq_zero hΩ hx hin
  have hdiff : DifferentiableAt ℝ φ x := hΩ.smooth.differentiable (by simp) x
  -- every direction that strictly decreases `φ` is tangent
  have hcone : ∀ v, fderiv ℝ φ x v < 0 → v ∈ tangentConeAt ℝ (closure Ω) x := by
    intro v hv
    have hpath : HasDerivAt (fun t : ℝ => φ (x + t • v)) (fderiv ℝ φ x v) 0 := by
      have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hd' : HasFDerivAt φ (fderiv ℝ φ x) ((fun t : ℝ => x + t • v) 0) := by
        simp only [zero_smul, add_zero]
        exact hdiff.hasFDerivAt
      exact hd'.comp_hasDerivAt (0 : ℝ) hp
    have hev := hpath.tendsto_slope_zero_right (Iio_mem_nhds hv)
    refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ)) (c := fun t => t)
      (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    simp only [Set.mem_preimage, Set.mem_Iio, zero_add, zero_smul, add_zero, hφ0, sub_zero,
      smul_eq_mul] at ht
    have htpos' : (0 : ℝ) < t := htpos
    apply subset_closure
    rw [hΩ.eq_sublevel]
    show φ (x + t • v) < 0
    by_contra h
    push Not at h
    have := mul_nonneg (inv_nonneg.2 htpos'.le) h
    linarith
  set g := gradient φ x with hg
  have hg0 : g ≠ 0 := hΩ.gradient_ne_zero x hφ0
  have hgg : 0 < fderiv ℝ φ x g := by
    rw [hg, fderiv_gradient_self]
    exact pow_pos (norm_pos_iff.2 hg0) 2
  refine ⟨?_, subset_closure hx⟩
  have htop : Submodule.span ℝ (tangentConeAt ℝ (closure Ω) x) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    set k := (|fderiv ℝ φ x w| + 1) / fderiv ℝ φ x g with hk
    have hkg : k * fderiv ℝ φ x g = |fderiv ℝ φ x w| + 1 := by
      rw [hk]; field_simp
    have h1 : w - k • g ∈ tangentConeAt ℝ (closure Ω) x := by
      apply hcone
      rw [map_sub, map_smul, smul_eq_mul, hkg]
      linarith [le_abs_self (fderiv ℝ φ x w)]
    have h2 : -(k • g) ∈ tangentConeAt ℝ (closure Ω) x := by
      apply hcone
      rw [map_neg, map_smul, smul_eq_mul, hkg]
      linarith [abs_nonneg (fderiv ℝ φ x w)]
    have h3 : w = (w - k • g) - -(k • g) := by abel
    rw [h3]
    exact Submodule.sub_mem _ (Submodule.subset_span h1) (Submodule.subset_span h2)
  rw [htop]
  exact dense_univ

/-- The Laplacian of a square. -/
theorem laplacian_sq {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    Δ (fun y => u y ^ 2) x = 2 * (u x * Δ u x) + 2 * ‖fderiv ℝ u x‖ ^ 2 := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hux : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun y => u y ^ 2) =ᶠ[𝓝 x] fun y => (2 * u y) • fderiv ℝ u y := by
    filter_upwards [hev] with y hy
    have := (hy.hasFDerivAt.pow 2).fderiv
    simpa using this
  have h2 : HasFDerivAt (fun y => (2 * u y) • fderiv ℝ u y)
      ((2 * u x) • fderiv ℝ (fderiv ℝ u) x +
        ((2 : ℝ) • fderiv ℝ u x).smulRight (fderiv ℝ u x)) x :=
    (hux.hasFDerivAt.const_mul 2).smul hfd.hasFDerivAt
  have h3 : fderiv ℝ (fderiv ℝ (fun y => u y ^ 2)) x = (2 * u x) • fderiv ℝ (fderiv ℝ u) x +
      ((2 : ℝ) • fderiv ℝ u x).smulRight (fderiv ℝ u x) := by
    rw [h1.fderiv_eq, h2.fderiv]
  set e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) with he
  have hpars : ∑ i, (fderiv ℝ u x (e i)) ^ 2 = ‖fderiv ℝ u x‖ ^ 2 := by
    have hn : ‖fderiv ℝ u x‖ = ‖gradient u x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    have hi : ∀ v, fderiv ℝ u x v = inner ℝ (gradient u x) v := fun v => by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [hn, ← e.sum_sq_norm_inner_left (gradient u x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hi, Real.norm_eq_abs, sq_abs]
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h3]
  rw [← hpars, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- The square of a Neumann function is a Neumann function. -/
theorem neumann_sq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hN : CatalyticRD.NeumannBC Ω φ u) : CatalyticRD.NeumannBC Ω φ (fun y => u y ^ 2) := by
  intro x hx
  have hxc : x ∈ closure Ω := frontier_subset_closure hx
  have hd : HasFDerivWithinAt u (fderivWithin ℝ u (closure Ω) x) (closure Ω) x :=
    ((hu x hxc).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  rw [(hd.pow 2).fderivWithin (uniqueDiffOn_closure hΩ x hxc)]
  simp [hN x hx]

lemma integrableOn_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω :=
  (hf.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure

/-- The gradient norm of a function that is `C²` up to the boundary, raised to a power, is
integrable. -/
lemma integrableOn_norm_fderiv_pow {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (k : ℕ) :
    IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ k) Ω := by
  have hc : ContinuousOn (fderivWithin ℝ u (closure Ω)) (closure Ω) :=
    hu.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  refine (integrableOn_closure hΩ (hc.norm.pow k)).congr_fun (fun x hx => ?_)
    hΩ.isOpen.measurableSet
  have hn : closure Ω ∈ 𝓝 x := mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure
  simp only [Pi.pow_apply, fderivWithin_of_mem_nhds hn]

/-- The `L²` balance of a Neumann reaction-diffusion equation, given the divergence theorem. -/
theorem hasDerivAt_integral_sq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    (hdiv : ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 w (closure Ω) →
      CatalyticRD.NeumannBC Ω φ w → ∫ x in Ω, Δ w x = 0)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : CatalyticRD.IsC12 Ω u) {t d : ℝ} (ht : 0 < t)
    (hN : CatalyticRD.NeumannBC Ω φ (u t)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (closure Ω))
    (heq : ∀ x ∈ Ω, deriv (fun s => u s x) t - d * Δ (u t) x = f x) :
    HasDerivAt (fun s => ∫ x in Ω, u s x ^ 2)
      (-(2 * d) * (∫ x in Ω, ‖fderiv ℝ (u t) x‖ ^ 2) + 2 * ∫ x in Ω, u t x * f x) t := by
  have hmeas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hfin : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have hslice : ∀ s, 0 < s → ContinuousOn (u s) (closure Ω) := fun s hs =>
    (hu.contDiffOn_space s hs).continuousOn
  have hdslice : ContinuousOn (fun x => deriv (fun s => u s x) t) (closure Ω) :=
    hu.continuousOn_time_deriv.comp (Continuous.continuousOn (by fun_prop :
      Continuous fun x : EuclideanSpace ℝ (Fin n) => (t, x))) (fun _ hx => ⟨mem_Ioi.2 ht, hx⟩)
  have hK : IsCompact (Icc (t / 2) (2 * t) ×ˢ closure Ω) := isCompact_Icc.prod hcl
  have hKsub : Icc (t / 2) (2 * t) ×ˢ closure Ω ⊆ Ioi 0 ×ˢ closure Ω :=
    prod_mono (fun s hs => mem_Ioi.2 (by linarith [hs.1])) le_rfl
  have hKsub' : Icc (t / 2) (2 * t) ×ˢ closure Ω ⊆ Ici 0 ×ˢ closure Ω :=
    hKsub.trans (prod_mono Ioi_subset_Ici_self le_rfl)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (((hu.continuousOn.mono hKsub').const_smul (2 : ℝ)).mul
      (hu.continuousOn_time_deriv.mono hKsub))
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun s x => u s x ^ 2) (F' := fun s x => 2 * u s x * deriv (fun r => u r x) s)
    (x₀ := t) (bound := fun _ => C)
    (Ioo_mem_nhds (show t / 2 < t by linarith) (show t < 2 * t by linarith))
    (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (((hslice s hs).pow 2).mono subset_closure).aestronglyMeasurable hmeas)
    (integrableOn_closure hΩ ((hslice t ht).pow 2))
    ((((hslice t ht).const_smul (2 : ℝ)).mul hdslice).mono subset_closure
      |>.aestronglyMeasurable hmeas)
    (ae_restrict_of_forall_mem hmeas fun x hx s hs =>
      hC (s, x) ⟨Ioo_subset_Icc_self hs, subset_closure hx⟩)
    (integrableOn_const hfin)
    (ae_restrict_of_forall_mem hmeas fun x hx s hs => by
      have h := (hu.differentiableAt_time x (subset_closure hx) s
        (by linarith [hs.1])).hasDerivAt.fun_pow 2
      simpa using h)).2
  have hcd := hu.contDiffOn_space t ht
  have hG := integrableOn_norm_fderiv_pow hΩ hcd 2
  have hzero := hdiv (fun y => u t y ^ 2) (hcd.pow 2) (neumann_sq hΩ hcd hN)
  have hI1 : IntegrableOn (fun x => 2 * u t x * deriv (fun s => u s x) t) Ω :=
    integrableOn_closure hΩ (((hslice t ht).const_smul (2 : ℝ)).mul hdslice)
  have hI2 : IntegrableOn (fun x => u t x * f x) Ω :=
    integrableOn_closure hΩ ((hslice t ht).mul hf)
  -- the pointwise identity
  have hpt : ∀ x ∈ Ω, d * Δ (fun y => u t y ^ 2) x =
      2 * u t x * deriv (fun s => u s x) t - 2 * (u t x * f x) +
        (2 * d) * ‖fderiv ℝ (u t) x‖ ^ 2 := by
    intro x hx
    have hn : closure Ω ∈ 𝓝 x := mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure
    rw [laplacian_sq (hcd.contDiffAt hn), ← heq x hx]
    ring
  have hJ : IntegrableOn (fun x => 2 * u t x * deriv (fun s => u s x) t - 2 * (u t x * f x)) Ω :=
    hI1.sub (hI2.const_mul 2)
  have hsum : ∫ x in Ω, d * Δ (fun y => u t y ^ 2) x =
      (∫ x in Ω, 2 * u t x * deriv (fun s => u s x) t) - 2 * (∫ x in Ω, u t x * f x) +
        (2 * d) * ∫ x in Ω, ‖fderiv ℝ (u t) x‖ ^ 2 := by
    rw [setIntegral_congr_fun hmeas hpt, integral_add hJ (hG.const_mul (2 * d)),
      integral_sub hI1 (hI2.const_mul 2), integral_const_mul, integral_const_mul]
  rw [integral_const_mul, hzero, mul_zero] at hsum
  refine hder.congr_deriv ?_
  linarith

/-! ## Oscillation, decay and mean values -/

section Oscillation

open Metric

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Translation of a set integral over a centred ball. -/
lemma setIntegral_closedBall_translate (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) r, g (q + x) =
      ∫ y in closedBall q r, g y := by
  have h := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin n))) q)
    |>.setIntegral_preimage_emb (measurableEmbedding_addLeft q) g (closedBall q r)
  rw [← h]
  congr 2
  ext x
  simp [dist_eq_norm]

/-- Averages of a `C¹` function over two nearby balls differ by at most the total gradient. -/
lemma translate_integral_sub_le (ho : IsOpen Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (hint : IntegrableOn (fun x => ‖fderiv ℝ f x‖) Ω)
    {p h : EuclideanSpace ℝ (Fin n)} {ρ r : ℝ} (hr : r ≤ ρ) (hh : ‖h‖ < ρ)
    (hball : closedBall p (3 * ρ) ⊆ Ω) :
    |(∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) r, f (p + h + x)) -
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) r, f (p + x)| ≤
      ‖h‖ * ∫ x in Ω, ‖fderiv ℝ f x‖ := by
  set B := closedBall (0 : EuclideanSpace ℝ (Fin n)) r with hB
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hmem : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x ∈ B, p + t • h + x ∈ closedBall p (3 * ρ) := by
    intro t ht x hx
    have hx' : ‖x‖ ≤ r := by simpa [hB] using hx
    have ht' : |t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩
    have h1 : ‖t • h‖ ≤ 2 * ρ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ht' hh.le (norm_nonneg _) (by norm_num)
    rw [mem_closedBall, dist_eq_norm]
    have h2 : p + t • h + x - p = t • h + x := by abel
    rw [h2]
    linarith [norm_add_le (t • h) x]
  have hDc : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen ho le_rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall p (3 * ρ)).exists_bound_of_continuousOn
    (hDc.mono hball)
  have hshift : ∀ t : ℝ, Continuous fun x : EuclideanSpace ℝ (Fin n) => p + t • h + x := by
    intro t; fun_prop
  have hFc : ∀ t ∈ Ioo (-1 : ℝ) 2, ContinuousOn (fun x => f (p + t • h + x)) B := fun t ht =>
    hf.continuousOn.comp (hshift t).continuousOn fun x hx => hball (hmem t ht x hx)
  have hDFc : ∀ t ∈ Ioo (-1 : ℝ) 2,
      ContinuousOn (fun x => fderiv ℝ f (p + t • h + x)) B := fun t ht =>
    hDc.comp (hshift t).continuousOn fun x hx => hball (hmem t ht x hx)
  have hder : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt (fun t => ∫ x in B, f (p + t • h + x))
      (∫ x in B, fderiv ℝ f (p + t • h + x) h) t := by
    intro t ht
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict B)
      (F := fun t x => f (p + t • h + x)) (F' := fun t x => fderiv ℝ f (p + t • h + x) h)
      (x₀ := t) (bound := fun _ => C * ‖h‖) (isOpen_Ioo.mem_nhds ht) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hFc s hs).aestronglyMeasurable hBm
    · exact (hFc t ht).integrableOn_compact (isCompact_closedBall _ _)
    · exact ((hDFc t ht).clm_apply continuousOn_const).aestronglyMeasurable hBm
    · refine ae_restrict_of_forall_mem hBm fun x hx s hs => ?_
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC _ (hmem s hs x hx)) (norm_nonneg _))
    · exact integrableOn_const hBfin
    · refine ae_restrict_of_forall_mem hBm fun x hx s hs => ?_
      have hd : HasFDerivAt f (fderiv ℝ f (p + s • h + x)) (p + s • h + x) :=
        ((hf.differentiableOn (by norm_num)).differentiableAt
          (ho.mem_nhds (hball (hmem s hs x hx)))).hasFDerivAt
      have hp : HasDerivAt (fun s : ℝ => p + s • h + x) h s := by
        simpa using (((hasDerivAt_id s).smul_const h).const_add p).add_const x
      exact hd.comp_hasDerivAt s hp
  have hbound : ∀ t ∈ Ioo (-1 : ℝ) 2,
      ‖∫ x in B, fderiv ℝ f (p + t • h + x) h‖ ≤ ‖h‖ * ∫ x in Ω, ‖fderiv ℝ f x‖ := by
    intro t ht
    have hi : IntegrableOn (fun x => ‖h‖ * ‖fderiv ℝ f (p + t • h + x)‖) B :=
      ((hDFc t ht).norm.const_smul ‖h‖).integrableOn_compact (isCompact_closedBall _ _)
    have h1 : ‖∫ x in B, fderiv ℝ f (p + t • h + x) h‖ ≤
        ∫ x in B, ‖h‖ * ‖fderiv ℝ f (p + t • h + x)‖ := by
      refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun x => ?_)
      rw [mul_comm]
      exact ContinuousLinearMap.le_opNorm _ _
    refine h1.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [setIntegral_closedBall_translate (fun y => ‖fderiv ℝ f y‖) (p + t • h) r]
    refine setIntegral_mono_set hint (Eventually.of_forall fun x => norm_nonneg _) ?_
    refine LE.le.eventuallyLE fun y hy => hball ?_
    have hy' : y - (p + t • h) ∈ B := by
      simpa [hB, dist_eq_norm] using hy
    have := hmem t ht _ hy'
    simpa using this
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => ∫ x in B, f (p + t • h + x))
    (fun t ht => (hder t (hsub ht)).hasDerivWithinAt)
    (fun t ht => hbound t (hsub (Ico_subset_Icc_self ht)))
  simpa using this

/-- `C¹` functions with integrable gradient and a fixed `1/2`-Hölder constant. -/
def HolderClass (Ω : Set (EuclideanSpace ℝ (Fin n))) (A : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 1 f Ω ∧ IntegrableOn (fun x => ‖fderiv ℝ f x‖) Ω ∧
    ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ A * Real.sqrt ‖x - y‖

/-- Two points are linked when a small total gradient forces nearly equal values. -/
def Linked (Ω : Set (EuclideanSpace ℝ (Fin n))) (A : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ f, HolderClass Ω A f → ∫ z in Ω, ‖fderiv ℝ f z‖ < δ → |f x - f y| < η

lemma Linked.symm {A : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (h : Linked Ω A x y) :
    Linked Ω A y x := by
  intro η hη
  obtain ⟨δ, hδ, H⟩ := h η hη
  exact ⟨δ, hδ, fun f hf hg => by rw [abs_sub_comm]; exact H f hf hg⟩

lemma Linked.trans {A : ℝ} {x y z : EuclideanSpace ℝ (Fin n)} (h : Linked Ω A x y)
    (h' : Linked Ω A y z) : Linked Ω A x z := by
  intro η hη
  obtain ⟨δ, hδ, H⟩ := h (η / 2) (by positivity)
  obtain ⟨δ', hδ', H'⟩ := h' (η / 2) (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', fun f hf hg => ?_⟩
  have h1 := H f hf (hg.trans_le (min_le_left _ _))
  have h2 := H' f hf (hg.trans_le (min_le_right _ _))
  linarith [abs_sub_le (f x) (f y) (f z)]

/-- The average over a ball is close to the central value. -/
lemma average_close {A r : ℝ} (hA : 0 ≤ A) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HolderClass Ω A f) {q : EuclideanSpace ℝ (Fin n)} (hr : 0 < r)
    (hq : closedBall q r ⊆ Ω) :
    |(∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) r, f (q + x)) -
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) * f q| ≤
      A * Real.sqrt r * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
  set B := closedBall (0 : EuclideanSpace ℝ (Fin n)) r with hB
  have hBfin : volume B < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hmem : ∀ x ∈ B, q + x ∈ Ω := fun x hx => hq (by
    have hx' : ‖x‖ ≤ r := by simpa [hB] using hx
    simpa [dist_eq_norm] using hx')
  have hc : ContinuousOn (fun x => f (q + x)) B :=
    hf.1.continuousOn.comp (by fun_prop) hmem
  have hi : IntegrableOn (fun x => f (q + x)) B := hc.integrableOn_compact (isCompact_closedBall _ _)
  have h1 : (∫ x in B, f (q + x)) - volume.real B * f q = ∫ x in B, (f (q + x) - f q) := by
    rw [integral_sub hi (integrableOn_const hBfin.ne), setIntegral_const, smul_eq_mul]
  rw [h1, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const hBfin fun x hx => ?_
  have hx' : ‖x‖ ≤ r := by simpa [hB] using hx
  have h2 := hf.2.2 _ (hmem x hx) q (hq (mem_closedBall_self hr.le))
  rw [add_sub_cancel_left] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx') hA)

/-- Every point is linked to all nearby points. -/
lemma linked_nearby (ho : IsOpen Ω) {A : ℝ} (hA : 0 ≤ A) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ Ω) : ∃ ρ > 0, ∀ y ∈ ball p ρ, Linked Ω A p y := by
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 ho p hp
  refine ⟨R / 4, by positivity, fun y hy η hη => ?_⟩
  set ρ := R / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have hball : closedBall p (3 * ρ) ⊆ Ω :=
    (closedBall_subset_ball (by rw [hρdef]; linarith)).trans hRsub
  set h := y - p with hh
  have hhn : ‖h‖ < ρ := by simpa [hh, dist_eq_norm] using hy
  -- a radius for which the Hölder error is below `η / 4`
  obtain ⟨r, hr0, hrρ, hrη⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ A * Real.sqrt r < η / 4 := by
    have hlim : Tendsto (fun r : ℝ => A * Real.sqrt r) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => A * Real.sqrt r) (𝓝 0) (𝓝 (A * Real.sqrt 0)) :=
        (continuous_const.mul Real.continuous_sqrt).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have h1 := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    obtain ⟨r, hr1, hr2⟩ := (h1.and (Ioc_mem_nhdsGT hρ)).exists
    exact ⟨r, hr2.1, hr2.2, hr1⟩
  set B := closedBall (0 : EuclideanSpace ℝ (Fin n)) r with hB
  set v := volume.real B with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (measure_closedBall_pos volume _ hr0).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨η * v / (4 * (ρ + 1)), by positivity, fun f hf hg => ?_⟩
  have hpr : closedBall p r ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hball
  have hyr : closedBall (p + h) r ⊆ Ω := by
    refine (closedBall_subset_closedBall' ?_).trans hball
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith
  have h1 := average_close hA hf hr0 hpr
  have h2 := average_close hA hf hr0 hyr
  have h3 := translate_integral_sub_le ho hf.1 hf.2.1 hrρ hhn hball
  have hI : 0 ≤ ∫ z in Ω, ‖fderiv ℝ f z‖ := integral_nonneg fun _ => norm_nonneg _
  have h4 : ‖h‖ * ∫ z in Ω, ‖fderiv ℝ f z‖ ≤ η / 4 * v := by
    have h5 : ‖h‖ * ∫ z in Ω, ‖fderiv ℝ f z‖ ≤ (ρ + 1) * (η * v / (4 * (ρ + 1))) :=
      mul_le_mul (by linarith) hg.le hI (by positivity)
    have h6 : (ρ + 1) * (η * v / (4 * (ρ + 1))) = η / 4 * v := by field_simp
    linarith
  have hyp : p + h = y := by simp [hh]
  rw [hyp] at h2 h3
  rw [← hB, ← hv] at h1 h2
  rw [← hB] at h3
  have h7 : A * Real.sqrt r * v < η / 4 * v := mul_lt_mul_of_pos_right hrη hv0
  rw [abs_le] at h1 h2 h3
  have h8 : v * |f p - f y| < v * η := by
    rw [← abs_of_pos hv0, ← abs_mul, abs_of_pos hv0, abs_lt]
    constructor <;> nlinarith
  exact lt_of_mul_lt_mul_left h8 hv0.le

/-- On a bounded connected open set, a small total gradient forces a small oscillation,
uniformly over a Hölder class. -/
theorem small_gradient_small_oscillation (ho : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hconn : IsConnected Ω) {A : ℝ} (hA : 0 ≤ A) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ f, HolderClass Ω A f → ∫ z in Ω, ‖fderiv ℝ f z‖ < δ →
      ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| < η := by
  have hlink : ∀ x ∈ Ω, ∀ y ∈ Ω, Linked Ω A x y := by
    intro x hx y hy
    refine hconn.isPreconnected.induction₂ (Linked Ω A) (fun p hp => ?_)
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hx hy
    obtain ⟨ρ, hρ, H⟩ := linked_nearby ho hA hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hρ)] with y hy using H y hy
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨r, hr0, hrη⟩ : ∃ r : ℝ, 0 < r ∧ A * Real.sqrt r < η / 4 := by
    have hlim : Tendsto (fun r : ℝ => A * Real.sqrt r) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => A * Real.sqrt r) (𝓝 0) (𝓝 (A * Real.sqrt 0)) :=
        (continuous_const.mul Real.continuous_sqrt).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have h1 := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    obtain ⟨r, hr1, hr2⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, hr2, hr1⟩
  have htb : TotallyBounded Ω := hbd.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨t, htsub, htfin, htcov⟩ := Metric.finite_approx_of_totallyBounded htb r hr0
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ t, ∀ f, HolderClass Ω A f →
      ∫ w in Ω, ‖fderiv ℝ f w‖ < δ → |f x₀ - f z| < η / 4 := by
    refine (eventually_all_finite htfin).2 fun z hz => ?_
    obtain ⟨δ, hδ, H⟩ := hlink x₀ hx₀ z (htsub hz) (η / 4) (by positivity)
    filter_upwards [Ioc_mem_nhdsGT hδ] with δ' hδ' f hf hg
    exact H f hf (hg.trans_le hδ'.2)
  obtain ⟨δ, hδH, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun f hf hg => ?_⟩
  have hbase : ∀ x ∈ Ω, |f x₀ - f x| < η / 2 := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htcov hx)
    have h1 := hδH z hz f hf hg
    have h2 := hf.2.2 z (htsub hz) x hx
    have h3 : ‖z - x‖ ≤ r := by
      rw [← dist_eq_norm, dist_comm]; exact (mem_ball.1 hxz).le
    have h4 : A * Real.sqrt ‖z - x‖ ≤ A * Real.sqrt r :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) hA
    linarith [abs_sub_le (f x₀) (f z) (f x)]
  intro x hx y hy
  have h1 := hbase x hx
  have h2 := hbase y hy
  rw [abs_sub_comm] at h1
  linarith [abs_sub_le (f x) (f x₀) (f y)]

end Oscillation

section Time

/-- A nonincreasing function on `[1, ∞)` that is bounded below has small drops eventually. -/
lemma eventually_small_drop {E : ℝ → ℝ} (hanti : AntitoneOn E (Ici 1)) (h0 : ∀ t ≥ 1, 0 ≤ E t)
    {σ : ℝ} (hσ : 0 < σ) : ∃ T ≥ 1, ∀ s ≥ T, ∀ t ≥ s, E s - E t < σ := by
  have hne : (E '' Ici 1).Nonempty := ⟨E 1, 1, by simp, rfl⟩
  have hbb : BddBelow (E '' Ici 1) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact h0 t ht⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf (E '' Ici 1) < sInf (E '' Ici 1) + σ by linarith)
  have hT' : (1 : ℝ) ≤ T := hT
  refine ⟨T, hT', fun s hs t ht => ?_⟩
  have h1 : E s ≤ E T := hanti hT (mem_Ici.2 (hT'.trans hs)) hs
  have h2 : sInf (E '' Ici 1) ≤ E t :=
    csInf_le hbb ⟨t, mem_Ici.2 (hT'.trans (le_trans hs ht)), rfl⟩
  linarith

/-- A differentiable function whose derivative is at most `c` grows at rate at most `c`. -/
lemma sub_le_of_deriv_le {W W' : ℝ → ℝ} {c s t : ℝ} (hst : s ≤ t)
    (hW : ∀ r ∈ Icc s t, HasDerivAt W (W' r) r) (hc : ∀ r ∈ Icc s t, W' r ≤ c) :
    W t - W s ≤ c * (t - s) := by
  refine (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le
    (fun r hr => (hW r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hW r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    (fun r hr => ?_) s (left_mem_Icc.2 hst) t (right_mem_Icc.2 hst) hst
  rw [(hW r (interior_subset hr)).deriv]
  exact hc r (interior_subset hr)

/-- The energy is nonincreasing. -/
lemma antitoneOn_of_dissipation {E E' D : ℝ → ℝ} (hE : ∀ t ≥ 1, HasDerivAt E (E' t) t)
    (hED : ∀ t ≥ 1, E' t ≤ -D t) (hD : ∀ t ≥ 1, 0 ≤ D t) : AntitoneOn E (Ici 1) := by
  intro s hs t _ hst
  have hs' : (1 : ℝ) ≤ s := hs
  have := sub_le_of_deriv_le (c := 0) hst (fun r hr => hE r (hs'.trans hr.1))
    (fun r hr => by linarith [hED r (hs'.trans hr.1), hD r (hs'.trans hr.1)])
  linarith

/-- A bounded quantity with a coercive dissipation and a source controlled by the square root
of an integrable dissipation tends to zero. -/
theorem tendsto_zero_of_dissipation {V V' G E E' D e : ℝ → ℝ} {κ C M Vm : ℝ}
    (hκ : 0 < κ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hV0 : ∀ t ≥ 1, 0 ≤ V t) (hVm : ∀ t ≥ 1, V t ≤ Vm)
    (hV : ∀ t ≥ 1, HasDerivAt V (V' t) t) (hV' : ∀ t ≥ 1, V' t ≤ -κ * G t + C * e t)
    (hG0 : ∀ t ≥ 1, 0 ≤ G t)
    (hE0 : ∀ t ≥ 1, 0 ≤ E t) (hE : ∀ t ≥ 1, HasDerivAt E (E' t) t)
    (hED : ∀ t ≥ 1, E' t ≤ -D t) (hD : ∀ t ≥ 1, 0 ≤ D t)
    (he : ∀ t ≥ 1, e t ^ 2 ≤ M * D t)
    (hGV : ∀ η > 0, ∃ δ > 0, ∀ t ≥ 1, G t < δ → V t < η) :
    Tendsto V atTop (𝓝 0) := by
  have hanti := antitoneOn_of_dissipation hE hED hD
  have key : ∀ η > 0, ∃ T : ℝ, ∀ t ≥ T, V t < η := by
    intro η hη
    obtain ⟨δ, hδ, hδV⟩ := hGV (η / 3) (by positivity)
    have hVm0 : 0 ≤ Vm := (hV0 1 le_rfl).trans (hVm 1 le_rfl)
    set L := (Vm + η) / (κ * δ) with hL
    have hLpos : 0 < L := by positivity
    set θ := η / (3 * (C + 1) * L) with hθ
    have hθpos : 0 < θ := by positivity
    have hCθL : C * θ * L ≤ η / 3 := by
      have h1 : (C + 1) * θ * L = η / 3 := by rw [hθ]; field_simp
      have h2 : 0 ≤ θ * L := by positivity
      nlinarith
    set Q := C * M / θ with hQ
    have hQ0 : 0 ≤ Q := by positivity
    -- Young's inequality for the source
    have hyoung : ∀ t ≥ 1, C * e t ≤ C * θ + Q * D t := by
      intro t ht
      have h1 : e t ≤ θ + M * D t / θ := by
        have h2 : e t * θ ≤ θ ^ 2 + M * D t := by
          nlinarith [he t ht, sq_nonneg (e t - θ), sq_nonneg (e t + θ), sq_nonneg θ]
        have h3 : θ + M * D t / θ = (θ ^ 2 + M * D t) / θ := by field_simp
        rw [h3, le_div_iff₀ hθpos]
        exact h2
      have h4 := mul_le_mul_of_nonneg_left h1 hC
      have h5 : C * (θ + M * D t / θ) = C * θ + Q * D t := by rw [hQ]; ring
      linarith
    obtain ⟨T, hT1, hT⟩ := eventually_small_drop hanti hE0
      (show 0 < η / (3 * (Q + 1)) by positivity)
    have hdrop : ∀ s ≥ T, ∀ t ≥ s, Q * (E s - E t) < η / 3 := by
      intro s hs t ht
      have h1 := hT s hs t ht
      have h0 : 0 ≤ E s - E t := by
        have := hanti (mem_Ici.2 (hT1.trans hs)) (mem_Ici.2 (hT1.trans (le_trans hs ht))) ht
        linarith
      have h2 : (Q + 1) * (E s - E t) < (Q + 1) * (η / (3 * (Q + 1))) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
      have h3 : (Q + 1) * (η / (3 * (Q + 1))) = η / 3 := by field_simp
      linarith
    -- growth of `V + Q E` along a window
    have hgrow : ∀ s ≥ T, ∀ t ≥ s, ∀ g : ℝ, (∀ r ∈ Icc s t, g ≤ G r) →
        V t ≤ V s + Q * (E s - E t) + (C * θ - κ * g) * (t - s) := by
      intro s hs t ht g hg
      have h1s : ∀ r ∈ Icc s t, (1 : ℝ) ≤ r := fun r hr => (hT1.trans hs).trans hr.1
      have := sub_le_of_deriv_le (W := fun r => V r + Q * E r)
        (W' := fun r => V' r + Q * E' r) (c := C * θ - κ * g) ht
        (fun r hr => (hV r (h1s r hr)).add ((hE r (h1s r hr)).const_mul Q))
        (fun r hr => by
          have h1 := hV' r (h1s r hr)
          have h2 := hyoung r (h1s r hr)
          have h3 := mul_le_mul_of_nonneg_left (hED r (h1s r hr)) hQ0
          have h4 := mul_le_mul_of_nonneg_left (hg r hr) hκ.le
          linarith)
      linarith
    refine ⟨T + L, fun t ht => ?_⟩
    have hsT : t - L ≥ T := by linarith
    have hst : t - L ≤ t := by linarith
    -- some time in the window has a small gradient
    obtain ⟨s, hs, hsG⟩ : ∃ s ∈ Icc (t - L) t, G s < δ := by
      by_contra hcon
      push Not at hcon
      have h1 := hgrow (t - L) hsT t hst δ hcon
      have h2 := hdrop (t - L) hsT t hst
      have h3 := hVm (t - L) (hT1.trans hsT)
      have h4 := hV0 t (by linarith)
      have h5 : κ * δ * L = Vm + η := by rw [hL]; field_simp
      have h6 : (C * θ - κ * δ) * (t - (t - L)) = C * θ * L - κ * δ * L := by ring
      linarith
    have hsT' : s ≥ T := le_trans hsT hs.1
    have h1 := hgrow s hsT' t hs.2 0 (fun r hr => hG0 r ((hT1.trans hsT').trans hr.1))
    have h2 := hdrop s hsT' t hs.2
    have h3 := hδV s (hT1.trans hsT') hsG
    have h4 : C * θ * (t - s) ≤ C * θ * L :=
      mul_le_mul_of_nonneg_left (by linarith [hs.1]) (by positivity)
    have h5 : (C * θ - κ * 0) * (t - s) = C * θ * (t - s) := by ring
    linarith
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨T, hT⟩ := key η hη
  refine ⟨max T 1, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hV0 t ((le_max_right _ _).trans ht))]
  exact hT t ((le_max_left _ _).trans ht)

/-- A Lipschitz function asymptotic to an integrable dissipation tends to zero. -/
theorem tendsto_zero_of_lipschitz_dissipation {q E E' D : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hq0 : ∀ t ≥ 1, 0 ≤ q t)
    (hqL : ∀ s ≥ 1, ∀ t ≥ s, |q t - q s| ≤ Λ * (t - s))
    (hE0 : ∀ t ≥ 1, 0 ≤ E t) (hE : ∀ t ≥ 1, HasDerivAt E (E' t) t)
    (hED : ∀ t ≥ 1, E' t ≤ -D t) (hD : ∀ t ≥ 1, 0 ≤ D t)
    (hDq : Tendsto (fun t => D t - q t) atTop (𝓝 0)) :
    Tendsto q atTop (𝓝 0) := by
  have hanti := antitoneOn_of_dissipation hE hED hD
  rw [Metric.tendsto_atTop]
  intro η hη
  set σ := η / 4 with hσ
  have hσ0 : 0 < σ := by positivity
  set h := σ / (Λ + 1) with hh
  have hh0 : 0 < h := by positivity
  have hΛh : Λ * h ≤ σ := by
    have h1 : (Λ + 1) * h = σ := by rw [hh]; field_simp
    nlinarith
  obtain ⟨T, hT1, hT⟩ := eventually_small_drop hanti hE0 (show 0 < 2 * σ * h by positivity)
  obtain ⟨T', hT'⟩ := Metric.tendsto_atTop.1 hDq σ hσ0
  refine ⟨max T T', fun t ht => ?_⟩
  have htT : t ≥ T := (le_max_left _ _).trans ht
  have htT' : t ≥ T' := (le_max_right _ _).trans ht
  have ht1 : (1 : ℝ) ≤ t := hT1.trans htT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hq0 t ht1)]
  by_contra hcon
  push Not at hcon
  have hdiss : ∀ r ∈ Icc t (t + h), E' r ≤ -(2 * σ) := by
    intro r hr
    have hr1 : (1 : ℝ) ≤ r := ht1.trans hr.1
    have h1 := (abs_le.1 (hqL t ht1 r hr.1)).1
    have h2 : Λ * (r - t) ≤ Λ * h := mul_le_mul_of_nonneg_left (by linarith [hr.2]) hΛ
    have h3 := hT' r (le_trans htT' hr.1)
    rw [Real.dist_eq, sub_zero] at h3
    have h4 := (abs_lt.1 h3).1
    have h5 := hED r hr1
    linarith
  have h1 := sub_le_of_deriv_le (show t ≤ t + h by linarith)
    (fun r hr => hE r (ht1.trans hr.1)) hdiss
  have h2 := hT t htT (t + h) (by linarith)
  have h3 : -(2 * σ) * (t + h - t) = -(2 * σ * h) := by ring
  linarith

end Time

section Mean

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}

/-- The variance on a set of measure one. -/
lemma integral_sq_sub_mean (hvol : μ S = 1) {f : X → ℝ} (hf : IntegrableOn f S μ)
    (hf2 : IntegrableOn (fun x => f x ^ 2) S μ) (m : ℝ) (hm : m = ∫ x in S, f x ∂μ) :
    ∫ x in S, (f x - m) ^ 2 ∂μ = (∫ x in S, f x ^ 2 ∂μ) - m ^ 2 := by
  have hreal : μ.real S = 1 := by simp [Measure.real, hvol]
  have hc : IntegrableOn (fun _ : X => m ^ 2) S μ := integrableOn_const (by simp [hvol])
  have h1 : ∀ x, (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := fun x => by ring
  simp_rw [h1]
  have hi : IntegrableOn (fun x => f x ^ 2 - 2 * m * f x) S μ := hf2.sub (hf.const_mul (2 * m))
  rw [integral_add hi hc, integral_sub hf2 (hf.const_mul (2 * m)),
    integral_const_mul, setIntegral_const, hreal, ← hm]
  simp only [smul_eq_mul]
  ring

/-- A function of small oscillation is close to its mean. -/
lemma abs_sub_mean_le (hvol : μ S = 1) {f : X → ℝ}
    (hf : IntegrableOn f S μ) {η : ℝ} (hosc : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ η) :
    ∀ x ∈ S, |f x - ∫ y in S, f y ∂μ| ≤ η := by
  intro x hx
  have hreal : μ.real S = 1 := by simp [Measure.real, hvol]
  have hfin : μ S < ⊤ := by simp [hvol]
  have h1 : f x - ∫ y in S, f y ∂μ = ∫ y in S, (f x - f y) ∂μ := by
    have hc : IntegrableOn (fun _ : X => f x) S μ := integrableOn_const hfin.ne
    rw [integral_sub hc hf, setIntegral_const, hreal, one_smul]
  rw [h1, ← Real.norm_eq_abs]
  have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := S) (f := fun y => f x - f y)
    (C := η) hfin (fun y hy => hosc x hx y hy)
  simpa [hreal] using this

end Mean

/-! ## The doubling argument -/

/-- Second-order necessary condition at a local maximum on the line. -/
lemma second_deriv_nonpos_of_isLocalMax {m m' : ℝ → ℝ} {m'' : ℝ} (hmax : IsLocalMax m 0)
    (h1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt m (m' s) s) (h2 : HasDerivAt m' m'' 0) : m'' ≤ 0 := by
  have hc : ContinuousAt (fun s => -m s) 0 := h1.self_of_nhds.continuousAt.neg
  have h := deriv_deriv_nonneg_of_isLocalMin (f := fun s => -m s) hmax.neg hc
  have h3 : deriv (fun s => -m s) =ᶠ[𝓝 0] fun s => -m' s := by
    filter_upwards [h1] with s hs using hs.fun_neg.deriv
  rw [h3.deriv_eq, h2.fun_neg.deriv] at h
  linarith

/-- First and second derivatives of a `C²` function along a line. -/
lemma line_derivs {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (v : EuclideanSpace ℝ (Fin n)) :
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => f (x + s • v))
      (fderiv ℝ f (x + s • v) v) s) ∧
    HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hcont : Continuous (fun s : ℝ => x + s • v) := by fun_prop
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa using hcont.tendsto 0
  refine ⟨?_, ?_⟩
  · filter_upwards [ht.eventually hev] with s hs
    exact hs.hasFDerivAt.comp_hasDerivAt s (hpath s)
  · have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hfd' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
        ((fun s : ℝ => x + s • v) 0) := by simpa using hfd.hasFDerivAt
    have hc := hfd'.comp_hasDerivAt (0 : ℝ) (hpath 0)
    simpa using hc.clm_apply (hasDerivAt_const (0 : ℝ) v)

/-- Derivatives of the penalty along a reflected pair of lines. -/
lemma penalty_line_derivs {A μ q c h₂ : ℝ} (hq : 0 < q) {h h₁ : ℝ → ℝ}
    (hh : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt h (h₁ s) s) (hh₁ : HasDerivAt h₁ h₂ 0) :
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt
      (fun s => A * (Real.sqrt (q ^ 2 + 2 * c * s) * Real.exp (μ * h s)))
      (A * (c / Real.sqrt (q ^ 2 + 2 * c * s) * Real.exp (μ * h s) +
        Real.sqrt (q ^ 2 + 2 * c * s) * (Real.exp (μ * h s) * (μ * h₁ s)))) s) ∧
    HasDerivAt (fun s => A * (c / Real.sqrt (q ^ 2 + 2 * c * s) * Real.exp (μ * h s) +
        Real.sqrt (q ^ 2 + 2 * c * s) * (Real.exp (μ * h s) * (μ * h₁ s))))
      (A * Real.exp (μ * h 0) * (-c ^ 2 / q ^ 3 + 2 * c * μ * h₁ 0 / q +
        q * (μ * h₂ + μ ^ 2 * h₁ 0 ^ 2))) 0 := by
  have hρ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => q ^ 2 + 2 * c * s) (2 * c) s := by
    intro s
    simpa using ((hasDerivAt_id s).const_mul (2 * c)).const_add (q ^ 2)
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < q ^ 2 + 2 * c * s := by
    have hcont : Continuous fun s : ℝ => q ^ 2 + 2 * c * s := by fun_prop
    exact hcont.continuousAt.eventually (lt_mem_nhds (by simpa using pow_pos hq 2))
  have hsqrt : ∀ s : ℝ, 0 < q ^ 2 + 2 * c * s → HasDerivAt
      (fun s => Real.sqrt (q ^ 2 + 2 * c * s)) (c / Real.sqrt (q ^ 2 + 2 * c * s)) s := by
    intro s hs
    refine ((hρ s).sqrt hs.ne').congr_deriv ?_
    rw [mul_div_mul_left _ _ (two_ne_zero)]
  have hexp : ∀ s : ℝ, HasDerivAt h (h₁ s) s → HasDerivAt (fun s => Real.exp (μ * h s))
      (Real.exp (μ * h s) * (μ * h₁ s)) s := fun s hs => (hs.const_mul μ).exp
  refine ⟨?_, ?_⟩
  · filter_upwards [hpos, hh] with s hs1 hs2
    exact ((hsqrt s hs1).mul (hexp s hs2)).const_mul A
  · have h0 : 0 < q ^ 2 + 2 * c * 0 := by simpa using pow_pos hq 2
    have hs0 : Real.sqrt (q ^ 2 + 2 * c * 0) = q := by
      rw [mul_zero, add_zero, Real.sqrt_sq hq.le]
    have hS := hsqrt 0 h0
    have hE := hexp 0 hh.self_of_nhds
    have hI : HasDerivAt (fun s => c / Real.sqrt (q ^ 2 + 2 * c * s)) (-c ^ 2 / q ^ 3) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) c).div hS (by rw [hs0]; exact hq.ne')).congr_deriv ?_
      rw [hs0]
      field_simp
      ring
    refine (((hI.fun_mul hE).fun_add (hS.fun_mul
      (hE.fun_mul (hh₁.const_mul μ)))).const_mul A).congr_deriv ?_
    simp only [hs0]
    field_simp
    ring

/-- The doubling penalty. -/
noncomputable def pen {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (A μ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  A * (Real.sqrt ‖x - y‖ * Real.exp (μ * (φ x + φ y)))

lemma pen_comm {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (A μ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : pen φ A μ x y = pen φ A μ y x := by
  rw [pen, pen, norm_sub_rev, add_comm (φ x)]

/-- At an interior maximum of the doubled function the Laplacians are strictly ordered, up to
terms of lower order in the separation. -/
theorem laplacian_sub_le_of_doubled_max {n : ℕ} {f φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {A μ G H : ℝ} (hfx : ContDiffAt ℝ 2 f x)
    (hfy : ContDiffAt ℝ 2 f y) (hφx : ContDiffAt ℝ 2 φ x) (hφy : ContDiffAt ℝ 2 φ y)
    (hxy : x ≠ y) (hA : 0 ≤ A) (hμ : 0 ≤ μ)
    (hGx : ‖fderiv ℝ φ x‖ ≤ G) (hGy : ‖fderiv ℝ φ y‖ ≤ G)
    (hHx : ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H) (hHy : ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ H)
    (hmax : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in 𝓝 (x, y),
      f p.1 - f p.2 - pen φ A μ p.1 p.2 ≤ f x - f y - pen φ A μ x y) :
    Δ f x - Δ f y ≤ A * Real.exp (μ * (φ x + φ y)) *
      (-1 / Real.sqrt ‖x - y‖ ^ 3 + n * (4 * μ * G / Real.sqrt ‖x - y‖ +
        Real.sqrt ‖x - y‖ * (2 * μ * H + 4 * μ ^ 2 * G ^ 2))) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set q := Real.sqrt ‖x - y‖ with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hr
  have hq2 : q ^ 2 = ‖x - y‖ := Real.sq_sqrt hr.le
  have hG : 0 ≤ G := (norm_nonneg _).trans hGx
  set e : EuclideanSpace ℝ (Fin n) := (‖x - y‖)⁻¹ • (x - y) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hxye : x - y = q ^ 2 • e := by
    rw [hq2, he, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) with hb
  set R := (ℝ ∙ e).reflection with hR
  have hRapp : ∀ v, -(R v) = v - (2 * inner ℝ e v) • e := by
    intro v
    rw [hR, Submodule.reflection_singleton_apply]
    simp only [hen, RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
    module
  have hnb : ∀ i, ‖b i‖ = 1 := fun i => b.norm_eq_one i
  have hnR : ∀ i, ‖-(R (b i))‖ = 1 := fun i => by
    rw [norm_neg, LinearIsometryEquiv.norm_map, hnb]
  -- the estimate along each reflected pair of directions
  have hi : ∀ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) -
      fderiv ℝ (fderiv ℝ f) y (R (b i)) (R (b i)) ≤
      A * Real.exp (μ * (φ x + φ y)) * (-(inner ℝ e (b i)) ^ 2 / q ^ 3 +
        (4 * μ * G / q + q * (2 * μ * H + 4 * μ ^ 2 * G ^ 2))) := by
    intro i
    set v := b i with hv
    set w := -(R v) with hw
    set c : ℝ := inner ℝ e v with hc
    have hc1 : |c| ≤ 1 := by
      have := abs_real_inner_le_norm e v
      rwa [hen, hnb i, one_mul] at this
    obtain ⟨hfx1, hfx2⟩ := line_derivs hfx v
    obtain ⟨hfy1, hfy2⟩ := line_derivs hfy w
    obtain ⟨hφx1, hφx2⟩ := line_derivs hφx v
    obtain ⟨hφy1, hφy2⟩ := line_derivs hφy w
    have hh1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => φ (x + s • v) + φ (y + s • w))
        (fderiv ℝ φ (x + s • v) v + fderiv ℝ φ (y + s • w) w) s := by
      filter_upwards [hφx1, hφy1] with s h1 h2 using h1.fun_add h2
    obtain ⟨hp1, hp2⟩ := penalty_line_derivs (A := A) (μ := μ) (c := c) hq0 hh1
      (hφx2.fun_add hφy2)
    -- the penalty along the two lines
    have hpen : ∀ᶠ s in 𝓝 (0 : ℝ), pen φ A μ (x + s • v) (y + s • w) =
        A * (Real.sqrt (q ^ 2 + 2 * c * s) *
          Real.exp (μ * (φ (x + s • v) + φ (y + s • w)))) := by
      have hcont : Continuous fun s : ℝ => q ^ 2 + 2 * c * s := by fun_prop
      have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < q ^ 2 + 2 * c * s :=
        hcont.continuousAt.eventually (lt_mem_nhds (by simpa using pow_pos hq0 2))
      filter_upwards [hpos] with s hs
      have h1 : x + s • v - (y + s • w) = (q ^ 2 + 2 * c * s) • e := by
        have h2 : x + s • v - (y + s • w) = (x - y) + s • (v - w) := by module
        rw [h2, hxye, hw, hRapp v, ← hc]
        module
      rw [pen, h1, norm_smul, hen, mul_one, Real.norm_eq_abs, abs_of_pos hs]
    have hlocal : IsLocalMax (fun s : ℝ => f (x + s • v) - f (y + s • w) -
        A * (Real.sqrt (q ^ 2 + 2 * c * s) *
          Real.exp (μ * (φ (x + s • v) + φ (y + s • w))))) 0 := by
      have hcont : Continuous fun s : ℝ => (x + s • v, y + s • w) := by fun_prop
      have ht : Tendsto (fun s : ℝ => (x + s • v, y + s • w)) (𝓝 0) (𝓝 (x, y)) := by
        simpa using hcont.tendsto 0
      have h0 := hpen.self_of_nhds
      filter_upwards [ht.eventually hmax, hpen] with s h1 h2
      simp only [zero_smul, add_zero] at h0 ⊢
      rw [← h0, ← h2]
      exact h1
    have hsecond := second_deriv_nonpos_of_isLocalMax hlocal
      (by
        filter_upwards [hfx1, hfy1, hp1] with s h1 h2 h3 using (h1.fun_sub h2).fun_sub h3)
      ((hfx2.fun_sub hfy2).fun_sub hp2)
    simp only [zero_smul, add_zero] at hsecond
    have hww : fderiv ℝ (fderiv ℝ f) y w w =
        fderiv ℝ (fderiv ℝ f) y (R v) (R v) := by
      simp [hw]
    rw [hww] at hsecond
    -- bounds for the lower-order terms
    set k := fderiv ℝ φ x v + fderiv ℝ φ y w with hk
    set l := fderiv ℝ (fderiv ℝ φ) x v v + fderiv ℝ (fderiv ℝ φ) y w w with hl
    have hk1 : |k| ≤ 2 * G := by
      have h1 := (fderiv ℝ φ x).le_opNorm v
      have h2 := (fderiv ℝ φ y).le_opNorm w
      rw [hnb i, mul_one, Real.norm_eq_abs] at h1
      rw [hnR i, mul_one, Real.norm_eq_abs] at h2
      have h3 := abs_add_le (fderiv ℝ φ x v) (fderiv ℝ φ y w)
      rw [← hk] at h3
      linarith
    have hl1 : l ≤ 2 * H := by
      have h1 := (fderiv ℝ (fderiv ℝ φ) x).le_opNorm₂ v v
      have h2 := (fderiv ℝ (fderiv ℝ φ) y).le_opNorm₂ w w
      rw [hnb i, mul_one, mul_one, Real.norm_eq_abs] at h1
      rw [hnR i, mul_one, mul_one, Real.norm_eq_abs] at h2
      have h3 := le_abs_self (fderiv ℝ (fderiv ℝ φ) x v v)
      have h4 := le_abs_self (fderiv ℝ (fderiv ℝ φ) y w w)
      rw [hl]
      linarith
    have hck : c * k ≤ 2 * G := by
      have h1 : |c * k| ≤ 1 * (2 * G) := by
        rw [abs_mul]
        exact mul_le_mul hc1 hk1 (abs_nonneg _) zero_le_one
      linarith [le_abs_self (c * k)]
    have hk2 : k ^ 2 ≤ 4 * G ^ 2 := by
      have h1 : |k| ^ 2 ≤ (2 * G) ^ 2 := pow_le_pow_left₀ (abs_nonneg k) hk1 2
      rw [sq_abs] at h1
      linarith
    have hb1 : 2 * c * μ * k / q ≤ 4 * μ * G / q := by
      refine div_le_div_of_nonneg_right ?_ hq0.le
      have := mul_le_mul_of_nonneg_left hck hμ
      linarith
    have hb2 : q * (μ * l + μ ^ 2 * k ^ 2) ≤ q * (2 * μ * H + 4 * μ ^ 2 * G ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hq0.le
      have h1 := mul_le_mul_of_nonneg_left hl1 hμ
      have h2 := mul_le_mul_of_nonneg_left hk2 (sq_nonneg μ)
      linarith
    have hAe : 0 ≤ A * Real.exp (μ * (φ x + φ y)) := mul_nonneg hA (Real.exp_pos _).le
    have hfinal : A * Real.exp (μ * (φ x + φ y)) * (-c ^ 2 / q ^ 3 + 2 * c * μ * k / q +
        q * (μ * l + μ ^ 2 * k ^ 2)) ≤ A * Real.exp (μ * (φ x + φ y)) *
        (-c ^ 2 / q ^ 3 + (4 * μ * G / q + q * (2 * μ * H + 4 * μ ^ 2 * G ^ 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) hAe
    linarith
  have hΔx : Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp [iteratedFDeriv_two_apply]
  have hΔy : Δ f y = ∑ i, fderiv ℝ (fderiv ℝ f) y (R (b i)) (R (b i)) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map R)]
    simp [iteratedFDeriv_two_apply]
  have hpars : ∑ i, (inner ℝ e (b i)) ^ 2 = 1 := by
    have h1 := b.sum_sq_norm_inner_left e
    simp only [Real.norm_eq_abs, sq_abs, hen, one_pow] at h1
    exact h1
  rw [hΔx, hΔy, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib, hpars,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin,
    nsmul_eq_mul]

/-- At a boundary point the penalty increases strictly in the outward direction. -/
theorem pen_deriv_pos {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {A μ κ H : ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hxy : x ≠ y) (hA : 0 < A) (hμ0 : 0 ≤ μ) (hκ : κ ≤ ‖gradient φ x‖ ^ 2) (hμ : H < 2 * (μ * κ))
    (hquad : -(H * ‖x - y‖ ^ 2) ≤ fderiv ℝ φ x (x - y)) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      HasFDerivAt (fun z => pen φ A μ z y) L x ∧ 0 < L (gradient φ x) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set q := Real.sqrt ‖x - y‖ with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hr
  have hq2 : q ^ 2 = ‖x - y‖ := Real.sq_sqrt hr.le
  set g := gradient φ x with hg
  have hgg : fderiv ℝ φ x g = ‖g‖ ^ 2 := by rw [hg, fderiv_gradient_self]
  set p := fderiv ℝ φ x (x - y) with hp
  have hin : inner ℝ (x - y) g = p := by
    rw [real_inner_comm, hg, gradient, InnerProductSpace.toDual_symm_apply]
  obtain ⟨D, h1, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => ‖z - y‖ ^ 2) D x ∧ D g = 2 * p := by
    refine ⟨_, ((hasFDerivAt_id x).sub_const y).norm_sq, ?_⟩
    rw [← hin]
    simp [-map_sub]
  have hs : Real.sqrt (‖x - y‖ ^ 2) = ‖x - y‖ := Real.sqrt_sq hr.le
  have h3 := (h1.sqrt (pow_pos hr 2).ne').sqrt (by rw [hs]; exact hr.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at h3
  set E := Real.exp (μ * (φ x + φ y)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hE : HasFDerivAt (fun z => Real.exp (μ * (φ z + φ y))) (E • (μ • fderiv ℝ φ x)) x :=
    ((hφ.hasFDerivAt.add_const (φ y)).const_mul μ).exp
  refine ⟨_, (h3.fun_mul hE).const_mul A, ?_⟩
  have hval : q * (E * (μ * ‖g‖ ^ 2)) + E * (1 / (2 * q) * (1 / (2 * q ^ 2) * (2 * p))) =
      E / (2 * q ^ 3) * (2 * μ * ‖g‖ ^ 2 * q ^ 4 + p) := by
    field_simp
  have hmain : 0 < q * (E * (μ * ‖g‖ ^ 2)) +
      E * (1 / (2 * q) * (1 / (2 * q ^ 2) * (2 * p))) := by
    rw [hval]
    have h4 : 0 < q ^ 4 := by positivity
    have h5 : -(H * q ^ 4) ≤ p := by
      have : H * q ^ 4 = H * ‖x - y‖ ^ 2 := by rw [← hq2]; ring
      linarith
    have h6 : μ * κ ≤ μ * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_left hκ hμ0
    have h7 : H * q ^ 4 < 2 * μ * ‖g‖ ^ 2 * q ^ 4 :=
      mul_lt_mul_of_pos_right (by linarith) h4
    have h8 : 0 < E / (2 * q ^ 3) := by positivity
    exact mul_pos h8 (by linarith)
  have hgoal := mul_pos hA hmain
  rw [hq2] at hgoal
  simp only [smul_apply, add_apply, smul_eq_mul, hgg, hD]
  exact hgoal

/-- Uniform constants describing the geometry of the domain. -/
theorem exists_geometry_constants {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) :
    ∃ κ G H P : ℝ, 0 < κ ∧ 0 ≤ G ∧ 0 ≤ H ∧ 0 ≤ P ∧
      (∀ x ∈ closure Ω, x ∉ Ω → κ ≤ ‖gradient φ x‖ ^ 2) ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ φ x‖ ≤ G) ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H) ∧
      (∀ x ∈ closure Ω, |φ x| ≤ P) ∧
      ∀ x ∈ closure Ω, x ∉ Ω → ∀ y ∈ closure Ω,
        -(H * ‖x - y‖ ^ 2) ≤ fderiv ℝ φ x (x - y) := by
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hD1 : ContDiff ℝ 1 (fderiv ℝ φ) :=
    (contDiff_infty.1 hΩ.smooth 2).fderiv_right (by norm_num)
  obtain ⟨P, hP⟩ := hcl.exists_bound_of_continuousOn hΩ.smooth.continuous.continuousOn
  obtain ⟨G, hG⟩ := hcl.exists_bound_of_continuousOn hD1.continuous.continuousOn
  obtain ⟨ρ, hρ⟩ := hcl.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hD2c : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ φ) z‖)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
    (continuous_norm.comp (hD1.continuous_fderiv (by norm_num))).continuousOn
  obtain ⟨H, hHn⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)
    |>.exists_bound_of_continuousOn hD2c
  have hH : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ H := fun z hz => (le_abs_self _).trans (hHn z hz)
  have hH' : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ |H| := fun z hz => (hH z hz).trans (le_abs_self H)
  have hgradcont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hD1.continuous
  have hbd : IsCompact (closure Ω \ Ω) := hcl.diff hΩ.isOpen
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ closure Ω \ Ω, κ ≤ ‖gradient φ x‖ ^ 2 := by
    rcases (closure Ω \ Ω).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z, hz, hmin⟩ := hbd.exists_isMinOn h (hgradcont.norm.pow 2).continuousOn
      refine ⟨‖gradient φ z‖ ^ 2, ?_, fun x hx => hmin hx⟩
      exact pow_pos (norm_pos_iff.2
        (hΩ.gradient_ne_zero z (phi_eq_zero hΩ hz.1 hz.2))) 2
  refine ⟨κ, |G|, |H|, |P|, hκ0, abs_nonneg _, abs_nonneg _, abs_nonneg _,
    fun x hx hx' => hκ x ⟨hx, hx'⟩, fun x hx => (hG x hx).trans (le_abs_self G),
    fun x hx => hH' x (hρ hx), fun x hx => (hP x hx).trans (le_abs_self P), ?_⟩
  intro x hx hx' y hy
  -- Taylor's estimate on the convex set cut out by the two balls
  set s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ∩ Metric.closedBall x ‖y - x‖
    with hs
  have hsconv : Convex ℝ s := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hxs : x ∈ s := ⟨hρ hx, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hys : y ∈ s := ⟨hρ hy, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  have hgradbd : ∀ z ∈ s, ‖fderiv ℝ φ z - fderiv ℝ φ x‖ ≤ |H| * ‖y - x‖ := by
    intro z hz
    have h1 := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fderiv ℝ φ)
      (f' := fderiv ℝ (fderiv ℝ φ)) (C := |H|)
      (fun w _ => ((hD1.differentiable (by norm_num)) w).hasFDerivAt.hasFDerivWithinAt)
      hH' hxs.1 hz.1
    have h2 : ‖z - x‖ ≤ ‖y - x‖ := by
      have := hz.2
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg H))
  have hT := hsconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := φ)
    (f' := fderiv ℝ φ) (φ := fderiv ℝ φ x) (C := |H| * ‖y - x‖)
    (fun z _ => ((hΩ.smooth.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt)
    hgradbd hxs hys
  rw [phi_eq_zero hΩ hx hx', sub_zero, Real.norm_eq_abs] at hT
  have h1 := (abs_le.1 hT).1
  have h2 := phi_nonpos hΩ hy
  have h3 : fderiv ℝ φ x (x - y) = -fderiv ℝ φ x (y - x) := by
    rw [← map_neg, neg_sub]
  rw [h3, norm_sub_rev x y]
  have h4 : |H| * ‖y - x‖ * ‖y - x‖ = |H| * ‖y - x‖ ^ 2 := by ring
  linarith

/-- A function with a one-sided maximum at the right endpoint has nonnegative derivative. -/
lemma deriv_nonneg_of_left_max {f : ℝ → ℝ} {a t₀ f' : ℝ} (ha : a < t₀)
    (hf : HasDerivAt f f' t₀) (hmax : ∀ t ∈ Icc a t₀, f t ≤ f t₀) : 0 ≤ f' := by
  have hseg : segment ℝ t₀ a ⊆ Icc a t₀ :=
    (convex_Icc a t₀).segment_subset (right_mem_Icc.2 ha.le) (left_mem_Icc.2 ha.le)
  have htan := sub_mem_posTangentConeAt_of_segment_subset hseg
  have hm : IsLocalMaxOn f (Icc a t₀) t₀ := (isMaxOn_iff.2 hmax).localize
  have h := hm.hasFDerivWithinAt_nonpos hf.hasFDerivAt.hasFDerivWithinAt htan
  simp at h
  nlinarith

/-- A boundary point cannot maximize `±u` minus the penalty. -/
lemma no_boundary_max {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 2 f (closure Ω))
    (hN : CatalyticRD.NeumannBC Ω φ f) {σ A μ κ H : ℝ} (hA : 0 < A) (hμ0 : 0 ≤ μ)
    (hμ : H < 2 * (μ * κ)) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) (hxy : x ≠ y)
    (hκ : x ∉ Ω → κ ≤ ‖gradient φ x‖ ^ 2)
    (hquad : x ∉ Ω → -(H * ‖x - y‖ ^ 2) ≤ fderiv ℝ φ x (x - y))
    (hmax : ∀ z ∈ closure Ω, σ * f z - pen φ A μ z y ≤ σ * f x - pen φ A μ x y) : x ∈ Ω := by
  by_contra hin
  obtain ⟨L, hL, hLpos⟩ := pen_deriv_pos ((hΩ.smooth.differentiable (by simp)) x) hxy hA hμ0
    (hκ hin) hμ (hquad hin)
  have hU : HasFDerivWithinAt f (fderivWithin ℝ f (closure Ω) x) (closure Ω) x :=
    ((hf x hx).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hG : HasFDerivWithinAt (fun z => pen φ A μ z y - σ * f z)
      (L - σ • fderivWithin ℝ f (closure Ω) x) (closure Ω) x :=
    hL.hasFDerivWithinAt.fun_sub (hU.const_mul σ)
  have hb := boundary_deriv_nonpos hΩ hx hin hG (fun z hz => by linarith [hmax z hz])
  have hfr : x ∈ frontier Ω := by
    rw [hΩ.isOpen.frontier_eq]
    exact ⟨hx, hin⟩
  rw [sub_apply, smul_apply, hN x hfr, smul_zero, sub_zero] at hb
  linarith

/-- The second-order bracket is uniformly negative at small separation. -/
lemma bracket_le {N a₁ a₂ q r₀ : ℝ} (hN : 0 ≤ N) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hq0 : 0 < q)
    (hqr : q ^ 2 < r₀) (hr₀1 : r₀ ≤ 1) (hr₀K : r₀ * (N * (a₁ + a₂) + 1) = 1 / 2) :
    -1 / q ^ 3 + N * (a₁ / q + q * a₂) ≤ -(1 / 2) := by
  have hq1 : q ^ 2 ≤ 1 := hqr.le.trans hr₀1
  have hq3 : 0 < q ^ 3 := by positivity
  have hqle : q ≤ 1 := by nlinarith
  have hq3le : q ^ 3 ≤ 1 := pow_le_one₀ hq0.le hqle
  have h1 : -1 / q ^ 3 + N * (a₁ / q + q * a₂) =
      (-1 + N * (a₁ * q ^ 2 + a₂ * q ^ 2 * q ^ 2)) / q ^ 3 := by
    field_simp
  have h2 : a₂ * q ^ 2 * q ^ 2 ≤ a₂ * q ^ 2 * 1 := mul_le_mul_of_nonneg_left hq1 (by positivity)
  have h4 : N * (a₁ * q ^ 2 + a₂ * q ^ 2 * q ^ 2) ≤ N * (a₁ * q ^ 2 + a₂ * q ^ 2 * 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hN
  have h5 : N * (a₁ * q ^ 2 + a₂ * q ^ 2 * 1) = (N * (a₁ + a₂)) * q ^ 2 := by ring
  have hK : 0 ≤ N * (a₁ + a₂) := by positivity
  have h6 : (N * (a₁ + a₂)) * q ^ 2 ≤ (N * (a₁ + a₂)) * r₀ := mul_le_mul_of_nonneg_left hqr.le hK
  have h7 : 0 < r₀ := lt_trans (by positivity) hqr
  have h8 : r₀ * (N * (a₁ + a₂) + 1) = (N * (a₁ + a₂)) * r₀ + r₀ := by ring
  rw [h1, div_le_iff₀ hq3]
  linarith

/-- The time derivative inequality at a maximum of the doubled function. -/
lemma time_deriv_at_doubled_max {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : CatalyticRD.IsC12 Ω u) {a M t₀ : ℝ}
    (ha : a < t₀) (ht₀ : 0 < t₀) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω)
    (hy : y ∈ closure Ω)
    (hmax : ∀ s ∈ Icc a t₀, u s x - u s y + 2 * M * s ≤ u t₀ x - u t₀ y + 2 * M * t₀) :
    0 ≤ deriv (fun s => u s x) t₀ - deriv (fun s => u s y) t₀ + 2 * M := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * M * s) (2 * M) t₀ := by
    simpa using (hasDerivAt_id t₀).const_mul (2 * M)
  have h2 : HasDerivAt (fun s => u s x - u s y)
      (deriv (fun s => u s x) t₀ - deriv (fun s => u s y) t₀) t₀ :=
    (hu.differentiableAt_time x hx t₀ ht₀).hasDerivAt.fun_sub
      (hu.differentiableAt_time y hy t₀ ht₀).hasDerivAt
  exact deriv_nonneg_of_left_max ha (h2.fun_add h1) hmax

/-- Continuity of the doubled function. -/
lemma doubled_continuousOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : CatalyticRD.IsC12 Ω u) {T : ℝ} (hT : 1 ≤ T)
    (A μ M : ℝ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      u p.1 p.2.1 - u p.1 p.2.2 - pen φ A μ p.2.1 p.2.2 - 2 * M * (T - p.1))
      (Icc (T - 1) T ×ˢ (closure Ω ×ˢ closure Ω)) := by
  have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => u p.1 p.2.1) (Icc (T - 1) T ×ˢ (closure Ω ×ˢ closure Ω)) :=
    hu.continuousOn.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => (p.1, p.2.1)) (by fun_prop)
      (fun p hp => ⟨mem_Ici.2 (by linarith [hp.1.1]), hp.2.1⟩)
  have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => u p.1 p.2.2) (Icc (T - 1) T ×ˢ (closure Ω ×ˢ closure Ω)) :=
    hu.continuousOn.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => (p.1, p.2.2)) (by fun_prop)
      (fun p hp => ⟨mem_Ici.2 (by linarith [hp.1.1]), hp.2.2⟩)
  have h3 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => pen φ A μ p.2.1 p.2.2) := by
    unfold pen
    fun_prop
  have h4 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) => 2 * M * (T - p.1)) := by fun_prop
  exact ((h1.sub h2).sub h3.continuousOn).sub h4.continuousOn

/-- Numerical constants adapted to the domain. -/
structure Admissible {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (κ G H μ θ r₀ : ℝ) : Prop where
  G_nonneg : 0 ≤ G
  H_nonneg : 0 ≤ H
  mu_pos : 0 < μ
  mu_kappa : H < 2 * (μ * κ)
  theta_pos : 0 < θ
  r_pos : 0 < r₀
  r_le : r₀ ≤ 1
  r_eq : r₀ * (n * (4 * μ * G + (2 * μ * H + 4 * μ ^ 2 * G ^ 2)) + 1) = 1 / 2
  grad_ge : ∀ x ∈ closure Ω, x ∉ Ω → κ ≤ ‖gradient φ x‖ ^ 2
  grad_le : ∀ x ∈ closure Ω, ‖fderiv ℝ φ x‖ ≤ G
  hess_le : ∀ x ∈ closure Ω, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H
  quad : ∀ x ∈ closure Ω, x ∉ Ω → ∀ y ∈ closure Ω,
    -(H * ‖x - y‖ ^ 2) ≤ fderiv ℝ φ x (x - y)
  exp_le : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, Real.exp (μ * (φ x + φ y)) ≤ 1
  exp_ge : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, θ ≤ Real.exp (μ * (φ x + φ y))

/-- Admissible constants exist for every smooth bounded domain. -/
theorem exists_admissible {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) :
    ∃ κ G H μ θ r₀ : ℝ, Admissible Ω φ κ G H μ θ r₀ := by
  obtain ⟨κ, G, H, P, hκ, hG, hH, hP, hκb, hGb, hHb, hPb, hquad⟩ := exists_geometry_constants hΩ
  set μ := (H + 1) / κ with hμdef
  have hμ : 0 < μ := by positivity
  have hμκ : μ * κ = H + 1 := by rw [hμdef]; field_simp
  set K₀ := (n : ℝ) * (4 * μ * G + (2 * μ * H + 4 * μ ^ 2 * G ^ 2)) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set r₀ := 1 / (2 * (K₀ + 1)) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hr₀K : r₀ * (K₀ + 1) = 1 / 2 := by rw [hr₀]; field_simp
  refine ⟨κ, G, H, μ, Real.exp (-(2 * μ * P)), r₀, hG, hH, hμ, by rw [hμκ]; linarith,
    Real.exp_pos _, hr₀0, by nlinarith, hr₀K, hκb, hGb, hHb, hquad, ?_, ?_⟩
  · intro x hx y hy
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hμ.le
      (by linarith [phi_nonpos hΩ hx, phi_nonpos hΩ hy])
  · intro x hx y hy
    rw [Real.exp_le_exp]
    have h1 := (abs_le.1 (hPb x hx)).1
    have h2 := (abs_le.1 (hPb y hy)).1
    have h3 := mul_le_mul_of_nonneg_left (show -(2 * P) ≤ φ x + φ y by linarith) hμ.le
    linarith

/-- At an interior spatial maximum with small separation, the Laplacians differ by a definite
negative amount. -/
lemma laplacian_gap {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {κ G H μ θ r₀ A : ℝ} (hc : Admissible Ω φ κ G H μ θ r₀) (hA : 0 < A)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 2 f (closure Ω))
    (hN : CatalyticRD.NeumannBC Ω φ f) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) (hne : x ≠ y) (hr : ‖x - y‖ < r₀)
    (hmax : ∀ z ∈ closure Ω, ∀ w ∈ closure Ω,
      f z - f w - pen φ A μ z w ≤ f x - f y - pen φ A μ x y) :
    x ∈ Ω ∧ y ∈ Ω ∧ Δ f x - Δ f y ≤ -(A * θ / 2) := by
  have hxΩ : x ∈ Ω := by
    refine no_boundary_max (σ := 1) hΩ hf hN hA hc.mu_pos.le hc.mu_kappa hx hne
      (hc.grad_ge x hx) (fun h => hc.quad x hx h y hy) fun z hz => ?_
    linarith [hmax z hz y hy]
  have hyΩ : y ∈ Ω := by
    refine no_boundary_max (σ := -1) hΩ hf hN hA hc.mu_pos.le hc.mu_kappa hy hne.symm
      (hc.grad_ge y hy) (fun h => hc.quad y hy h x hx) fun z hz => ?_
    rw [pen_comm φ A μ z x, pen_comm φ A μ y x]
    linarith [hmax x hx z hz]
  refine ⟨hxΩ, hyΩ, ?_⟩
  have hnx : closure Ω ∈ 𝓝 x := mem_of_superset (hΩ.isOpen.mem_nhds hxΩ) subset_closure
  have hny : closure Ω ∈ 𝓝 y := mem_of_superset (hΩ.isOpen.mem_nhds hyΩ) subset_closure
  have hmax' : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in 𝓝 (x, y),
      f p.1 - f p.2 - pen φ A μ p.1 p.2 ≤ f x - f y - pen φ A μ x y := by
    filter_upwards [prod_mem_nhds hnx hny] with p hp using hmax p.1 hp.1 p.2 hp.2
  have hlap := laplacian_sub_le_of_doubled_max (hf.contDiffAt hnx) (hf.contDiffAt hny)
    (contDiffAt_two_of_smooth hΩ.smooth x) (contDiffAt_two_of_smooth hΩ.smooth y)
    hne hA.le hc.mu_pos.le (hc.grad_le x hx) (hc.grad_le y hy) (hc.hess_le x hx)
    (hc.hess_le y hy) hmax'
  have hr0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hμ := hc.mu_pos
  have hG := hc.G_nonneg
  have hH := hc.H_nonneg
  have hbr := bracket_le (N := (n : ℝ)) (a₁ := 4 * μ * G)
    (a₂ := 2 * μ * H + 4 * μ ^ 2 * G ^ 2) (q := Real.sqrt ‖x - y‖) (Nat.cast_nonneg n)
    (by positivity) (by positivity) (Real.sqrt_pos.2 hr0)
    (by rw [Real.sq_sqrt hr0.le]; exact hr) hc.r_le hc.r_eq
  have h1 := mul_le_mul_of_nonneg_left hbr
    (mul_nonneg hA.le (Real.exp_pos (μ * (φ x + φ y))).le)
  have h2 := mul_le_mul_of_nonneg_left (hc.exp_ge x hx y hy) hA.le
  linarith

/-- The one-sided Hölder estimate with explicit conditions on the amplitude. -/
lemma one_sided_holder {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {κ G H μ θ r₀ A d T M F : ℝ} (hc : Admissible Ω φ κ G H μ θ r₀) (hA : 0 < A) (hd : 0 < d)
    (hT : 1 ≤ T) (hM : 0 ≤ M) (hA1 : 2 * M ≤ A * (Real.sqrt r₀ * θ))
    (hA2 : 4 * (M + F) < d * (A * θ)) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : CatalyticRD.IsC12 Ω u) (hN : ∀ t > 0, CatalyticRD.NeumannBC Ω φ (u t))
    (hbd : ∀ t ∈ Icc (T - 1) T, ∀ x ∈ closure Ω, |u t x| ≤ M)
    (hpde : ∀ t ∈ Ioc (T - 1) T, ∀ x ∈ Ω, |deriv (fun s => u s x) t - d * Δ (u t) x| ≤ F)
    {x₁ y₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ closure Ω) (hy₁ : y₁ ∈ closure Ω) :
    u T x₁ - u T y₁ ≤ A * Real.sqrt ‖x₁ - y₁‖ := by
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hpen0 : ∀ x y : EuclideanSpace ℝ (Fin n), 0 ≤ pen φ A μ x y := fun x y =>
    mul_nonneg hA.le (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  by_contra hcon
  push Not at hcon
  have hTmem : T ∈ Icc (T - 1) T := ⟨by linarith, le_rfl⟩
  obtain ⟨⟨t₀, x₀, y₀⟩, ⟨ht₀, hx₀, hy₀⟩, hmax⟩ :=
    (isCompact_Icc.prod (hcl.prod hcl)).exists_isMaxOn ⟨(T, x₁, y₁), hTmem, hx₁, hy₁⟩
      (doubled_continuousOn hΩ.smooth.continuous hu hT A μ M)
  simp only at ht₀ hx₀ hy₀
  have hmaxΦ : ∀ t ∈ Icc (T - 1) T, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      u t x - u t y - pen φ A μ x y - 2 * M * (T - t) ≤
        u t₀ x₀ - u t₀ y₀ - pen φ A μ x₀ y₀ - 2 * M * (T - t₀) := fun t ht x hx y hy =>
    hmax (a := (t, x, y)) ⟨ht, hx, hy⟩
  clear hmax
  have hpos : 0 < u t₀ x₀ - u t₀ y₀ - pen φ A μ x₀ y₀ - 2 * M * (T - t₀) := by
    refine lt_of_lt_of_le ?_ (hmaxΦ T hTmem x₁ hx₁ y₁ hy₁)
    have h1 : pen φ A μ x₁ y₁ ≤ A * Real.sqrt ‖x₁ - y₁‖ :=
      mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.sqrt_nonneg _) (hc.exp_le x₁ hx₁ y₁ hy₁)) hA.le
    rw [sub_self, mul_zero, sub_zero]
    linarith
  have hux := abs_le.1 (hbd t₀ ht₀ x₀ hx₀)
  have huy := abs_le.1 (hbd t₀ ht₀ y₀ hy₀)
  have hpen₀ := hpen0 x₀ y₀
  have htM : 0 ≤ 2 * M * (T - t₀) := mul_nonneg (by linarith) (by linarith [ht₀.2])
  have hne : x₀ ≠ y₀ := by
    rintro rfl
    rw [sub_self] at hpos
    linarith
  have htlt : T - 1 < t₀ := by
    refine lt_of_le_of_ne ht₀.1 fun h => ?_
    have h1 : 2 * M * (T - t₀) = 2 * M := by rw [← h]; ring
    linarith
  have ht₀pos : 0 < t₀ := by linarith
  have hrlt : ‖x₀ - y₀‖ < r₀ := by
    by_contra h
    push Not at h
    have h2 : A * (Real.sqrt r₀ * θ) ≤ pen φ A μ x₀ y₀ :=
      mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt h) (hc.exp_ge x₀ hx₀ y₀ hy₀)
        hc.theta_pos.le (Real.sqrt_nonneg _)) hA.le
    linarith
  obtain ⟨hxΩ, hyΩ, hgap⟩ := laplacian_gap hΩ hc hA (hu.contDiffOn_space t₀ ht₀pos)
    (hN t₀ ht₀pos) hx₀ hy₀ hne hrlt fun z hz w hw => by linarith [hmaxΦ t₀ ht₀ z hz w hw]
  have htime := time_deriv_at_doubled_max (M := M) hu htlt ht₀pos hx₀ hy₀ fun s hs => by
    linarith [hmaxΦ s ⟨hs.1, hs.2.trans ht₀.2⟩ x₀ hx₀ y₀ hy₀]
  have hex := (abs_le.1 (hpde t₀ ⟨htlt, ht₀.2⟩ x₀ hxΩ)).2
  have hey := (abs_le.1 (hpde t₀ ⟨htlt, ht₀.2⟩ y₀ hyΩ)).1
  have hdlap := mul_le_mul_of_nonneg_left hgap hd.le
  linarith

/-- Uniform interior-in-time `1/2`-Hölder estimate up to the boundary for Neumann solutions of
the heat equation with bounded source. The domain need not be convex. -/
theorem holder_estimate {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) {d : ℝ}
    (hd : 0 < d) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ, CatalyticRD.IsC12 Ω u →
      (∀ t > 0, CatalyticRD.NeumannBC Ω φ (u t)) → ∀ T M F : ℝ, 1 ≤ T → 0 ≤ M → 0 ≤ F →
      (∀ t ∈ Icc (T - 1) T, ∀ x ∈ closure Ω, |u t x| ≤ M) →
      (∀ t ∈ Ioc (T - 1) T, ∀ x ∈ Ω, |deriv (fun s => u s x) t - d * Δ (u t) x| ≤ F) →
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |u T x - u T y| ≤ C₀ * (M + F) * Real.sqrt ‖x - y‖ := by
  obtain ⟨κ, G, H, μ, θ, r₀, hc⟩ := exists_admissible hΩ
  have hθ0 := hc.theta_pos
  set q₀ := Real.sqrt r₀ with hq₀
  have hq₀0 : 0 < q₀ := Real.sqrt_pos.2 hc.r_pos
  refine ⟨2 / (θ * q₀) + 5 / (d * θ), by positivity, ?_⟩
  intro u hu hN T M F hT hM hF hbd hpde
  rcases eq_or_lt_of_le (add_nonneg hM hF) with h0 | hMF
  · have hM0 : M = 0 := by linarith
    have hz : ∀ z ∈ closure Ω, u T z = 0 := fun z hz => by
      have := hbd T ⟨by linarith, le_rfl⟩ z hz
      rw [hM0] at this
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    intro x hx y hy
    rw [hz x hx, hz y hy, ← h0]
    simp
  obtain ⟨A, hA⟩ : ∃ A, A = (2 / (θ * q₀) + 5 / (d * θ)) * (M + F) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hA1 : 2 * M ≤ A * (q₀ * θ) := by
    have h1 : A * (q₀ * θ) = 2 * (M + F) + 5 / (d * θ) * (M + F) * (q₀ * θ) := by
      rw [hA]; field_simp
    have h2 : 0 ≤ 5 / (d * θ) * (M + F) * (q₀ * θ) := by positivity
    linarith
  have hA2 : 4 * (M + F) < d * (A * θ) := by
    have h1 : d * (A * θ) = 2 / (θ * q₀) * (M + F) * (d * θ) + 5 * (M + F) := by
      rw [hA]; field_simp
    have h2 : 0 ≤ 2 / (θ * q₀) * (M + F) * (d * θ) := by positivity
    linarith
  rw [← hA]
  intro x hx y hy
  rw [abs_le]
  refine ⟨?_, one_sided_holder hΩ hc hA0 hd hT hM hA1 hA2 hu hN hbd hpde hx hy⟩
  have h := one_sided_holder hΩ hc hA0 hd hT hM hA1 hA2 hu hN hbd hpde hy hx
  rw [norm_sub_rev] at h
  linarith

/-! ## Balance laws -/

section Balance

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The mass balance of a Neumann reaction-diffusion equation. -/
theorem hasDerivAt_integral_mean (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : CatalyticRD.IsC12 Ω u) {t d : ℝ} (ht : 0 < t)
    (hN : CatalyticRD.NeumannBC Ω φ (u t)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (closure Ω))
    (heq : ∀ x ∈ Ω, deriv (fun s => u s x) t - d * Δ (u t) x = f x) :
    HasDerivAt (fun s => ∫ x in Ω, u s x) (∫ x in Ω, f x) t := by
  have hmeas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hfin : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have hslice : ∀ s, 0 < s → ContinuousOn (u s) (closure Ω) := fun s hs =>
    (hu.contDiffOn_space s hs).continuousOn
  have hdslice : ContinuousOn (fun x => deriv (fun s => u s x) t) (closure Ω) :=
    hu.continuousOn_time_deriv.comp (Continuous.continuousOn (by fun_prop :
      Continuous fun x : EuclideanSpace ℝ (Fin n) => (t, x))) (fun _ hx => ⟨mem_Ioi.2 ht, hx⟩)
  have hKsub : Icc (t / 2) (2 * t) ×ˢ closure Ω ⊆ Ioi 0 ×ˢ closure Ω :=
    prod_mono (fun s hs => mem_Ioi.2 (by linarith [hs.1])) le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hcl).exists_bound_of_continuousOn
    (hu.continuousOn_time_deriv.mono hKsub)
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun s x => u s x) (F' := fun s x => deriv (fun r => u r x) s)
    (x₀ := t) (bound := fun _ => C)
    (Ioo_mem_nhds (show t / 2 < t by linarith) (show t < 2 * t by linarith))
    (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact ((hslice s hs).mono subset_closure).aestronglyMeasurable hmeas)
    (integrableOn_closure hΩ (hslice t ht))
    ((hdslice.mono subset_closure).aestronglyMeasurable hmeas)
    (ae_restrict_of_forall_mem hmeas fun x hx s hs =>
      hC (s, x) ⟨Ioo_subset_Icc_self hs, subset_closure hx⟩)
    (integrableOn_const hfin)
    (ae_restrict_of_forall_mem hmeas fun x hx s hs =>
      (hu.differentiableAt_time x (subset_closure hx) s (by linarith [hs.1])).hasDerivAt)).2
  have hzero := CatalyticRD.crd2_integral_laplacian_neumann Ω φ hΩ (u t)
    (hu.contDiffOn_space t ht) hN
  have hI1 : IntegrableOn (fun x => deriv (fun s => u s x) t) Ω := integrableOn_closure hΩ hdslice
  have hI2 : IntegrableOn f Ω := integrableOn_closure hΩ hf
  have hsum : ∫ x in Ω, d * Δ (u t) x =
      (∫ x in Ω, deriv (fun s => u s x) t) - ∫ x in Ω, f x := by
    rw [← integral_sub hI1 hI2]
    exact setIntegral_congr_fun hmeas fun x hx => by
      have := heq x hx
      linarith
  rw [integral_const_mul, hzero, mul_zero] at hsum
  exact hder.congr_deriv (by linarith)

end Balance

/-! ## Convergence to the spatial mean -/

section Deviation

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- A small Dirichlet energy forces a small variance, uniformly over a Hölder class. -/
theorem small_energy_small_variance (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    (hvol : volume Ω = 1) {A : ℝ} (hA : 0 ≤ A) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 f (closure Ω) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ A * Real.sqrt ‖x - y‖) →
      ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 < δ → ∫ x in Ω, (f x - ∫ y in Ω, f y) ^ 2 < η := by
  have hs0 : 0 < Real.sqrt η / 2 := by positivity
  obtain ⟨δ, hδ, H⟩ := small_gradient_small_oscillation hΩ.isOpen hΩ.isBounded hΩ.isConnected
    hA hs0
  have hfin : volume Ω < ⊤ := by simp [hvol]
  have hreal : volume.real Ω = 1 := by simp [Measure.real, hvol]
  refine ⟨δ ^ 2 / 2, by positivity, fun f hf hhol hen => ?_⟩
  have hI1 : IntegrableOn (fun x => ‖fderiv ℝ f x‖) Ω := by
    simpa using integrableOn_norm_fderiv_pow hΩ hf 1
  have hI2 := integrableOn_norm_fderiv_pow hΩ hf 2
  have hcls : HolderClass Ω A f :=
    ⟨(hf.mono subset_closure).of_le (by norm_num), hI1, hhol⟩
  have hL1 : ∫ x in Ω, ‖fderiv ℝ f x‖ < δ := by
    have h1 : ∫ x in Ω, ‖fderiv ℝ f x‖ ≤ ∫ x in Ω, (δ / 4 + δ⁻¹ * ‖fderiv ℝ f x‖ ^ 2) := by
      refine setIntegral_mono hI1 ((integrableOn_const hfin.ne).add (hI2.const_mul δ⁻¹))
        fun x => ?_
      have h2 : δ / 4 + δ⁻¹ * ‖fderiv ℝ f x‖ ^ 2 - ‖fderiv ℝ f x‖ =
          δ⁻¹ * (‖fderiv ℝ f x‖ - δ / 2) ^ 2 := by
        field_simp
        ring
      have h3 : 0 ≤ δ⁻¹ * (‖fderiv ℝ f x‖ - δ / 2) ^ 2 := by positivity
      linarith
    have hc : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => δ / 4) Ω :=
      integrableOn_const hfin.ne
    rw [integral_add hc (hI2.const_mul δ⁻¹), setIntegral_const, hreal, one_smul,
      integral_const_mul] at h1
    have h4 : δ⁻¹ * ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 < δ⁻¹ * (δ ^ 2 / 2) :=
      mul_lt_mul_of_pos_left hen (by positivity)
    have h5 : δ⁻¹ * (δ ^ 2 / 2) = δ / 2 := by field_simp
    linarith
  have hosc := H f hcls hL1
  have hmean := abs_sub_mean_le (μ := volume) hvol (integrableOn_closure hΩ hf.continuousOn)
    (fun x hx y hy => (hosc x hx y hy).le)
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ω)
    (f := fun x => (f x - ∫ y in Ω, f y) ^ 2) (C := (Real.sqrt η / 2) ^ 2) hfin
    (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmean x hx) 2)
  rw [hreal, mul_one, div_pow, Real.sq_sqrt hη.le] at hb
  have := (le_abs_self _).trans hb
  linarith

/-- A small variance forces uniform closeness to the mean, uniformly over a Hölder class. -/
theorem small_variance_uniform (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) {A : ℝ}
    (hA : 0 ≤ A) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℝ), ContinuousOn f (closure Ω) →
      (∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ A * Real.sqrt ‖x - y‖) →
      ∫ x in Ω, (f x - m) ^ 2 < δ → ∀ x ∈ Ω, |f x - m| < η := by
  set ρ := (η / (2 * (A + 1))) ^ 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hAρ : A * Real.sqrt ρ ≤ η / 2 := by
    rw [hρ, Real.sqrt_sq (by positivity)]
    have h1 : (A + 1) * (η / (2 * (A + 1))) = η / 2 := by field_simp
    have h2 : 0 < η / (2 * (A + 1)) := by positivity
    linarith
  obtain ⟨v, hv, hvol⟩ := exists_uniform_ball_volume hΩ.isOpen hΩ.isBounded hρ0
  refine ⟨(η / 2) ^ 2 * v, by positivity, fun f m hf hhol hsmall x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  set S := Metric.ball x ρ ∩ Ω with hS
  have hSm : MeasurableSet S := measurableSet_ball.inter hΩ.isOpen.measurableSet
  have hSfin : volume S ≠ ⊤ := (hΩ.isBounded.subset inter_subset_right).measure_lt_top.ne
  have hI : IntegrableOn (fun y => (f y - m) ^ 2) Ω :=
    integrableOn_closure hΩ ((hf.sub continuousOn_const).pow 2)
  have h1 : ∫ _ in S, (η / 2) ^ 2 ≤ ∫ y in S, (f y - m) ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const hSfin) (hI.mono_set inter_subset_right) hSm
      fun y hy => ?_
    have h2 := hhol x hx y hy.2
    have h3 : ‖x - y‖ ≤ ρ := by
      rw [← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.1 hy.1).le
    have h4 : A * Real.sqrt ‖x - y‖ ≤ A * Real.sqrt ρ :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) hA
    have h5 : η / 2 ≤ |f y - m| := by
      have := abs_sub_le (f x) (f y) m
      linarith
    rw [← sq_abs (f y - m)]
    exact pow_le_pow_left₀ (by positivity) h5 2
  have h6 : ∫ y in S, (f y - m) ^ 2 ≤ ∫ y in Ω, (f y - m) ^ 2 :=
    setIntegral_mono_set hI (Eventually.of_forall fun _ => sq_nonneg _)
      (LE.le.eventuallyLE inter_subset_right)
  rw [setIntegral_const, smul_eq_mul] at h1
  have h7 := mul_le_mul_of_nonneg_right (hvol x (subset_closure hx)) (sq_nonneg (η / 2))
  rw [← hS] at h7
  linarith

/-- A bounded Hölder solution whose source is controlled by an integrable dissipation converges
uniformly to its spatial mean. -/
theorem uniform_convergence_to_mean (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    (hvol : volume Ω = 1) {u f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : CatalyticRD.IsC12 Ω u)
    (hN : ∀ t > 0, CatalyticRD.NeumannBC Ω φ (u t)) {d M A Q : ℝ} (hd : 0 < d) (hA : 0 ≤ A)
    (hQ : 0 ≤ Q) (hf : ∀ t > 0, ContinuousOn (f t) (closure Ω))
    (heq : ∀ t > 0, ∀ x ∈ Ω, deriv (fun s => u s x) t - d * Δ (u t) x = f t x)
    (hbd : ∀ t ≥ 1, ∀ x ∈ closure Ω, |u t x| ≤ M)
    (hhol : ∀ t ≥ 1, ∀ x ∈ Ω, ∀ y ∈ Ω, |u t x - u t y| ≤ A * Real.sqrt ‖x - y‖)
    {E E' D : ℝ → ℝ} (hE0 : ∀ t ≥ 1, 0 ≤ E t) (hE : ∀ t ≥ 1, HasDerivAt E (E' t) t)
    (hED : ∀ t ≥ 1, E' t ≤ -D t) (hD : ∀ t ≥ 1, 0 ≤ D t)
    (hsrc : ∀ t ≥ 1, (∫ x in Ω, |f t x|) ^ 2 ≤ Q * D t) :
    ∀ η > 0, ∀ᶠ t in atTop, ∀ x ∈ Ω, |u t x - ∫ y in Ω, u t y| < η := by
  have hfin : volume Ω < ⊤ := by simp [hvol]
  have hreal : volume.real Ω = 1 := by simp [Measure.real, hvol]
  have hmeas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hM : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hΩ.isConnected.nonempty
    exact (abs_nonneg _).trans (hbd 1 le_rfl x (subset_closure hx))
  have hcd : ∀ t ≥ 1, ContDiffOn ℝ 2 (u t) (closure Ω) := fun t ht =>
    hu.contDiffOn_space t (by linarith)
  have hmean : ∀ t ≥ 1, |∫ x in Ω, u t x| ≤ M := by
    intro t ht
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ω) (f := u t) (C := M) hfin
      (fun x hx => hbd t ht x (subset_closure hx))
    rwa [hreal, mul_one, Real.norm_eq_abs] at this
  have hvar : ∀ t ≥ 1, ∫ x in Ω, (u t x - ∫ y in Ω, u t y) ^ 2 =
      (∫ x in Ω, u t x ^ 2) - (∫ x in Ω, u t x) ^ 2 := fun t ht =>
    integral_sq_sub_mean hvol (integrableOn_closure hΩ (hcd t ht).continuousOn)
      (integrableOn_closure hΩ ((hcd t ht).continuousOn.pow 2)) _ rfl
  have hlim : Tendsto (fun t => (∫ x in Ω, u t x ^ 2) - (∫ x in Ω, u t x) ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_dissipation (κ := 2 * d) (C := 4 * M) (M := Q) (Vm := M ^ 2)
      (G := fun t => ∫ x in Ω, ‖fderiv ℝ (u t) x‖ ^ 2) (E := E) (E' := E') (D := D)
      (e := fun t => ∫ x in Ω, |f t x|)
      (V' := fun t => -(2 * d) * (∫ x in Ω, ‖fderiv ℝ (u t) x‖ ^ 2) +
        2 * (∫ x in Ω, u t x * f t x) - 2 * (∫ x in Ω, u t x) * ∫ x in Ω, f t x)
      (by positivity) (by positivity) hQ ?_ ?_ ?_ ?_ ?_ hE0 hE hED hD hsrc ?_
    · intro t ht
      rw [← hvar t ht]
      exact integral_nonneg fun _ => sq_nonneg _
    · intro t ht
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ω)
        (f := fun x => u t x ^ 2) (C := M ^ 2) hfin (fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbd t ht x (subset_closure hx)) 2)
      rw [hreal, mul_one] at h1
      have h2 := (le_abs_self _).trans h1
      linarith [sq_nonneg (∫ x in Ω, u t x)]
    · intro t ht
      have ht0 : 0 < t := by linarith
      have h1 := hasDerivAt_integral_sq hΩ
        (CatalyticRD.crd2_integral_laplacian_neumann Ω φ hΩ) hu ht0 (hN t ht0) (hf t ht0)
        (heq t ht0)
      have h2 := (hasDerivAt_integral_mean hΩ hu ht0 (hN t ht0) (hf t ht0) (heq t ht0)).fun_pow 2
      refine (h1.fun_sub h2).congr_deriv ?_
      simp
    · intro t ht
      have ht0 : 0 < t := by linarith
      have hIa : IntegrableOn (fun x => |f t x|) Ω := integrableOn_closure hΩ (hf t ht0).abs
      have h1 : |∫ x in Ω, u t x * f t x| ≤ M * ∫ x in Ω, |f t x| := by
        rw [← integral_const_mul, ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hIa.const_mul M)
          (ae_restrict_of_forall_mem hmeas fun x hx => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbd t ht x (subset_closure hx)) (abs_nonneg _)
      have h2 : |∫ x in Ω, f t x| ≤ ∫ x in Ω, |f t x| := abs_integral_le_integral_abs
      have h3 : |(∫ x in Ω, u t x) * ∫ x in Ω, f t x| ≤ M * ∫ x in Ω, |f t x| := by
        rw [abs_mul]
        exact mul_le_mul (hmean t ht) h2 (abs_nonneg _) hM
      have h4 := le_abs_self (∫ x in Ω, u t x * f t x)
      have h5 := neg_abs_le ((∫ x in Ω, u t x) * ∫ x in Ω, f t x)
      linarith
    · intro t _
      exact integral_nonneg fun _ => by positivity
    · intro η hη
      obtain ⟨δ, hδ, H⟩ := small_energy_small_variance hΩ hvol hA hη
      refine ⟨δ, hδ, fun t ht hG => ?_⟩
      rw [← hvar t ht]
      exact H (u t) (hcd t ht) (hhol t ht) hG
  intro η hη
  obtain ⟨δ, hδ, H⟩ := small_variance_uniform hΩ hA hη
  filter_upwards [hlim.eventually (gt_mem_nhds hδ), eventually_ge_atTop 1] with t h1 ht
  rw [← hvar t ht] at h1
  exact H (u t) _ (hcd t ht).continuousOn (hhol t ht) h1

end Deviation

/-! ## The catalytic system -/

section System

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
  {d₁ d₂ d₃ : ℝ} {a₀ b₀ c₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  {a b c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}

lemma slice_continuousOn {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : CatalyticRD.IsC12 Ω u)
    {t : ℝ} (ht : 0 < t) : ContinuousOn (u t) (closure Ω) :=
  (hu.contDiffOn_space t ht).continuousOn

lemma reaction_continuousOn
    (hsol : CatalyticRD.IsClassicalSolution Ω φ d₁ d₂ d₃ a₀ b₀ c₀ a b c) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x => b t x * (c t x - a t x)) (closure Ω) :=
  (slice_continuousOn hsol.reg_b ht).mul
    ((slice_continuousOn hsol.reg_c ht).sub (slice_continuousOn hsol.reg_a ht))

/-- The total mass of the catalyst stays bounded. -/
lemma exists_mass_bound (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    (hsol : CatalyticRD.IsClassicalSolution Ω φ d₁ d₂ d₃ a₀ b₀ c₀ a b c)
    (hpos : ∀ t ≥ 0, ∀ x ∈ closure Ω, 0 < a t x ∧ 0 < b t x ∧ 0 < c t x) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ≥ 1, ∫ x in Ω, b t x ≤ m := by
  have hmeas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hbc : ∀ t ≥ 1, 0 ≤ (∫ x in Ω, b t x) ∧ 0 ≤ ∫ x in Ω, c t x := fun t ht =>
    ⟨setIntegral_nonneg hmeas fun x hx => (hpos t (by linarith) x (subset_closure hx)).2.1.le,
      setIntegral_nonneg hmeas fun x hx => (hpos t (by linarith) x (subset_closure hx)).2.2.le⟩
  refine ⟨(∫ x in Ω, b 1 x) + (∫ x in Ω, c 1 x) + 1, ?_, fun t ht => ?_⟩
  · linarith [(hbc 1 le_rfl).1, (hbc 1 le_rfl).2]
  · have hder : ∀ r ∈ Icc 1 t, HasDerivAt (fun s => (∫ x in Ω, b s x) + ∫ x in Ω, c s x) 0 r := by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have h1 := hasDerivAt_integral_mean hΩ hsol.reg_b hr0 (hsol.bc_b r hr0)
        (reaction_continuousOn hsol hr0) (hsol.eq_b r hr0)
      have h2 := hasDerivAt_integral_mean hΩ hsol.reg_c hr0 (hsol.bc_c r hr0)
        (reaction_continuousOn hsol hr0).fun_neg (hsol.eq_c r hr0)
      refine (h1.fun_add h2).congr_deriv ?_
      rw [integral_neg]
      ring
    have := sub_le_of_deriv_le (c := 0) ht hder (fun _ _ => le_rfl)
    linarith [(hbc t ht).2]

/-- Uniform-in-time bound for the catalyst: at a time of maximal height the Hölder estimate
spreads the height over a ball, which the mass bound limits. -/
theorem exists_catalyst_bound (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) (hd₂ : 0 < d₂)
    (hsol : CatalyticRD.IsClassicalSolution Ω φ d₁ d₂ d₃ a₀ b₀ c₀ a b c)
    (hpos : ∀ t ≥ 0, ∀ x ∈ closure Ω, 0 < a t x ∧ 0 < b t x ∧ 0 < c t x) {K : ℝ} (hK : 0 < K)
    (hac : ∀ t ≥ 0, ∀ x ∈ closure Ω, |c t x - a t x| ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≥ 0, ∀ x ∈ closure Ω, b t x ≤ B := by
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  obtain ⟨m, hm, hmass⟩ := exists_mass_bound hΩ hsol hpos
  obtain ⟨C₀, hC₀, hhol⟩ := holder_estimate hΩ hd₂
  have hsub1 : Icc (0 : ℝ) 1 ×ˢ closure Ω ⊆ Ici 0 ×ˢ closure Ω :=
    prod_mono Icc_subset_Ici_self le_rfl
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.prod hcl).exists_bound_of_continuousOn
    (hsol.reg_b.continuousOn.mono hsub1)
  set ρ := (1 / (2 * (C₀ * (1 + K)))) ^ 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρC : C₀ * (1 + K) * Real.sqrt ρ = 1 / 2 := by
    rw [hρ, Real.sqrt_sq (by positivity)]
    field_simp
  obtain ⟨v, hv, hvol⟩ := exists_uniform_ball_volume hΩ.isOpen hΩ.isBounded hρ0
  refine ⟨|B₁| + 2 * m / v, by positivity, fun τ hτ x hx => ?_⟩
  obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, hmax⟩ := (isCompact_Icc.prod hcl).exists_isMaxOn
    ⟨(τ, x), (⟨⟨hτ, le_rfl⟩, hx⟩ : (τ, x) ∈ Icc 0 τ ×ˢ closure Ω)⟩
    (hsol.reg_b.continuousOn.mono (prod_mono Icc_subset_Ici_self le_rfl))
  simp only at ht hz
  have hmax' : ∀ s ∈ Icc 0 τ, ∀ y ∈ closure Ω, b s y ≤ b t z := fun s hs y hy =>
    hmax (a := (s, y)) ⟨hs, hy⟩
  refine (hmax' τ ⟨hτ, le_rfl⟩ x hx).trans ?_
  have hmv : 0 < 2 * m / v := by positivity
  rcases le_or_gt t 1 with h1 | h1
  · have h2 := hB₁ (t, z) ⟨⟨ht.1, h1⟩, hz⟩
    have h3 := (le_abs_self (b t z)).trans (h2.trans (le_abs_self B₁))
    linarith
  · set N := b t z with hN
    have hN0 : 0 < N := (hpos t ht.1 z hz).2.1
    have hest := hhol b hsol.reg_b hsol.bc_b t N (K * N) h1.le hN0.le (by positivity)
      (fun s hs y hy => by
        have hs0 : 0 ≤ s := by linarith [hs.1]
        rw [abs_of_pos (hpos s hs0 y hy).2.1]
        exact hmax' s ⟨hs0, hs.2.trans ht.2⟩ y hy)
      (fun s hs y hy => by
        have hs0 : 0 < s := by linarith [hs.1]
        have hyc := subset_closure hy
        rw [hsol.eq_b s hs0 y hy, abs_mul, abs_of_pos (hpos s hs0.le y hyc).2.1, mul_comm]
        exact mul_le_mul (hac s hs0.le y hyc) (hmax' s ⟨hs0.le, hs.2.trans ht.2⟩ y hyc)
          (hpos s hs0.le y hyc).2.1.le hK.le)
    set S := Metric.ball z ρ ∩ Ω with hS
    have hSm : MeasurableSet S := measurableSet_ball.inter hΩ.isOpen.measurableSet
    have hSfin : volume S ≠ ⊤ := (hΩ.isBounded.subset inter_subset_right).measure_lt_top.ne
    have hI : IntegrableOn (b t) Ω :=
      integrableOn_closure hΩ (slice_continuousOn hsol.reg_b (by linarith))
    have h2 : ∫ _ in S, N / 2 ≤ ∫ y in S, b t y := by
      refine setIntegral_mono_on (integrableOn_const hSfin) (hI.mono_set inter_subset_right) hSm
        fun y hy => ?_
      have h3 := (abs_le.1 (hest z hz y (subset_closure hy.2))).2
      have h4 : ‖z - y‖ ≤ ρ := by
        rw [← dist_eq_norm, dist_comm]
        exact (Metric.mem_ball.1 hy.1).le
      have h5 : C₀ * (N + K * N) * Real.sqrt ‖z - y‖ ≤ C₀ * (N + K * N) * Real.sqrt ρ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) (by positivity)
      have h6 : C₀ * (N + K * N) * Real.sqrt ρ = N * (C₀ * (1 + K) * Real.sqrt ρ) := by ring
      rw [h6, hρC] at h5
      linarith
    have h7 : ∫ y in S, b t y ≤ ∫ y in Ω, b t y :=
      setIntegral_mono_set hI
        (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy =>
          (hpos t ht.1 y (subset_closure hy)).2.1.le)
        (LE.le.eventuallyLE inter_subset_right)
    rw [setIntegral_const, smul_eq_mul] at h2
    have h8 := mul_le_mul_of_nonneg_right (hvol z hz) (show 0 ≤ N / 2 by positivity)
    rw [← hS] at h8
    have h9 := hmass t h1.le
    have h10 : N ≤ 2 * m / v := by
      rw [le_div_iff₀ hv]
      linarith
    linarith [abs_nonneg B₁]

/-- Cauchy-Schwarz for the reaction rate. -/
lemma reaction_sq_le (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ)
    (hsol : CatalyticRD.IsClassicalSolution Ω φ d₁ d₂ d₃ a₀ b₀ c₀ a b c)
    (hpos : ∀ t ≥ 0, ∀ x ∈ closure Ω, 0 < a t x ∧ 0 < b t x ∧ 0 < c t x) {m : ℝ} (hm : 0 < m)
    {t : ℝ} (ht : 1 ≤ t) (hmass : ∫ x in Ω, b t x ≤ m) :
    (∫ x in Ω, |b t x * (c t x - a t x)|) ^ 2 ≤
      m * ∫ x in Ω, b t x * (c t x - a t x) ^ 2 := by
  have hmeas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have ht0 : 0 < t := by linarith
  have hb := slice_continuousOn hsol.reg_b ht0
  have hw := (slice_continuousOn hsol.reg_c ht0).sub (slice_continuousOn hsol.reg_a ht0)
  set e := ∫ x in Ω, |b t x * (c t x - a t x)| with he
  set D := ∫ x in Ω, b t x * (c t x - a t x) ^ 2 with hD
  have hI1 : IntegrableOn (b t) Ω := integrableOn_closure hΩ hb
  have hI2 : IntegrableOn (fun x => |b t x * (c t x - a t x)|) Ω :=
    integrableOn_closure hΩ (hb.mul hw).abs
  have hI3 : IntegrableOn (fun x => b t x * (c t x - a t x) ^ 2) Ω :=
    integrableOn_closure hΩ (hb.mul (hw.pow 2))
  set l := e / m with hl
  have h1 : 0 ≤ ∫ x in Ω, (l ^ 2 * b t x - 2 * l * |b t x * (c t x - a t x)| +
      b t x * (c t x - a t x) ^ 2) := by
    refine setIntegral_nonneg hmeas fun x hx => ?_
    have hbx := (hpos t ht0.le x (subset_closure hx)).2.1
    rw [abs_mul, abs_of_pos hbx, ← sq_abs (c t x - a t x)]
    have h2 : l ^ 2 * b t x - 2 * l * (b t x * |c t x - a t x|) +
        b t x * |c t x - a t x| ^ 2 = b t x * (l - |c t x - a t x|) ^ 2 := by ring
    rw [h2]
    exact mul_nonneg hbx.le (sq_nonneg _)
  have hI4 : IntegrableOn (fun x => l ^ 2 * b t x - 2 * l * |b t x * (c t x - a t x)|) Ω :=
    (hI1.const_mul _).sub (hI2.const_mul _)
  rw [integral_add hI4 hI3, integral_sub (hI1.const_mul _) (hI2.const_mul _),
    integral_const_mul, integral_const_mul, ← he, ← hD] at h1
  have h3 : l ^ 2 * (∫ x in Ω, b t x) ≤ l ^ 2 * m :=
    mul_le_mul_of_nonneg_left hmass (sq_nonneg l)
  have h4 : l * m = e := by rw [hl]; field_simp
  have h5 : l ^ 2 * m = l * e := by rw [← h4]; ring
  have h6 : l * e ≤ D := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 hm.le
  have h8 : m * (l * e) = e ^ 2 := by rw [← h4]; ring
  linarith

/-- The energy identity, as an inequality. -/
lemma energy_dissipation (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) (hd₁ : 0 < d₁)
    (hd₃ : 0 < d₃) (hsol : CatalyticRD.IsClassicalSolution Ω φ d₁ d₂ d₃ a₀ b₀ c₀ a b c) :
    ∃ E' : ℝ → ℝ, (∀ t ≥ 1, HasDerivAt
      (fun s => ((∫ x in Ω, a s x ^ 2) + ∫ x in Ω, c s x ^ 2) / 2) (E' t) t) ∧
      ∀ t ≥ 1, E' t ≤ -∫ x in Ω, b t x * (c t x - a t x) ^ 2 := by
  have hder : ∀ t ≥ 1, ∃ e' : ℝ, HasDerivAt
      (fun s => ((∫ x in Ω, a s x ^ 2) + ∫ x in Ω, c s x ^ 2) / 2) e' t ∧
      e' ≤ -∫ x in Ω, b t x * (c t x - a t x) ^ 2 := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hdiv := CatalyticRD.crd2_integral_laplacian_neumann Ω φ hΩ
    have hr := reaction_continuousOn hsol ht0
    have ha := slice_continuousOn hsol.reg_a ht0
    have hc := slice_continuousOn hsol.reg_c ht0
    have h1 := hasDerivAt_integral_sq hΩ hdiv hsol.reg_a ht0 (hsol.bc_a t ht0) hr (hsol.eq_a t ht0)
    have h2 := hasDerivAt_integral_sq hΩ hdiv hsol.reg_c ht0 (hsol.bc_c t ht0) hr.fun_neg
      (hsol.eq_c t ht0)
    refine ⟨_, (h1.fun_add h2).div_const 2, ?_⟩
    have hG1 : 0 ≤ d₁ * ∫ x in Ω, ‖fderiv ℝ (a t) x‖ ^ 2 :=
      mul_nonneg hd₁.le (integral_nonneg fun _ => by positivity)
    have hG2 : 0 ≤ d₃ * ∫ x in Ω, ‖fderiv ℝ (c t) x‖ ^ 2 :=
      mul_nonneg hd₃.le (integral_nonneg fun _ => by positivity)
    have hsplit : (∫ x in Ω, a t x * (b t x * (c t x - a t x))) +
        ∫ x in Ω, c t x * -(b t x * (c t x - a t x)) =
        -∫ x in Ω, b t x * (c t x - a t x) ^ 2 := by
      have hi1 : IntegrableOn (fun x => a t x * (b t x * (c t x - a t x))) Ω :=
        integrableOn_closure hΩ (ha.mul hr)
      have hi2 : IntegrableOn (fun x => c t x * -(b t x * (c t x - a t x))) Ω :=
        integrableOn_closure hΩ (hc.mul hr.fun_neg)
      rw [← integral_add hi1 hi2, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      ring
    linarith
  choose! E' h1 h2 using hder
  exact ⟨E', h1, h2⟩

/-- Comparison of the reaction rate with its value at nearby constants. -/
lemma cubic_close {B K ε β w w₀ β₀ : ℝ} (hB : |β₀| ≤ B) (hw : |w| ≤ K) (hw₀ : |w₀| ≤ K)
    (h1 : |β - β₀| ≤ ε) (h2 : |w - w₀| ≤ 2 * ε) :
    |β * w ^ 2 - β₀ * w₀ ^ 2| ≤ ε * (K ^ 2 + 4 * B * K) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  have hK : 0 ≤ K := (abs_nonneg _).trans hw
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have h3 : β * w ^ 2 - β₀ * w₀ ^ 2 = (β - β₀) * w ^ 2 + β₀ * ((w - w₀) * (w + w₀)) := by ring
  have h4 : |(β - β₀) * w ^ 2| ≤ ε * K ^ 2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) hw 2) (by positivity) hε
  have h5 : |w + w₀| ≤ 2 * K := (abs_add_le _ _).trans (by linarith)
  have h6 : |β₀ * ((w - w₀) * (w + w₀))| ≤ B * (2 * ε * (2 * K)) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hB (mul_le_mul h2 h5 (abs_nonneg _) (by positivity)) (by positivity) hB0
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  linarith

end System

end CRDOmega

open CRDOmega in
theorem solution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hΩ : CatalyticRD.IsSmoothBoundedDomain Ω φ) (hvol : volume Ω = 1)
    (d₁ d₂ d₃ : ℝ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (a₀ b₀ c₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha₀ : CatalyticRD.IsAdmissibleDatum Ω φ a₀) (hb₀ : CatalyticRD.IsAdmissibleDatum Ω φ b₀)
    (hc₀ : CatalyticRD.IsAdmissibleDatum Ω φ c₀)
    (a b c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hsol : CatalyticRD.IsClassicalSolution Ω φ d₁ d₂ d₃ a₀ b₀ c₀ a b c) :
    ∀ u : ℕ → ℝ, Tendsto u atTop atTop → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ α β γ : ℝ, β * (γ - α) = 0 ∧
        TendstoUniformlyOn (fun k => a (u (ψ k))) (fun _ => α) atTop Ω ∧
        TendstoUniformlyOn (fun k => b (u (ψ k))) (fun _ => β) atTop Ω ∧
        TendstoUniformlyOn (fun k => c (u (ψ k))) (fun _ => γ) atTop Ω := by
  have hpos := CatalyticRD.crd2_solution_pos Ω φ hΩ hvol d₁ d₂ d₃ hd₁ hd₂ hd₃ a₀ b₀ c₀
    ha₀ hb₀ hc₀ a b c hsol
  have hcl : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hmeas : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hfin : volume Ω < ⊤ := by simp [hvol]
  have hreal : volume.real Ω = 1 := by simp [Measure.real, hvol]
  -- bounds for `a` and `c`
  obtain ⟨Ka, hKa⟩ := hcl.exists_bound_of_continuousOn ha₀.contDiffOn.continuousOn
  obtain ⟨Kc, hKc⟩ := hcl.exists_bound_of_continuousOn hc₀.contDiffOn.continuousOn
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = |Ka| + |Kc| + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; positivity
  have hacK := ac_le_of_initial_le hΩ hd₁ hd₃ hsol (fun t ht x hx => (hpos t ht x hx).2.1.le)
    (K := K)
    (fun x hx => by
      have h := (le_abs_self _).trans ((hKa x hx).trans (le_abs_self Ka))
      linarith [abs_nonneg Kc])
    (fun x hx => by
      have h := (le_abs_self _).trans ((hKc x hx).trans (le_abs_self Kc))
      linarith [abs_nonneg Ka])
  have hw : ∀ t ≥ 0, ∀ x ∈ closure Ω, |c t x - a t x| ≤ K := fun t ht x hx => by
    have h1 := hacK t ht x hx
    have h2 := hpos t ht x hx
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- bound for `b`, mass bound and energy
  obtain ⟨B, hB, hbB⟩ := exists_catalyst_bound hΩ hd₂ hsol hpos hK hw
  obtain ⟨m, hm, hmass⟩ := exists_mass_bound hΩ hsol hpos
  obtain ⟨E', hE, hED⟩ := energy_dissipation hΩ hd₁ hd₃ hsol
  have hE0 : ∀ t ≥ 1, 0 ≤ ((∫ x in Ω, a t x ^ 2) + ∫ x in Ω, c t x ^ 2) / 2 := fun t _ => by
    have h1 : 0 ≤ ∫ x in Ω, a t x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ ∫ x in Ω, c t x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    linarith
  have hD : ∀ t ≥ 1, 0 ≤ ∫ x in Ω, b t x * (c t x - a t x) ^ 2 := fun t ht =>
    setIntegral_nonneg hmeas fun x hx =>
      mul_nonneg (hpos t (by linarith) x (subset_closure hx)).2.1.le (sq_nonneg _)
  have hsrc : ∀ t ≥ 1, (∫ x in Ω, |b t x * (c t x - a t x)|) ^ 2 ≤
      m * ∫ x in Ω, b t x * (c t x - a t x) ^ 2 := fun t ht =>
    reaction_sq_le hΩ hsol hpos hm ht (hmass t ht)
  have hsrc' : ∀ t ≥ 1, (∫ x in Ω, |-(b t x * (c t x - a t x))|) ^ 2 ≤
      m * ∫ x in Ω, b t x * (c t x - a t x) ^ 2 := fun t ht => by
    simpa only [abs_neg] using hsrc t ht
  have hreact : ∀ t ≥ 0, ∀ x ∈ closure Ω, |b t x * (c t x - a t x)| ≤ B * K :=
    fun t ht x hx => by
      rw [abs_mul, abs_of_pos (hpos t ht x hx).2.1]
      exact mul_le_mul (hbB t ht x hx) (hw t ht x hx) (abs_nonneg _) hB.le
  have hBK : 0 ≤ B * K := by positivity
  -- each component converges uniformly to its mean
  have hconv : ∀ (d M : ℝ) (w f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ), 0 < d → 0 ≤ M →
      CatalyticRD.IsC12 Ω w → (∀ t > 0, CatalyticRD.NeumannBC Ω φ (w t)) →
      (∀ t > 0, ContinuousOn (f t) (closure Ω)) →
      (∀ t > 0, ∀ x ∈ Ω, deriv (fun s => w s x) t - d * Laplacian.laplacian (w t) x = f t x) →
      (∀ t ≥ 0, ∀ x ∈ closure Ω, |w t x| ≤ M) →
      (∀ t ≥ 0, ∀ x ∈ closure Ω, |f t x| ≤ B * K) →
      (∀ t ≥ 1, (∫ x in Ω, |f t x|) ^ 2 ≤ m * ∫ x in Ω, b t x * (c t x - a t x) ^ 2) →
      ∀ η > 0, ∀ᶠ t in atTop, ∀ x ∈ Ω, |w t x - ∫ y in Ω, w t y| < η := by
    intro d M w f hd hM hreg hbc hf heq hbd hfbd hs
    obtain ⟨C₀, hC₀, hhol⟩ := holder_estimate hΩ hd
    refine uniform_convergence_to_mean hΩ hvol hreg hbc (M := M) (A := C₀ * (M + B * K)) hd
      (by positivity) hm.le hf heq (fun t ht x hx => hbd t (by linarith) x hx) ?_ hE0 hE hED hD hs
    intro t ht x hx y hy
    exact hhol w hreg hbc t M (B * K) ht hM hBK
      (fun s hs' z hz => hbd s (by linarith [hs'.1]) z hz)
      (fun s hs' z hz => by
        have hs0 : 0 < s := by linarith [hs'.1]
        rw [heq s hs0 z hz]
        exact hfbd s hs0.le z (subset_closure hz))
      x (subset_closure hx) y (subset_closure hy)
  have habs : ∀ t ≥ 0, ∀ x ∈ closure Ω, |a t x| ≤ K ∧ |b t x| ≤ B ∧ |c t x| ≤ K :=
    fun t ht x hx => by
      have h1 := hacK t ht x hx
      have h2 := hpos t ht x hx
      rw [abs_of_pos h2.1, abs_of_pos h2.2.1, abs_of_pos h2.2.2]
      exact ⟨h1.1, hbB t ht x hx, h1.2⟩
  have hA := hconv d₁ K a _ hd₁ hK.le hsol.reg_a hsol.bc_a
    (fun t ht => reaction_continuousOn hsol ht) hsol.eq_a (fun t ht x hx => (habs t ht x hx).1)
    hreact hsrc
  have hBc := hconv d₂ B b _ hd₂ hB.le hsol.reg_b hsol.bc_b
    (fun t ht => reaction_continuousOn hsol ht) hsol.eq_b
    (fun t ht x hx => (habs t ht x hx).2.1) hreact hsrc
  have hC := hconv d₃ K c _ hd₃ hK.le hsol.reg_c hsol.bc_c
    (fun t ht => (reaction_continuousOn hsol ht).fun_neg) hsol.eq_c
    (fun t ht x hx => (habs t ht x hx).2.2)
    (fun t ht x hx => by rw [abs_neg]; exact hreact t ht x hx) hsrc'
  clear hconv
  -- the means
  obtain ⟨ma, hma⟩ : ∃ f : ℝ → ℝ, f = fun t => ∫ x in Ω, a t x := ⟨_, rfl⟩
  obtain ⟨mb, hmb⟩ : ∃ f : ℝ → ℝ, f = fun t => ∫ x in Ω, b t x := ⟨_, rfl⟩
  obtain ⟨mc, hmc⟩ : ∃ f : ℝ → ℝ, f = fun t => ∫ x in Ω, c t x := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ f : ℝ → ℝ, f = fun t => ∫ x in Ω, b t x * (c t x - a t x) := ⟨_, rfl⟩
  have hmean : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ), (∀ x ∈ Ω, |w x| ≤ M) →
      |∫ x in Ω, w x| ≤ M := fun w M h => by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ω) (f := w) (C := M) hfin h
    rwa [hreal, mul_one, Real.norm_eq_abs] at this
  have hmb1 : ∀ t ≥ 1, |mb t| ≤ B := fun t ht => by
    rw [hmb]
    exact hmean _ _ fun x hx => (habs t (by linarith) x (subset_closure hx)).2.1
  have hma1 : ∀ t ≥ 1, |ma t| ≤ K := fun t ht => by
    rw [hma]
    exact hmean _ _ fun x hx => (habs t (by linarith) x (subset_closure hx)).1
  have hmc1 : ∀ t ≥ 1, |mc t| ≤ K := fun t ht => by
    rw [hmc]
    exact hmean _ _ fun x hx => (habs t (by linarith) x (subset_closure hx)).2.2
  have hR1 : ∀ t ≥ 1, |R t| ≤ B * K := fun t ht => by
    rw [hR]
    exact hmean _ _ fun x hx => hreact t (by linarith) x (subset_closure hx)
  have hmw : ∀ t ≥ 1, |mc t - ma t| ≤ K := fun t ht => by
    have ht0 : 0 < t := by linarith
    have h1 : mc t - ma t = ∫ x in Ω, (c t x - a t x) := by
      rw [hmc, hma, integral_sub (integrableOn_closure hΩ (slice_continuousOn hsol.reg_c ht0))
        (integrableOn_closure hΩ (slice_continuousOn hsol.reg_a ht0))]
    rw [h1]
    exact hmean _ _ fun x hx => hw t ht0.le x (subset_closure hx)
  have hmb0 : ∀ t ≥ 1, 0 ≤ mb t := fun t ht => by
    rw [hmb]
    exact setIntegral_nonneg hmeas fun x hx => (hpos t (by linarith) x (subset_closure hx)).2.1.le
  -- the reaction rate at the means tends to zero
  have hq : Tendsto (fun t => mb t * (mc t - ma t) ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_lipschitz_dissipation (Λ := B * K * (K ^ 2 + 4 * B * K))
      (by positivity) (fun t ht => mul_nonneg (hmb0 t ht) (sq_nonneg _)) ?_ hE0 hE hED hD ?_
    · have hder : ∀ t ≥ 1, HasDerivAt (fun t => mb t * (mc t - ma t) ^ 2)
          (R t * (mc t - ma t) ^ 2 + mb t * (2 * (mc t - ma t) * (-R t - R t))) t := by
        intro t ht
        have ht0 : 0 < t := by linarith
        have hr := reaction_continuousOn hsol ht0
        have h1 : HasDerivAt mb (R t) t := by
          rw [hmb, hR]
          exact hasDerivAt_integral_mean hΩ hsol.reg_b ht0 (hsol.bc_b t ht0) hr (hsol.eq_b t ht0)
        have h2 : HasDerivAt ma (R t) t := by
          rw [hma, hR]
          exact hasDerivAt_integral_mean hΩ hsol.reg_a ht0 (hsol.bc_a t ht0) hr (hsol.eq_a t ht0)
        have h3 : HasDerivAt mc (-R t) t := by
          rw [hmc, hR]
          refine (hasDerivAt_integral_mean hΩ hsol.reg_c ht0 (hsol.bc_c t ht0) hr.fun_neg
            (hsol.eq_c t ht0)).congr_deriv ?_
          rw [integral_neg]
        refine (h1.fun_mul ((h3.fun_sub h2).fun_pow 2)).congr_deriv ?_
        norm_num
      have hbound : ∀ t ≥ 1, |R t * (mc t - ma t) ^ 2 +
          mb t * (2 * (mc t - ma t) * (-R t - R t))| ≤ B * K * (K ^ 2 + 4 * B * K) := by
        intro t ht
        have h1 : |R t * (mc t - ma t) ^ 2| ≤ B * K * K ^ 2 := by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (hR1 t ht) (pow_le_pow_left₀ (abs_nonneg _) (hmw t ht) 2)
            (by positivity) hBK
        have h2 : |mb t * ((mc t - ma t) * R t)| ≤ B * (K * (B * K)) := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (hmb1 t ht) (mul_le_mul (hmw t ht) (hR1 t ht) (abs_nonneg _) hK.le)
            (by positivity) hB.le
        have h3 : mb t * (2 * (mc t - ma t) * (-R t - R t)) =
            -4 * (mb t * ((mc t - ma t) * R t)) := by ring
        have h4 : |-4 * (mb t * ((mc t - ma t) * R t))| =
            4 * |mb t * ((mc t - ma t) * R t)| := by
          rw [abs_mul]; norm_num
        rw [h3]
        refine (abs_add_le _ _).trans ?_
        rw [h4]
        linarith
      intro s hs t hst
      rw [abs_le]
      constructor
      · have h := sub_le_of_deriv_le hst
          (fun r hr => (hder r (le_trans hs hr.1)).fun_neg)
          (fun r hr => (neg_le_abs _).trans (hbound r (le_trans hs hr.1)))
        linarith
      · exact sub_le_of_deriv_le hst (fun r hr => hder r (le_trans hs hr.1))
          (fun r hr => (le_abs_self _).trans (hbound r (le_trans hs hr.1)))
    · rw [Metric.tendsto_atTop']
      intro η hη
      obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = K ^ 2 + 4 * B * K := ⟨_, rfl⟩
      have hQ0 : 0 < Q := by rw [hQ]; positivity
      have hε : 0 < η / (2 * Q) := by positivity
      obtain ⟨T, hT⟩ := eventually_atTop.1
        ((((hA _ hε).and (hBc _ hε)).and (hC _ hε)).and (eventually_ge_atTop 1))
      refine ⟨T, fun t ht => ?_⟩
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ht1⟩ := hT t ht.le
      have ht0 : 0 < t := by linarith
      have hI : IntegrableOn (fun x => b t x * (c t x - a t x) ^ 2) Ω :=
        integrableOn_closure hΩ ((slice_continuousOn hsol.reg_b ht0).mul
          (((slice_continuousOn hsol.reg_c ht0).sub (slice_continuousOn hsol.reg_a ht0)).pow 2))
      have hcst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) =>
          mb t * (mc t - ma t) ^ 2) Ω := integrableOn_const hfin.ne
      have h4 : (∫ x in Ω, b t x * (c t x - a t x) ^ 2) - mb t * (mc t - ma t) ^ 2 =
          ∫ x in Ω, (b t x * (c t x - a t x) ^ 2 - mb t * (mc t - ma t) ^ 2) := by
        rw [integral_sub hI hcst, setIntegral_const, hreal, one_smul]
      rw [Real.dist_eq, sub_zero, h4]
      have h5 := hmean (fun x => b t x * (c t x - a t x) ^ 2 - mb t * (mc t - ma t) ^ 2)
        (η / (2 * Q) * (K ^ 2 + 4 * B * K)) fun x hx => by
          refine cubic_close (hmb1 t ht1) (hw t ht0.le x (subset_closure hx)) (hmw t ht1) ?_ ?_
          · rw [hmb]; exact (h2 x hx).le
          · have h6 : c t x - a t x - (mc t - ma t) = (c t x - mc t) - (a t x - ma t) := by ring
            have h7 : |c t x - mc t| < η / (2 * Q) := by rw [hmc]; exact h3 x hx
            have h8 : |a t x - ma t| < η / (2 * Q) := by rw [hma]; exact h1 x hx
            rw [h6]
            refine (abs_sub _ _).trans ?_
            linarith
      rw [← hQ] at h5
      have h9 : η / (2 * Q) * Q = η / 2 := by field_simp
      linarith
  -- a convergent subsequence of the means
  intro u hu
  have hbounded : Bornology.IsBounded (Icc (-K) K ×ˢ (Icc (-B) B ×ˢ Icc (-K) K)) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).isBounded
  have hfreq : ∃ᶠ k in atTop, (ma (u k), mb (u k), mc (u k)) ∈
      Icc (-K) K ×ˢ (Icc (-B) B ×ˢ Icc (-K) K) := by
    refine Eventually.frequently ?_
    filter_upwards [hu.eventually (eventually_ge_atTop 1)] with k hk
    exact ⟨abs_le.1 (hma1 _ hk), abs_le.1 (hmb1 _ hk), abs_le.1 (hmc1 _ hk)⟩
  obtain ⟨⟨α, β, γ⟩, _, ψ, hψ, hlim⟩ := tendsto_subseq_of_frequently_bounded hbounded hfreq
  have huψ : Tendsto (fun k => u (ψ k)) atTop atTop := hu.comp hψ.tendsto_atTop
  have hlα : Tendsto (fun k => ma (u (ψ k))) atTop (𝓝 α) := (continuous_fst.tendsto _).comp hlim
  have hlβ : Tendsto (fun k => mb (u (ψ k))) atTop (𝓝 β) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hlγ : Tendsto (fun k => mc (u (ψ k))) atTop (𝓝 γ) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hzero : β * (γ - α) ^ 2 = 0 :=
    tendsto_nhds_unique (hlβ.mul ((hlγ.sub hlα).pow 2)) (hq.comp huψ)
  have hunif : ∀ (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (mw : ℝ → ℝ) (l : ℝ),
      (∀ η > 0, ∀ᶠ t in atTop, ∀ x ∈ Ω, |w t x - mw t| < η) →
      Tendsto (fun k => mw (u (ψ k))) atTop (𝓝 l) →
      TendstoUniformlyOn (fun k => w (u (ψ k))) (fun _ => l) atTop Ω := by
    intro w mw l h1 h2
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [huψ.eventually (h1 (η / 2) (by positivity)),
      Metric.tendsto_nhds.1 h2 (η / 2) (by positivity)] with k h3 h4 x hx
    have h5 := h3 x hx
    rw [Real.dist_eq] at h4 ⊢
    rw [abs_sub_comm]
    have h6 := abs_sub_le (w (u (ψ k)) x) (mw (u (ψ k))) l
    linarith
  refine ⟨ψ, hψ, α, β, γ, ?_, hunif a ma α (by rw [hma]; exact hA) hlα,
    hunif b mb β (by rw [hmb]; exact hBc) hlβ, hunif c mc γ (by rw [hmc]; exact hC) hlγ⟩
  rcases mul_eq_zero.1 hzero with h | h
  · rw [h, zero_mul]
  · rw [pow_eq_zero_iff two_ne_zero] at h
    rw [h, mul_zero]
