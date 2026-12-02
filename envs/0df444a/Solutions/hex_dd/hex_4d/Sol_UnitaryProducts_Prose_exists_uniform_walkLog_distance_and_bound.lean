-- Prove2me | solution 1 for UnitaryProducts.Prose.exists_uniform_walkLog_distance_and_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:38:58.443952+00:00
-- url     : https://prove2.me/submissions/281b7bfe-9500-46d3-830c-28baa6ad39f8

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Theorems.hex_84.hex_d0.Thm_UnitaryProducts_Prose_exists_uniform_walkLogResolvent_bound
public import Theorems.hex_29.hex_6a.Thm_UnitaryProducts_Prose_exp_neg_I_mem_slitPlane
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
attribute [local instance] matrixCStarAlgebra
open UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (a : ℝ → ℝ) (w : ℝ)
    (W : ℝ → 𝕄) (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hW : ContinuousOn W (Icc (0 : ℝ) 1)) (hunit : (walk W 1).1)
    (harc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (W s),
      ∃ x ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (x : ℂ)))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∃ ε > 0, ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| ≤ δ →
      (∀ z ∈ spectrum ℂ (Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ)) • W s),
        ∀ x : ℝ, x ≤ 0 → ε ≤ ‖z - (x : ℂ)‖) ∧
      (spectrum ℂ (Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ)) • W s) ⊆
        Complex.slitPlane) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        ‖walkLogResolvent (Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ)) • W s) u‖ ≤ C := by
  let r := (π + w / 2) / 2
  let K := (fun t : ℝ ↦ Complex.exp (-I * (t : ℂ))) '' Icc (-r) r
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hcut : K ⊆ Complex.slitPlane := by
    rintro z ⟨t, ht, rfl⟩
    apply exp_neg_I_mem_slitPlane
    dsimp [r] at ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨ε, hε, he⟩ := hK.exists_thickening_subset_open Complex.isOpen_slitPlane hcut
  have hsep : ∀ z ∈ K, ∀ x : ℝ, x ≤ 0 → ε ≤ ‖z - (x : ℂ)‖ := by
    intro z hz x hx
    by_contra! hlt
    have hm : (x : ℂ) ∈ Metric.thickening ε K := by
      apply Metric.mem_thickening_iff.mpr
      refine ⟨z, hz, ?_⟩
      simpa only [dist_eq_norm, norm_sub_rev] using hlt
    have hc := Complex.mem_slitPlane_iff.mp (he hm)
    exact (not_lt_of_ge hx) (by simpa using hc)
  have hev : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] s₀,
      |a s - a s₀| < (2 * π - w) / 4 := by
    have ht := ((ha s₀ hs₀).sub (continuousWithinAt_const (b := a s₀))).abs
    exact ht.eventually (gt_mem_nhds (by simp; linarith))
  obtain ⟨ρ, hρ, heρ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨δ, hδ, C, hC⟩ := exists_uniform_walkLogResolvent_bound a w W hw ha hW
    hunit harc hs₀
  refine ⟨min δ (ρ / 2), lt_min hδ (half_pos hρ), ε, hε, C, ?_⟩
  intro s hs hd
  have hdδ := hd.trans (min_le_left _ _)
  refine ⟨?_, hC s hs hdδ⟩
  intro z hz x hx
  apply hsep z _ x hx
  rw [spectrum.smul_eq_smul _ _ (spectrum.nonempty _)] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨t, ht, rfl⟩ := harc s hs y hy
  have hdρ : dist s s₀ < ρ := by
    rw [Real.dist_eq]
    have hh := hd.trans (min_le_right _ _)
    linarith
  have ha' := abs_lt.mp (show |a s - a s₀| < (2 * π - w) / 4 from heρ ⟨hdρ, hs⟩)
  refine ⟨t - (a s₀ + w / 2), ?_, ?_⟩
  · dsimp [r]
    constructor <;> linarith [ht.1, ht.2, ha'.1, ha'.2]
  · dsimp only
    rw [smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
end UnitaryProducts.Prose
