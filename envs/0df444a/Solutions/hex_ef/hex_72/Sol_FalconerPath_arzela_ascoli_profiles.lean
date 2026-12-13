-- Prove2me | solution 1 for FalconerPath.arzela_ascoli_profiles
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T07:06:36.254056+00:00
-- url     : https://prove2.me/submissions/111caa1d-35ce-4a46-aa8d-eb7a1ae8c958

import Definitions.hex_49.hex_fe.Def_FalconerPath_defs
import Mathlib
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

theorem solution (n : ℕ) (m : ℕ → ℝ → ℝ)
    (hzero : ∀ j, m j 0 = 0)
    (hmono : ∀ j, MonotoneOn (m j) (Icc 0 1))
    (hlip : ∀ j, LipschitzOnWith (Real.toNNReal n) (m j) (Icc 0 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ limit : ℝ → ℝ,
      limit 0 = 0 ∧ MonotoneOn limit (Icc 0 1) ∧
      LipschitzOnWith (Real.toNNReal n) limit (Icc 0 1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ u ∈ Icc (0:ℝ) 1,
        |m (φ j) u-limit u| < ε := by
  set L : ℝ≥0 := Real.toNNReal n with hL
  have hc : ∀ j, Continuous (fun x : Icc (0:ℝ) 1 => m j x) := fun j =>
    ((hlip j).continuousOn).domRestrict
  let g : ℕ → (Icc (0:ℝ) 1 →ᵇ ℝ) := fun j => BoundedContinuousFunction.mkOfCompact ⟨_, hc j⟩
  have hg : ∀ j x, g j x = m j x := fun j x => rfl
  have hgl : ∀ j, LipschitzWith L (g j) := by
    intro j
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [hg, hg]
    have := (hlip j).dist_le_mul x x.2 y y.2
    simpa [Subtype.dist_eq] using this
  have hrange : ∀ (f : Icc (0:ℝ) 1 →ᵇ ℝ) (x : Icc (0:ℝ) 1), f ∈ Set.range g → f x ∈ Icc (0:ℝ) L := by
    rintro f x ⟨j, rfl⟩
    rw [hg]
    refine ⟨?_, ?_⟩
    · have := hmono j (left_mem_Icc.2 zero_le_one) x.2 x.2.1
      simpa [hzero] using this
    · have := (hlip j).dist_le_mul x x.2 0 (left_mem_Icc.2 zero_le_one)
      rw [hzero, Real.dist_eq, Real.dist_eq] at this
      have h1 : |m j x| ≤ L * |(x:ℝ) - 0| := by simpa using this
      have h2 : |(x:ℝ) - 0| ≤ 1 := by simpa [abs_of_nonneg x.2.1] using x.2.2
      calc m j x ≤ |m j x| := le_abs_self _
        _ ≤ L * |(x:ℝ) - 0| := h1
        _ ≤ L * 1 := by gcongr
        _ = L := mul_one _
  have heq : Equicontinuous ((↑) : Set.range g → Icc (0:ℝ) 1 → ℝ) := by
    have : UniformEquicontinuous ((↑) : Set.range g → Icc (0:ℝ) 1 → ℝ) :=
      LipschitzWith.uniformEquicontinuous _ L (by
        rintro ⟨_, j, rfl⟩; exact hgl j)
    exact this.equicontinuous
  have hcomp := BoundedContinuousFunction.arzela_ascoli (Icc (0:ℝ) L) isCompact_Icc (Set.range g) hrange heq
  obtain ⟨G, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := g) (fun j => subset_closure ⟨j, rfl⟩)
  have hpt : ∀ x : Icc (0:ℝ) 1, Tendsto (fun j => m (φ j) x) atTop (𝓝 (G x)) := by
    intro x
    have := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hlim).tendsto_at x
    simpa [hg] using this
  refine ⟨φ, hφ, fun x => if h : x ∈ Icc (0:ℝ) 1 then G ⟨x, h⟩ else 0, ?_, ?_, ?_, ?_⟩
  · have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
    simp only [h0, dite_true]
    have := hpt ⟨0, h0⟩
    simp only [hzero] at this
    exact tendsto_nhds_unique this tendsto_const_nhds |>.symm ▸ rfl
  · intro x hx y hy hxy
    simp only [hx, hy, dite_true]
    exact le_of_tendsto_of_tendsto (hpt ⟨x, hx⟩) (hpt ⟨y, hy⟩)
      (Eventually.of_forall fun j => hmono (φ j) hx hy hxy)
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simp only [hx, hy, dite_true]
    have h := (hpt ⟨x, hx⟩).dist (hpt ⟨y, hy⟩)
    refine le_of_tendsto h (Eventually.of_forall fun j => ?_)
    simpa using (hlip (φ j)).dist_le_mul x hx y hy
  · intro ε hε
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hlim (ε/2) (by positivity)
    refine ⟨J, fun j hj u hu => ?_⟩
    have h1 := (BoundedContinuousFunction.dist_coe_le_dist (⟨u, hu⟩ : Icc (0:ℝ) 1)).trans_lt (hJ j hj)
    have h2 : ((g ∘ φ) j) ⟨u, hu⟩ = m (φ j) u := hg _ _
    simp only [hu, dite_true, Real.dist_eq] at h1 ⊢
    rw [h2] at h1
    linarith [h1]
