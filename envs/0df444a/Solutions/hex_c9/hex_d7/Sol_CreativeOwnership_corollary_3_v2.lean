-- Prove2me | solution 1 for CreativeOwnership.corollary_3_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:28:43.594744+00:00
-- url     : https://prove2.me/submissions/5bd718ec-3d76-4c8c-97cd-34f36caca1fe

import Mathlib
import Definitions.hex_30.hex_5a.Def_CreativeOwnership_Asymp_Process
import Definitions.hex_ab.hex_b4.Def_CreativeOwnership_Asymp_Ratio
import Definitions.hex_b6.hex_53.Def_CreativeOwnership_Groups_Protected
import Theorems.hex_1e.hex_34.Thm_CreativeOwnership_hull_leave_one_out
open MeasureTheory Filter Topology ProbabilityTheory
open scoped Pointwise

namespace CreativeOwnership.C3Aux
open CreativeOwnership

lemma g_convexHull_eq {d : ℕ} (g : Generator (Creation d)) (hconv : IsConvexValued g)
    (C : Set (Creation d)) : g (convexHull ℝ C) = g C := by
  apply le_antisymm
  · have h1 : convexHull ℝ C ⊆ g C := convexHull_min (g.le_closure C) (hconv C)
    simpa using g.monotone h1
  · exact g.monotone (subset_convexHull ℝ C)

lemma ratio_bounds' {d : ℕ} (g : Generator (Creation d)) (hconv : IsConvexValued g)
    (C Q : Set (Creation d)) (ε δ : ℝ) (hε : ε ∈ Set.Ioo (0:ℝ) 1)
    (hulsC : (1 - ε) • g (convexHull ℝ C) ⊆ g ((1 - δ) • convexHull ℝ C))
    (hQ1 : g ((1 - δ) • convexHull ℝ C) ⊆ Q) (hQ2 : Q ⊆ g C)
    (hpos : volume (g C) ≠ 0) (hfin : volume (g C) ≠ ⊤) :
    ENNReal.ofReal ((1 - ε) ^ d) ≤ volume Q / volume (g C) ∧ volume Q / volume (g C) ≤ 1 := by
  rw [g_convexHull_eq g hconv] at hulsC
  have hvol : volume ((1 - ε) • g C) = ENNReal.ofReal ((1 - ε) ^ d) * volume (g C) := by
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin]
    congr 2
    rw [abs_of_nonneg]
    exact pow_nonneg (by linarith [hε.2]) _
  constructor
  · rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin), ← hvol]
    exact measure_mono (hulsC.trans hQ1)
  · exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono hQ2)

lemma sandwich {d : ℕ} (g : Generator (Creation d)) (hconv : IsConvexValued g)
    (C : Set (Creation d)) (δ : ℝ) (h0 : (0 : Creation d) ∈ convexHull ℝ C)
    (hloo : ∀ c ∈ C, (1 - δ) • convexHull ℝ C ⊆ convexHull ℝ (C \ {c}))
    (𝒜 : Set (Set (Creation d))) (h𝒜 : ∀ A ∈ 𝒜, ∃ x, A = {x}) :
    g ((1 - δ) • convexHull ℝ C) ⊆ protectedPermissibleSet g 𝒜 C := by
  have hCne : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at h0
  obtain ⟨c0, hc0⟩ := hCne
  have hgC : g ((1 - δ) • convexHull ℝ C) ⊆ g C :=
    calc g ((1 - δ) • convexHull ℝ C) ⊆ g (convexHull ℝ (C \ {c0})) := g.monotone (hloo c0 hc0)
      _ = g (C \ {c0}) := g_convexHull_eq g hconv _
      _ ⊆ g C := g.monotone Set.sdiff_subset
  refine Set.subset_inter hgC (Set.subset_iInter₂ fun A hA => ?_)
  obtain ⟨x, rfl⟩ := h𝒜 A hA
  by_cases hx : x ∈ C
  · calc g ((1 - δ) • convexHull ℝ C) ⊆ g (convexHull ℝ (C \ {x})) := g.monotone (hloo x hx)
      _ = g (C \ {x}) := g_convexHull_eq g hconv _
  · rwa [Set.sdiff_singleton_eq_self hx]

theorem c3_aux {d : ℕ} (hd : 1 ≤ d) (g : Generator (Creation d)) (hconv : IsConvexValued g)
    (huls : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ C : Set (Creation d), (0 : Creation d) ∈ C →
      (1 - ε) • g C ⊆ g ((1 - δ) • C)) (hfin : ∀ C : Set (Creation d), C.Finite → volume (g C) ≠ ⊤)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0))) :
    ∀ᵐ ω ∂P, ∀ 𝒜 : ℕ → Set (Set (Creation d)), (∀ n, ∀ A ∈ 𝒜 n, ∃ x, A = {x}) →
      Tendsto (fun n : ℕ => volume (protectedPermissibleSet g (𝒜 n) (corpus X n ω)) /
        volume (g (corpus X n ω))) atTop (𝓝 1) := by
  set ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2) with hεdef
  have hε : ∀ m, ε m ∈ Set.Ioo (0 : ℝ) 1 := by
    intro m
    have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    refine ⟨by simp only [hεdef]; positivity, ?_⟩
    simp only [hεdef]
    rw [div_lt_one h2]; linarith [Nat.cast_nonneg (α := ℝ) m]
  choose δ hδ hδC using fun m => huls (ε m) (hε m)
  have hA : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n in atTop,
      (0 : Creation d) ∈ convexHull ℝ (corpus X n ω) ∧
      0 < volume (convexHull ℝ (corpus X n ω)) ∧
      ∀ c ∈ corpus X n ω, (1 - δ m) • convexHull ℝ (corpus X n ω) ⊆
        convexHull ℝ (corpus X n ω \ {c}) :=
    ae_all_iff.2 fun m => CreativeOwnership.hull_leave_one_out hd P X hX hult (δ m) (hδ m)
  filter_upwards [hA] with ω hω 𝒜 h𝒜
  have hbd : ∀ m : ℕ, ∀ᶠ n in atTop,
      ENNReal.ofReal ((1 - ε m) ^ d) ≤ volume (protectedPermissibleSet g (𝒜 n) (corpus X n ω)) /
        volume (g (corpus X n ω)) ∧
      volume (protectedPermissibleSet g (𝒜 n) (corpus X n ω)) / volume (g (corpus X n ω)) ≤ 1 := by
    intro m
    filter_upwards [hω m] with n ⟨h0, hvol, hloo⟩
    have hKg : convexHull ℝ (corpus X n ω) ⊆ g (corpus X n ω) :=
      convexHull_min (g.le_closure _) (hconv _)
    refine ratio_bounds' g hconv (corpus X n ω) _ (ε m) (δ m) (hε m)
      (hδC m _ h0) (sandwich g hconv _ (δ m) h0 hloo (𝒜 n) (h𝒜 n)) Set.inter_subset_left ?_ ?_
    · exact (lt_of_lt_of_le hvol (measure_mono hKg)).ne'
    · exact hfin _ ((Set.finite_Iio n).image _)
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 - ε m) ^ d)) atTop (𝓝 1) := by
    have h1 : Tendsto ε atTop (𝓝 0) := by
      simp only [hεdef]
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun m => (1 - ε m) ^ d) atTop (𝓝 ((1 - 0) ^ d)) :=
      (tendsto_const_nhds.sub h1).pow d
    rw [sub_zero, one_pow] at h2
    have := (ENNReal.tendsto_ofReal h2)
    rwa [ENNReal.ofReal_one] at this
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨m, hm⟩ := (hlim.eventually (lt_mem_nhds ha)).exists
    filter_upwards [hbd m] with n hn
    exact lt_of_lt_of_le hm hn.1
  · intro a ha
    filter_upwards [hbd 0] with n hn
    exact lt_of_le_of_lt hn.2 ha

end CreativeOwnership.C3Aux

open CreativeOwnership in
theorem solution {d : ℕ} (hd : 1 ≤ d) (g : Generator (Creation d)) (hconv : IsConvexValued g)
    (huls : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ C : Set (Creation d), (0 : Creation d) ∈ C →
      (1 - ε) • g C ⊆ g ((1 - δ) • C)) (hfin : ∀ C : Set (Creation d), C.Finite → volume (g C) ≠ ⊤)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Creation d) (hX : IsCreativeProcess P X)
    (hult : HasUniformLightTails (P.map (X 0))) :
    ∀ᵐ ω ∂P, ∀ 𝒜 : ℕ → Set (Set (Creation d)), (∀ n, ∀ A ∈ 𝒜 n, ∃ x, A = {x}) →
      Tendsto (fun n : ℕ => volume (protectedPermissibleSet g (𝒜 n) (corpus X n ω)) /
        volume (g (corpus X n ω))) atTop (𝓝 1) :=
  CreativeOwnership.C3Aux.c3_aux hd g hconv huls hfin P X hX hult
