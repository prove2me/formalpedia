-- Prove2me | solution 1 for C0Semigroup.continuousOn_orbit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:43.755035+00:00
-- url     : https://prove2.me/submissions/6da33613-d2ac-4020-80d5-192ecafec569

module
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
public import Theorems.hex_92.hex_a8.Thm_C0Semigroup_exists_exp_bound
public import Theorems.hex_c1.hex_84.Thm_C0Semigroup_norm_orbit_sub_le

set_option autoImplicit true
@[expose] public section
public section
open Filter Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
open C0Semigroup
variable (S : C0Semigroup 𝕜 X)
namespace C0Semigroup
theorem _root_.solution [CompleteSpace X] (y : X) :
    ContinuousOn (fun t => S.T t y) (Set.Ici 0) := by
  obtain ⟨ω, hω, M, hM, hexp⟩ := S.exists_exp_bound
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  rw [Set.mem_Ici] at ht₀
  -- uniform bound `‖T a‖ ≤ K` for `a ∈ [0, t₀]`, with `K := M exp (ω t₀)`
  obtain ⟨K, hKpos, hK⟩ : ∃ K > 0, ∀ a, 0 ≤ a → a ≤ t₀ → ‖S.T a‖ ≤ K := by
    refine ⟨M * Real.exp (ω * t₀), mul_pos (by linarith) (Real.exp_pos _), ?_⟩
    intro a ha hat
    calc ‖S.T a‖ ≤ M * Real.exp (ω * a) := hexp a ha
      _ ≤ M * Real.exp (ω * t₀) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hat hω)) (by linarith)
  -- strong continuity at `0`, with tolerance `ε / K`
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 (S.T_cont y) (ε / K) (div_pos hε hKpos)
  -- key estimate: `‖T (a + h) y - T a y‖ < ε` for `a ∈ [0, t₀]`, `h ∈ [0, δ)`
  have key : ∀ a h : ℝ, 0 ≤ a → a ≤ t₀ → 0 ≤ h → h < δ →
      ‖S.T (a + h) y - S.T a y‖ < ε := by
    intro a h ha hat hh hhδ
    have h1 : dist (S.T h y) y < ε / K := by
      apply hcont (Set.mem_Ici.2 hh)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hh]
      exact hhδ
    rw [dist_eq_norm] at h1
    have h2 : K * ‖S.T h y - y‖ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ hKpos).1 h1
    have h3 : ‖S.T a‖ * ‖S.T h y - y‖ ≤ K * ‖S.T h y - y‖ :=
      mul_le_mul_of_nonneg_right (hK a ha hat) (norm_nonneg _)
    have h4 := S.norm_orbit_sub_le y a h ha hh
    linarith
  refine ⟨δ, hδ, fun t ht hdist => ?_⟩
  rw [Set.mem_Ici] at ht
  rw [Real.dist_eq] at hdist
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hdist
  show dist (S.T t y) (S.T t₀ y) < ε
  rw [dist_eq_norm]
  rcases le_total t₀ t with htt | htt
  · -- case `t₀ ≤ t`: apply `key` with `a = t₀`, `h = t - t₀`
    have := key t₀ (t - t₀) ht₀ le_rfl (by linarith) (by linarith)
    rwa [show t₀ + (t - t₀) = t by ring] at this
  · -- case `t ≤ t₀`: apply `key` with `a = t`, `h = t₀ - t`
    have := key t (t₀ - t) ht htt (by linarith) (by linarith)
    rwa [show t + (t₀ - t) = t₀ by ring, norm_sub_rev] at this
end C0Semigroup
