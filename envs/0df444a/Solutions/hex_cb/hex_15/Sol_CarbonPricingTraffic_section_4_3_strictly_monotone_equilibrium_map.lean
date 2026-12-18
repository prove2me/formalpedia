-- Prove2me | solution 1 for CarbonPricingTraffic.section_4_3_strictly_monotone_equilibrium_map
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:42:29.527732+00:00
-- url     : https://prove2.me/submissions/00a0f6f8-ccce-4f4f-b4e4-ece555e85517

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6b.hex_c4.Thm_CarbonPricingTraffic_section_1_2_smith_monotone
import Theorems.hex_34.hex_08.Thm_CarbonPricingTraffic_section_3_1_wardrop_closed_graph

namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux

open CarbonPricingTraffic CarbonPricingTraffic.Aux in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) :
    (∃ xf : (J → ℝ) → N.Flow, (∀ l, N.WE τ (Inst.constExt g0) l = {xf l}) ∧ Continuous xf) ∧
    ∀ (g1 : N.Path → ℝ) (t₁ t₂ B : ℝ), t₁ ≤ t₂ → (∃ x ∈ N.WE1 τ g1 t₂, N.G1 g1 x ≤ B) →
      (∃ x ∈ N.WE1 τ g1 t₁, B ≤ N.G1 g1 x) →
      ∃ t ∈ Set.Icc t₁ t₂, ∀ x ∈ N.WE1 τ g1 t, N.G1 g1 x = B := by
  have hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x hx y hy
    by_cases h : x = y
    · subst h; simp
    · exact (hsm x hx y hy h).le
  have part1 : ∀ {K : Type} [Fintype K] (h0 : K → N.Path → ℝ),
      ∃ xf : (K → ℝ) → N.Flow, (∀ l, N.WE τ (Inst.constExt h0) l = {xf l}) ∧ Continuous xf := by
    intro K _ h0
    have hdiff : ∀ (l : K → ℝ) (x y : N.Flow),
        ∑ ip, (Inst.pricedCost τ (Inst.constExt h0) l x ip -
          Inst.pricedCost τ (Inst.constExt h0) l y ip) * (x ip - y ip) =
        ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
      intro l x y
      refine Finset.sum_congr rfl fun ip _ => ?_
      simp only [Inst.pricedCost, Inst.constExt]; ring
    have hcost : ∀ l : K → ℝ, ContinuousOn (Inst.pricedCost τ (Inst.constExt h0) l) N.feasible := by
      intro l
      refine continuousOn_pi.2 fun ip => ?_
      have hc : ContinuousOn (fun y : N.Flow => ∑ j, l j * Inst.constExt h0 j y ip) N.feasible := by
        simp only [Inst.constExt]
        exact continuousOn_const
      exact ((continuous_apply ip).comp_continuousOn hτ).add hc
    have hu : ∀ l : K → ℝ, ∃! x, N.IsWardrop (Inst.pricedCost τ (Inst.constExt h0) l) x := by
      intro l
      refine (section_1_2_smith_monotone N _ (hcost l) (fun x hx y hy => ?_)).2.2.2.2
        (fun x hx y hy hne => ?_)
      · rw [hdiff]; exact hmon x hx y hy
      · rw [hdiff]; exact hsm x hx y hy hne
    choose xf hxf hu' using hu
    have hWE : ∀ l, N.WE τ (Inst.constExt h0) l = {xf l} := by
      intro l
      ext x
      constructor
      · intro hx; exact hu' l x hx
      · intro hx; rw [Set.mem_singleton_iff.1 hx]; exact hxf l
    refine ⟨xf, hWE, ?_⟩
    rw [continuous_iff_seqContinuous]
    intro lam l0 hlam
    refine (feasible_compact N).tendsto_nhds_of_unique_mapClusterPt
      (Filter.Eventually.of_forall fun n => (hxf (lam n)).1) fun x _ hclus => ?_
    obtain ⟨ψ, hψ, hconv⟩ := hclus.tendsto_subseq
    have hg : ∀ j, ContinuousOn (Inst.constExt h0 j) N.feasible := fun j =>
      continuousOn_const (c := fun ip => h0 j ip)
    have := section_3_1_wardrop_closed_graph N τ hτ (Inst.constExt h0) hg (lam ∘ ψ)
      (xf ∘ lam ∘ ψ) l0 x (hlam.comp hψ.tendsto_atTop) hconv (fun n => hxf _)
    exact hu' l0 x this
  refine ⟨part1 g0, fun g1 t₁ t₂ B h12 ⟨x₂, hx₂, hB₂⟩ ⟨x₁, hx₁, hB₁⟩ => ?_⟩
  obtain ⟨xf, hWE, hcont⟩ := part1 (fun (_ : Unit) => g1)
  have hW1 : ∀ t : ℝ, N.WE1 τ g1 t = {xf (fun _ => t)} := fun t => hWE (fun _ => t)
  let φ : ℝ → ℝ := fun t => N.G1 g1 (xf (fun _ => t))
  have hφc : Continuous φ := by
    have h1 : Continuous fun t : ℝ => xf (fun _ => t) := hcont.comp (continuous_pi fun _ => continuous_id)
    exact continuous_finsetSum _ fun ip _ => continuous_const.mul ((continuous_apply ip).comp h1)
  have e₂ : x₂ = xf (fun _ => t₂) := by
    have := hx₂; rw [hW1] at this; exact this
  have e₁ : x₁ = xf (fun _ => t₁) := by
    have := hx₁; rw [hW1] at this; exact this
  have hmem : B ∈ Set.Icc (φ t₂) (φ t₁) := by
    refine ⟨?_, ?_⟩
    · show N.G1 g1 (xf (fun _ => t₂)) ≤ B
      rw [← e₂]; exact hB₂
    · show B ≤ N.G1 g1 (xf (fun _ => t₁))
      rw [← e₁]; exact hB₁
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' h12 hφc.continuousOn hmem
  refine ⟨t, ht, fun x hx => ?_⟩
  rw [hW1] at hx
  rw [Set.mem_singleton_iff.1 hx]
  exact hφt
