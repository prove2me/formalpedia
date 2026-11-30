-- Prove2me | solution 1 for exists_maximal_packing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:56:43.167626+00:00
-- url     : https://prove2.me/submissions/d38c19e0-c9b5-4932-b643-62968e8bb01b

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber

set_option autoImplicit false
open MeasureTheory Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem _root_.solution {E : Type*} [PseudoMetricSpace E]
    {s : Set E} (eps : ℝ) (heps : 0 < eps) (hs : TotallyBounded s) :
    ∃ t : Finset E, IsPacking t eps s ∧
      (∀ x ∈ s, x ∉ t → ∃ y ∈ t, dist x y ≤ eps) := by
  classical
  -- Get the cover that bounds packing sizes
  have heps2 : 0 < eps / 2 := by linarith
  obtain ⟨cover, _, hcover_finite, hcover⟩ := Metric.finite_approx_of_totallyBounded hs (eps / 2) heps2
  -- Any packing has size at most |cover|
  have hbound : ∀ t : Finset E, IsPacking t eps s → t.card ≤ cover.ncard := by
    intro t ht
    have ht_sep : (t : Set E).Pairwise (fun x y => eps < dist x y) := ht.2
    have hmaps : ∀ x ∈ t, ∃ c ∈ cover, x ∈ Metric.ball c (eps / 2) := fun x hx => by
      have hxs := ht.1 hx
      have := hcover hxs
      simp only [Set.mem_iUnion] at this
      obtain ⟨c, hc, hxball⟩ := this
      exact ⟨c, hc, hxball⟩
    let f : t → cover := fun ⟨x, hx⟩ => ⟨(hmaps x hx).choose, (hmaps x hx).choose_spec.1⟩
    have hf_inj : Function.Injective f := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ heq
      simp only [f, Subtype.mk.injEq] at heq
      have hxc := (hmaps x hx).choose_spec.2
      have hyc : y ∈ Metric.ball (hmaps y hy).choose (eps / 2) := (hmaps y hy).choose_spec.2
      by_cases hxy : x = y
      · exact Subtype.ext hxy
      · exfalso
        have hsep_xy := ht_sep hx hy hxy
        have heq' : (hmaps x hx).choose = (hmaps y hy).choose := heq
        have hdist : dist x y < eps := by
          calc dist x y ≤ dist x (hmaps x hx).choose + dist (hmaps x hx).choose y := dist_triangle _ _ _
            _ < eps / 2 + eps / 2 := by
              apply add_lt_add
              · exact Metric.mem_ball.mp hxc
              · rw [heq', dist_comm]; exact Metric.mem_ball.mp hyc
            _ = eps := by ring
        linarith
    haveI : Finite cover := hcover_finite
    haveI : Fintype cover := Fintype.ofFinite cover
    calc t.card = Fintype.card t := by rw [Fintype.card_coe]
      _ ≤ Fintype.card cover := Fintype.card_le_of_injective f hf_inj
      _ = cover.ncard := by
          rw [Set.ncard_eq_toFinset_card cover]
          simp [Set.toFinset_card]
  -- Construct maximal packing by induction on (bound - current_size)
  let bound := cover.ncard
  -- Iterate: if current packing is not maximal, extend it
  have iterate : ∀ n : ℕ, ∀ t : Finset E, IsPacking t eps s → bound - t.card = n →
      ∃ t' : Finset E, t ⊆ t' ∧ IsPacking t' eps s ∧
        (∀ x ∈ s, x ∉ t' → ∃ y ∈ t', dist x y ≤ eps) := by
    intro n
    induction n with
    | zero =>
      intro t ht_pack heq
      -- bound - t.card = 0, so t.card ≥ bound, hence t must be maximal
      use t, Finset.Subset.refl t, ht_pack
      intro x hxs hxt
      by_contra h
      push Not at h
      -- x is ε-separated from t, so we could add x
      have hx_sep : ∀ y ∈ t, eps < dist x y := fun y hy => h y hy
      have ht'_pack : IsPacking (insert x t) eps s := by
        constructor
        · intro y hy
          rw [Finset.mem_coe, Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact hxs
          · exact ht_pack.1 hy
        · intro y hy z hz hyz
          rw [Finset.mem_coe, Finset.mem_insert] at hy hz
          rcases hy with rfl | hy <;> rcases hz with rfl | hz
          · exact absurd rfl hyz
          · exact hx_sep z hz
          · rw [dist_comm]; exact hx_sep y hy
          · exact ht_pack.2 hy hz hyz
      have h_bound := hbound (insert x t) ht'_pack
      have h_card : (insert x t).card = t.card + 1 := Finset.card_insert_of_notMem hxt
      omega
    | succ n ih =>
      intro t ht_pack heq
      by_cases hmaximal : ∀ x ∈ s, x ∉ t → ∃ y ∈ t, dist x y ≤ eps
      · use t, Finset.Subset.refl t, ht_pack, hmaximal
      · push Not at hmaximal
        obtain ⟨x, hxs, hxt, hx_sep⟩ := hmaximal
        -- Add x to get a larger packing
        have ht'_pack : IsPacking (insert x t) eps s := by
          constructor
          · intro y hy
            rw [Finset.mem_coe, Finset.mem_insert] at hy
            rcases hy with rfl | hy
            · exact hxs
            · exact ht_pack.1 hy
          · intro y hy z hz hyz
            rw [Finset.mem_coe, Finset.mem_insert] at hy hz
            rcases hy with rfl | hy <;> rcases hz with rfl | hz
            · exact absurd rfl hyz
            · have := hx_sep z hz; linarith
            · have := hx_sep y hy; rw [dist_comm]; linarith
            · exact ht_pack.2 hy hz hyz
        have h_card : (insert x t).card = t.card + 1 := Finset.card_insert_of_notMem hxt
        have h_gap : bound - (insert x t).card = n := by omega
        obtain ⟨t'', ht''_sub, ht''_pack, ht''_max⟩ := ih (insert x t) ht'_pack h_gap
        exact ⟨t'', Finset.Subset.trans (Finset.subset_insert x t) ht''_sub, ht''_pack, ht''_max⟩
  -- Apply with empty packing
  have hempty_pack : IsPacking (∅ : Finset E) eps s := by
    constructor
    · simp
    · simp
  have hgap : bound - (∅ : Finset E).card = bound := by simp
  obtain ⟨t, _, ht_pack, ht_max⟩ := iterate bound ∅ hempty_pack hgap
  exact ⟨t, ht_pack, ht_max⟩
