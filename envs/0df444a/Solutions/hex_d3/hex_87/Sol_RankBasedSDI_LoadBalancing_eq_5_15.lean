-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.eq_5_15
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:19:44.739496+00:00
-- url     : https://prove2.me/submissions/5ae78d0f-7dd0-40d0-8724-0fb4cec94a06
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Theorems.hex_c5.hex_7e.Thm_RankBasedSDI_LoadBalancing_eq_5_15_collision_null
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_eq_5_15
open RankBasedSDI.LoadBalancing

theorem rc_union {N : ℕ} (x : Fin N → ℝ) (k : Fin N) :
    rankCount x k = ((Finset.univ.filter (fun l => x l < x k)) ∪
      (Finset.univ.filter (fun l => l ≤ k ∧ x l = x k))).card := by
  unfold rankCount
  rw [Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro l _ h1 h2
  exact absurd h2.2 (ne_of_lt h1)

theorem rc_lt {N : ℕ} (x : Fin N → ℝ) (i j : Fin N)
    (h : x i < x j ∨ (x i = x j ∧ i < j)) : rankCount x i < rankCount x j := by
  rw [rc_union, rc_union]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j, ?_, ?_⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩)
    · intro hj
      rcases Finset.mem_union.mp hj with hj | hj
      · have := (Finset.mem_filter.mp hj).2
        rcases h with h | h
        · linarith
        · linarith [h.1]
      · obtain ⟨hji, hxe⟩ := (Finset.mem_filter.mp hj).2
        rcases h with h | h
        · linarith
        · exact absurd h.2 (not_lt.mpr hji)
  · intro l hl
    rcases Finset.mem_union.mp hl with hl | hl
    · have := (Finset.mem_filter.mp hl).2
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rcases h with h | h
      · linarith
      · linarith [h.1]
    · obtain ⟨hli, hxe⟩ := (Finset.mem_filter.mp hl).2
      rcases h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hli h.2.le, by rw [hxe, h.1]⟩)

theorem rank_val {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : (rank x i).val = rankCount x i - 1 := rfl

theorem rank_lt {N : ℕ} (x : Fin N → ℝ) (i j : Fin N)
    (h : x i < x j ∨ (x i = x j ∧ i < j)) : rank x i < rank x j := by
  rw [Fin.lt_iff_val_lt_val, rank_val, rank_val]
  have h1 := rc_lt x i j h
  have h2 := (rankCount_mem x i).1
  omega

theorem rank_inj {N : ℕ} (x : Fin N → ℝ) : Function.Injective (rank x) := by
  intro i j hij
  by_contra hne
  rcases lt_trichotomy (x i) (x j) with h | h | h
  · exact absurd hij (ne_of_lt (rank_lt x i j (Or.inl h)))
  · rcases lt_or_gt_of_ne hne with h' | h'
    · exact absurd hij (ne_of_lt (rank_lt x i j (Or.inr ⟨h, h'⟩)))
    · exact absurd hij.symm (ne_of_lt (rank_lt x j i (Or.inr ⟨h.symm, h'⟩)))
  · exact absurd hij.symm (ne_of_lt (rank_lt x j i (Or.inl h)))

/-- With pairwise distinct coordinates, the only order-compatible permutation is the rank. -/
theorem permSet_eq_rank {N : ℕ} (x : Fin N → ℝ) (hx : Function.Injective x)
    (π : Equiv.Perm (Fin N)) (hπ : π ∈ permSet x) : ∀ i, π i = rank x i := by
  have hinj := rank_inj x
  let r : Fin N ≃ Fin N :=
    Equiv.ofBijective (rank x) ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hr : ∀ i, r i = rank x i := fun _ => rfl
  -- `rank x i < rank x j` forces `x i < x j` when coordinates are distinct
  have hrx : ∀ i j, rank x i < rank x j → x i < x j := by
    intro i j hij
    rcases lt_trichotomy (x i) (x j) with h | h | h
    · exact h
    · exact absurd (hx h ▸ hij) (lt_irrefl _)
    · exact absurd (rank_lt x j i (Or.inl h)) (not_lt.mpr hij.le)
  have hmono : StrictMono (fun k => π (r.symm k)) := by
    intro k l hkl
    apply hπ
    apply hrx
    rw [← hr, ← hr, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hkl
  intro i
  have := hmono.apply_eq (x := r i)
  simp only [Equiv.symm_apply_apply] at this
  rw [this, hr]

theorem driftSet_eq_rankDrift {N : ℕ} (b x v : Fin N → ℝ) (hx : Function.Injective x)
    (hv : v ∈ driftSet b x) : v = rankDrift b x := by
  have hsub : ((fun π : Equiv.Perm (Fin N) => b ∘ π) '' permSet x) ⊆ {rankDrift b x} := by
    rintro _ ⟨π, hπ, rfl⟩
    simp only [Set.mem_singleton_iff]
    funext i
    simp only [Function.comp, rankDrift, permSet_eq_rank x hx π hπ i]
  have := convexHull_mono (𝕜 := ℝ) hsub hv
  rwa [convexHull_singleton, Set.mem_singleton_iff] at this

end Aux_RankBasedSDI_eq_5_15

open RankBasedSDI.LoadBalancing Aux_RankBasedSDI_eq_5_15 in
theorem solution {N : ℕ} (b m σ : Fin N → ℝ) (hσ : ∀ i, 0 < σ i)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X L B β : Ω → ℝ → Fin N → ℝ) (h : IsWeakSolutionSDIR b m σ P F X L B β) :
    (∀ᵐ ω ∂P, ∀ i j : Fin N, i ≠ j → ∀ t : ℝ, 0 ≤ t →
      volume {u : ℝ | u ∈ Set.Icc 0 t ∧ X ω u i = X ω u j} = 0) ∧
    IsWeakSolutionSDER b m σ P F X L B := by
  have hnull := eq_5_15_collision_null b m σ hσ P F X L B β h
  refine ⟨hnull, ?_⟩
  -- a.s., for a.e. `u ≥ 0` the coordinates of `X(u)` are pairwise distinct
  have hdist : ∀ᵐ ω ∂P, ∀ᵐ u ∂volume, u ∈ Set.Ici (0 : ℝ) → Function.Injective (X ω u) := by
    filter_upwards [hnull] with ω hω
    rw [ae_iff]
    have hsub : {u : ℝ | ¬ (u ∈ Set.Ici (0 : ℝ) → Function.Injective (X ω u))} ⊆
        ⋃ (n : ℕ) (i : Fin N) (j : Fin N) (_ : i ≠ j),
          {u : ℝ | u ∈ Set.Icc 0 (n : ℝ) ∧ X ω u i = X ω u j} := by
      intro u hu
      simp only [Set.mem_setOf_eq, Classical.not_imp, Function.Injective] at hu
      obtain ⟨hu0, hninj⟩ := hu
      push_neg at hninj
      obtain ⟨i, j, hij, hne⟩ := hninj
      obtain ⟨n, hn⟩ := exists_nat_ge u
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨n, i, j, hne, ⟨hu0, hn⟩, hij⟩
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun n => measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun hij => hω i j hij n (Nat.cast_nonneg n)
  have hβ : ∀ᵐ ω ∂P, ∀ᵐ u ∂volume, u ∈ Set.Ici (0 : ℝ) → β ω u = rankDrift b (X ω u) := by
    filter_upwards [hdist, h.inclusion] with ω hω1 hω2
    rw [ae_restrict_iff' measurableSet_Ici] at hω2
    filter_upwards [hω1, hω2] with u hu1 hu2 hu
    exact driftSet_eq_rankDrift b (X ω u) (β ω u) (hu1 hu) (hu2 hu)
  exact
    { isProbability := h.isProbability
      usual := h.usual
      brownian := h.brownian
      adapted_X := h.adapted_X
      adapted_L := h.adapted_L
      continuous_X := h.continuous_X
      nonneg_X := h.nonneg_X
      regulator_L := h.regulator_L
      equation := by
        filter_upwards [h.equation, hβ] with ω hω hωβ
        intro t ht i
        rw [hω t ht i]
        congr 2
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hωβ] with u hu hmem
        rw [Set.uIoc_of_le ht] at hmem
        rw [hu (le_of_lt hmem.1)]
      complementary := h.complementary }
