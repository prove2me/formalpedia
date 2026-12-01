-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.proposition_3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:32:12.19147+00:00
-- url     : https://prove2.me/submissions/db5f6935-3b23-4888-866d-ce4e4b152a27
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Theorems.hex_36.hex_25.Thm_RankBasedSDI_LoadBalancing_eq_3_2
import Theorems.hex_d5.hex_29.Thm_RankBasedSDI_LoadBalancing_proposition_3_1_comparison
import Theorems.hex_c5.hex_7e.Thm_RankBasedSDI_LoadBalancing_eq_5_15_collision_null
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_prop31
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


/-- Every element of a drift set is bounded by `‖b‖` in the sup norm. -/
theorem norm_le_of_mem_driftSet {N : ℕ} (b x v : Fin N → ℝ) (hv : v ∈ driftSet b x) :
    ‖v‖ ≤ ‖b‖ := by
  have hsub : ((fun π : Equiv.Perm (Fin N) => b ∘ π) '' permSet x) ⊆ Metric.closedBall 0 ‖b‖ := by
    rintro _ ⟨π, _, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 fun i => ?_
    exact norm_le_pi_norm b (π i)
  have := convexHull_min hsub (convex_closedBall 0 ‖b‖) hv
  rwa [mem_closedBall_zero_iff] at this

/-- A progressively measurable drift with values a.e. in the drift sets is locally integrable. -/
theorem drift_integrable {N : ℕ} (b : Fin N → ℝ) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (X β : Ω → ℝ → Fin N → ℝ)
    (hprog : IsProgressive F (fun (t : ℝ≥0) ω => β ω t)) (ω : Ω)
    (hinc : ∀ᵐ s ∂(volume.restrict (Set.Ici (0 : ℝ))), β ω s ∈ driftSet b (X ω s)) :
    ∀ i, ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun s => β ω s i) (Set.Icc 0 t) := by
  intro i t ht
  set T : ℝ≥0 := t.toNNReal with hT
  let c : ℝ → Set.Iic T := fun s => ⟨min s.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩
  have hc : Measurable c :=
    ((continuous_real_toNNReal.min continuous_const).measurable).subtype_mk
  have hm : @Measurable (Set.Iic T) (Set.Iic T × Ω) _ (Subtype.instMeasurableSpace.prod (F T))
      (fun u => (u, ω)) := measurable_id.prodMk measurable_const
  have h1 : Measurable (fun u : Set.Iic T => β ω ((u : ℝ≥0) : ℝ)) := (hprog T).comp hm
  set g : ℝ → ℝ := fun s => β ω ((c s : ℝ≥0) : ℝ) i with hg
  have hgm : Measurable g := (measurable_pi_apply i).comp (h1.comp hc)
  have hfg : Set.EqOn g (fun s => β ω s i) (Set.Icc 0 t) := by
    intro s hs
    simp only [hg, c]
    congr 2
    have h1 : s.toNNReal ≤ T := Real.toNNReal_le_toNNReal hs.2
    rw [min_eq_left h1, Real.coe_toNNReal _ hs.1]
  have hbd : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), ‖g s‖ ≤ ‖b‖ := by
    have h2 : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)), β ω s ∈ driftSet b (X ω s) :=
      ae_restrict_of_ae_restrict_of_subset Set.Icc_subset_Ici_self hinc
    filter_upwards [h2, ae_restrict_mem measurableSet_Icc] with s hs hsI
    rw [hfg hsI]
    exact (norm_le_pi_norm (β ω s) i).trans (norm_le_of_mem_driftSet b _ _ hs)
  have hgi : IntegrableOn g (Set.Icc 0 t) :=
    Measure.integrableOn_of_bounded (measure_Icc_lt_top).ne hgm.aestronglyMeasurable hbd
  exact hgi.congr_fun hfg measurableSet_Icc

theorem zero_C0Up : IsC0Up (fun _ : ℝ => (0 : ℝ)) :=
  ⟨continuousOn_const, fun _ _ _ _ _ => le_rfl, rfl⟩

theorem zero_complementary (x : ℝ → ℝ) : StieltjesComplementary x (fun _ => 0) := by
  refine ⟨StieltjesFunction.const ℝ 0, fun t => ?_, ?_⟩
  · simp [StieltjesFunction.const]
  · rw [StieltjesFunction.measure_const]; simp

/-- The comparison argument without reflection, obtained from the reflected one by freezing the
paths after time `t` and shifting them into the positive orthant. -/
theorem cmp_noreflect {N : ℕ} (X Y β γ : ℝ → Fin N → ℝ)
    (hX : ∀ i, ContinuousOn (fun t => X t i) (Set.Ici 0))
    (hY : ∀ i, ContinuousOn (fun t => Y t i) (Set.Ici 0))
    (hβ : ∀ i, ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun s => β s i) (Set.Icc 0 t))
    (hγ : ∀ i, ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun s => γ s i) (Set.Icc 0 t))
    (heq : ∀ t : ℝ, 0 ≤ t → ∀ i, X t i - Y t i =
      (∫ s in (0 : ℝ)..t, β s i) - (∫ s in (0 : ℝ)..t, γ s i))
    (hmono : ∀ᵐ s ∂(volume.restrict (Set.Ici (0 : ℝ))),
      ∑ i, (X s i - Y s i) * (β s i - γ s i) ≤ 0) :
    ∀ t : ℝ, 0 ≤ t → X t = Y t := by
  intro t ht
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_pi.2 hX).mono (Set.Icc_subset_Ici_self : Set.Icc (0:ℝ) t ⊆ Set.Ici 0))
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_pi.2 hY).mono (Set.Icc_subset_Ici_self : Set.Icc (0:ℝ) t ⊆ Set.Ici 0))
  set C := |C1| + |C2| with hC
  have hmin : ∀ s : ℝ, 0 ≤ s → min s t ∈ Set.Icc 0 t := fun s hs => ⟨le_min hs ht, min_le_right _ _⟩
  have hXb : ∀ s : ℝ, 0 ≤ s → ∀ i, 0 ≤ X (min s t) i + C := by
    intro s hs i
    have := (norm_le_pi_norm (X (min s t)) i).trans (hC1 _ (hmin s hs))
    rw [Real.norm_eq_abs] at this
    have := neg_abs_le (X (min s t) i)
    linarith [le_abs_self C1, abs_nonneg C2]
  have hYb : ∀ s : ℝ, 0 ≤ s → ∀ i, 0 ≤ Y (min s t) i + C := by
    intro s hs i
    have := (norm_le_pi_norm (Y (min s t)) i).trans (hC2 _ (hmin s hs))
    rw [Real.norm_eq_abs] at this
    have := neg_abs_le (Y (min s t) i)
    linarith [le_abs_self C2, abs_nonneg C1]
  have hcm : ∀ (Z : ℝ → Fin N → ℝ), (∀ i, ContinuousOn (fun t => Z t i) (Set.Ici 0)) →
      ∀ i, ContinuousOn (fun s => Z (min s t) i + C) (Set.Ici 0) := by
    intro Z hZ i
    refine ContinuousOn.add ?_ continuousOn_const
    refine (hZ i).comp (continuous_id.min continuous_const).continuousOn ?_
    intro s hs
    exact (hmin s hs).1
  have hind : ∀ (f : ℝ → ℝ) (s : ℝ), 0 ≤ s →
      ∫ u in (0 : ℝ)..s, (Set.Iic t).indicator f u = ∫ u in (0 : ℝ)..(min s t), f u := by
    intro f s hs
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst]
      refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall fun u hu => ?_
      rw [Set.uIoc_of_le hs] at hu
      exact Set.indicator_of_mem (Set.mem_Iic.2 (hu.2.trans hst)) f
    · rw [min_eq_right hts]
      exact intervalIntegral.integral_indicator ⟨ht, hts⟩
  have key := proposition_3_1_comparison
    (fun s i => X (min s t) i + C) (fun s i => Y (min s t) i + C) (fun _ _ => 0) (fun _ _ => 0)
    (fun s i => (Set.Iic t).indicator (fun u => β u i) s)
    (fun s i => (Set.Iic t).indicator (fun u => γ u i) s)
    (hcm X hX) (hcm Y hY) hXb hYb (fun _ => zero_C0Up) (fun _ => zero_C0Up)
    (fun i => zero_complementary _) (fun i => zero_complementary _)
    (fun i T hT => (hβ i T hT).indicator measurableSet_Iic)
    (fun i T hT => (hγ i T hT).indicator measurableSet_Iic)
    (by
      intro s hs i
      rw [hind _ s hs, hind _ s hs]
      have := heq (min s t) (hmin s hs).1 i
      linarith)
    (by
      filter_upwards [hmono, ae_restrict_mem measurableSet_Ici] with s hs hs0
      rcases le_or_gt s t with hst | hts
      · simp only [Set.indicator_of_mem (Set.mem_Iic.2 hst), min_eq_left hst]
        calc ∑ i, (X s i + C - (Y s i + C)) * (β s i - γ s i)
            = ∑ i, (X s i - Y s i) * (β s i - γ s i) := by
              refine Finset.sum_congr rfl fun i _ => ?_; ring
          _ ≤ 0 := hs
      · have hn : s ∉ Set.Iic t := fun h => absurd (Set.mem_Iic.1 h) (not_le.2 hts)
        simp [Set.indicator_of_notMem hn])
    t ht
  funext i
  have := congrFun key i
  simp only [min_self] at this
  linarith

end Aux_RankBasedSDI_prop31

open RankBasedSDI.LoadBalancing Aux_RankBasedSDI_prop31 in
theorem solution {N : ℕ} (b m σ : Fin N → ℝ) (hb : Antitone b)
    (hσ : ∀ i, 0 < σ i) :
    PathwiseUniqueSDIR b m σ ∧ PathwiseUniqueSDI b m σ := by
  constructor
  · intro Ω mΩ P F B X L β X' L' β' h1 h2 h0
    have hX : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → X ω t = X' ω t := by
      filter_upwards [h1.equation, h2.equation, h1.inclusion, h2.inclusion, h1.complementary,
        h2.complementary, h0] with ω e1 e2 i1 i2 c1 c2 hω0
      refine proposition_3_1_comparison (X ω) (X' ω) (L ω) (L' ω) (β ω) (β' ω)
        (h1.continuous_X ω) (h2.continuous_X ω) (h1.nonneg_X ω) (h2.nonneg_X ω)
        (h1.regulator_L ω) (h2.regulator_L ω) c1 c2
        (drift_integrable b F X β h1.progressive_β ω i1)
        (drift_integrable b F X' β' h2.progressive_β ω i2) ?_ ?_
      · intro t ht i
        have a1 := e1 t ht i
        have a2 := e2 t ht i
        have a0 := congrFun hω0 i
        linarith
      · filter_upwards [i1, i2] with s hs1 hs2
        exact eq_3_2 b hb _ _ _ _ hs1 hs2
    refine ⟨hX, ?_⟩
    have hdist := eq_5_15_collision_null b m σ hσ P F X L B β h1
    filter_upwards [hX, hdist, h1.equation, h2.equation, h1.inclusion, h2.inclusion, h0]
      with ω hXω hd e1 e2 i1 i2 hω0
    -- a.e. distinct coordinates
    have hinj : ∀ᵐ u ∂volume, u ∈ Set.Ici (0 : ℝ) → Function.Injective (X ω u) := by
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
      refine measure_iUnion_null fun n => measure_iUnion_null fun i => measure_iUnion_null
        fun j => measure_iUnion_null fun hij => hd i j hij n (Nat.cast_nonneg n)
    rw [ae_restrict_iff' measurableSet_Ici] at i1 i2
    have hββ : ∀ᵐ u ∂volume, u ∈ Set.Ici (0 : ℝ) → β ω u = β' ω u := by
      filter_upwards [hinj, i1, i2] with u hu hu1 hu2 hu0
      rw [driftSet_eq_rankDrift b (X ω u) (β ω u) (hu hu0) (hu1 hu0)]
      have h2' := hu2 hu0
      rw [← hXω u hu0] at h2'
      rw [driftSet_eq_rankDrift b (X ω u) (β' ω u) (hu hu0) h2']
    intro t ht
    funext i
    have a1 := e1 t ht i
    have a2 := e2 t ht i
    have a0 := congrFun hω0 i
    have ax := congrFun (hXω t ht) i
    have hint : ∫ s in (0 : ℝ)..t, β ω s i = ∫ s in (0 : ℝ)..t, β' ω s i := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hββ] with u hu hmem
      rw [Set.uIoc_of_le ht] at hmem
      rw [hu (le_of_lt hmem.1)]
    linarith
  · intro Ω mΩ P F B X β X' β' h1 h2 h0
    filter_upwards [h1.equation, h2.equation, h1.inclusion, h2.inclusion, h0]
      with ω e1 e2 i1 i2 hω0
    refine cmp_noreflect (X ω) (X' ω) (β ω) (β' ω) (h1.continuous_X ω) (h2.continuous_X ω)
      (drift_integrable b F X β h1.progressive_β ω i1)
      (drift_integrable b F X' β' h2.progressive_β ω i2) ?_ ?_
    · intro t ht i
      have a1 := e1 t ht i
      have a2 := e2 t ht i
      have a0 := congrFun hω0 i
      linarith
    · filter_upwards [i1, i2] with s hs1 hs2
      exact eq_3_2 b hb _ _ _ _ hs1 hs2
