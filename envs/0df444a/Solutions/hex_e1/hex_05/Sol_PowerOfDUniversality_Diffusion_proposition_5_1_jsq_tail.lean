-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1_jsq_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:15:45.193462+00:00
-- url     : https://prove2.me/submissions/a4efe67b-cc81-4115-aabb-e4cdb9ced60b

import Mathlib
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss
import Theorems.hex_2a.hex_12.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_jsq_coupled
import Theorems.hex_a4.hex_e3.Thm_PowerOfDUniversality_Diffusion_diffusionProcessRule_regular

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.JsqTailD

open PowerOfDUniversality.Diffusion

/-- The ℓ¹ mass above level `k`, as the distance to the truncation. -/
noncomputable def tail (k : ℕ) (x : ℕ → ℝ) : ℝ≥0∞ :=
  PowerOfDUniversality.Fluid.l1dist x (fun i => if i ≤ k then x i else 0)

lemma l1dist_comm (x y : ℕ → ℝ) :
    PowerOfDUniversality.Fluid.l1dist x y = PowerOfDUniversality.Fluid.l1dist y x := by
  unfold PowerOfDUniversality.Fluid.l1dist
  congr 1; funext i; rw [abs_sub_comm]

lemma tail_le (k : ℕ) (x y : ℕ → ℝ) :
    tail k x ≤ tail k y + PowerOfDUniversality.Fluid.l1dist x y := by
  unfold tail PowerOfDUniversality.Fluid.l1dist
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only
  split_ifs
  · simp
  · simp only [sub_zero]
    have := abs_sub_abs_le_abs_sub (x i) (y i)
    linarith

lemma tail_eq_zero (k : ℕ) (y : ℕ → ℝ) (hy : ∀ i, k + 1 ≤ i → y i = 0) : tail k y = 0 := by
  unfold tail PowerOfDUniversality.Fluid.l1dist
  refine ENNReal.tsum_eq_zero.mpr fun i => ?_
  dsimp only
  split_ifs with h
  · simp
  · rw [hy i (by omega)]; simp

/-- The countable supremum of the tail over rational times in `[0, t]` and the time `t`. -/
noncomputable def F (k : ℕ) (t : ℝ) (x : ℝ≥0 → ℕ → ℝ) : ℝ≥0∞ :=
  (⨆ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t then tail k (x (q : ℝ).toNNReal) else 0) ⊔
    tail k (x t.toNNReal)

lemma measurable_tail_eval (k : ℕ) (q : ℝ≥0) :
    Measurable (fun x : ℝ≥0 → ℕ → ℝ => tail k (x q)) := by
  unfold tail PowerOfDUniversality.Fluid.l1dist
  refine Measurable.tsum fun i => ?_
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.abs
  have hi : Measurable (fun x : ℝ≥0 → ℕ → ℝ => x q i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply q)
  dsimp only
  split_ifs
  · exact hi.sub hi
  · exact hi.sub measurable_const

lemma measurable_F (k : ℕ) (t : ℝ) : Measurable (F k t) := by
  unfold F
  refine Measurable.sup (Measurable.iSup fun q => ?_) (measurable_tail_eval k _)
  split_ifs
  · exact measurable_tail_eval k _
  · exact measurable_const

/-- For a right-continuous ℓ¹ path, the supremum over `[0, t]` is the countable one. -/
lemma sup_le_F (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : ℝ → ℕ → ℝ)
    (hx : ∀ s : ℝ, 0 ≤ s → Tendsto (fun s' => l1Dist (x s') (x s)) (𝓝[≥] s) (𝓝 0)) :
    ⨆ s ∈ Set.Icc 0 t, tail k (x s) ≤ F k t (fun q : ℝ≥0 => x q) := by
  refine iSup₂_le fun s hs => ?_
  rcases eq_or_lt_of_le hs.2 with hst | hst
  · subst hst
    refine le_trans ?_ le_sup_right
    show tail k (x s) ≤ tail k (x (s.toNNReal : ℝ))
    rw [Real.coe_toNNReal _ ht]
  · refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    have hev : ∀ᶠ s' in 𝓝[≥] s, l1Dist (x s') (x s) < η :=
      (hx s hs.1) (Iio_mem_nhds (by exact_mod_cast hη))
    have hev' : {s' | l1Dist (x s') (x s) < η} ∩ Set.Iio t ∈ 𝓝[>] s :=
      Filter.inter_mem (nhdsWithin_mono _ Set.Ioi_subset_Ici_self hev)
        (nhdsWithin_le_nhds (Iio_mem_nhds hst))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev'
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < u from hu)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hs.1.trans hq1.le
    have hmem := hsub ⟨hq1, hq2⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio] at hmem
    have hqq : x (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = x q := by
      rw [Real.coe_toNNReal _ (by exact_mod_cast hq0)]
    calc tail k (x s) ≤ tail k (x q) + PowerOfDUniversality.Fluid.l1dist (x s) (x q) :=
          tail_le k _ _
      _ ≤ F k t (fun q : ℝ≥0 => x q) + η := by
        gcongr
        · refine le_trans ?_ le_sup_left
          refine le_trans ?_ (le_iSup _ q)
          rw [if_pos ⟨by exact_mod_cast hq0, hmem.2.le⟩]
          show tail k (x q) ≤ tail k (x (((q : ℝ).toNNReal : ℝ≥0) : ℝ))
          rw [hqq]
        · rw [l1dist_comm]; exact hmem.1.le

lemma l1_le_sup (x y : ℝ → ℕ → ℝ) (t r : ℝ) (h0 : 0 ≤ r) (hr : r ≤ t) :
    PowerOfDUniversality.Fluid.l1dist (x r) (y r) ≤ PowerOfDUniversality.Fluid.supDistL1 x y t :=
  le_iSup₂ (f := fun s (_ : s ∈ Set.Icc 0 t) => PowerOfDUniversality.Fluid.l1dist (x s) (y s))
    r ⟨h0, hr⟩

lemma F_le_sup (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : ℝ → ℕ → ℝ)
    (hy : (∀ q : ℚ, 0 ≤ (q : ℝ) → ∀ i, k + 1 ≤ i → y (((q : ℝ).toNNReal : ℝ≥0) : ℝ) i = 0) ∧
      (∀ i, k + 1 ≤ i → y ((t.toNNReal : ℝ≥0) : ℝ) i = 0)) :
    F k t (fun s : ℝ≥0 => x s) ≤ PowerOfDUniversality.Fluid.supDistL1 x y t := by
  have key : ∀ r : ℝ≥0, (r : ℝ) ≤ t → (∀ i, k + 1 ≤ i → y r i = 0) →
      tail k (x r) ≤ PowerOfDUniversality.Fluid.supDistL1 x y t := by
    intro r hr hyr
    calc tail k (x r) ≤ tail k (y r) + PowerOfDUniversality.Fluid.l1dist (x r) (y r) :=
          tail_le k _ _
      _ = PowerOfDUniversality.Fluid.l1dist (x r) (y r) := by rw [tail_eq_zero k _ hyr, zero_add]
      _ ≤ _ := l1_le_sup x y t r r.2 hr
  unfold F
  refine sup_le (iSup_le fun q => ?_) (key _ (by rw [Real.coe_toNNReal _ ht]) hy.2)
  split_ifs with hq
  · exact key _ (by rw [Real.coe_toNNReal _ hq.1]; exact hq.2) (hy.1 q hq.1)
  · exact bot_le

theorem jsqtail (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) :
    CloseInProb P
      (fun N ω => diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω))
      (fun N ω s i => if i ≤ k then
        diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω) s i else 0) := by
  obtain ⟨M', hseq', heq⟩ :=
    proposition_5_1_jsq_coupled β b k ν (fun N => N) d lam P Q₀ E M hseq
  obtain ⟨Ω', _, P', W, ξ, Qlim, U, hlim, Ω'', _, P'', Y, Ylim, hP'', hYid, hYlimid, hYc, hconv⟩ :=
    hJSQ (fun N => N) lam Ω P Q₀ E M' hseq'
  intro t ht ε hε
  -- the limit has no mass above level `k`, at each fixed time
  have hzero1 : ∀ (r : ℝ≥0) (i : ℕ), k + 1 ≤ i → ∀ᵐ ω ∂P'', Ylim ω r i = 0 := by
    intro r i hi
    have hS : MeasurableSet {x : ℝ≥0 → ℕ → ℝ | x r i ≠ 0} :=
      (measurableSet_singleton (0 : ℝ)).compl.preimage
        ((measurable_pi_apply i).comp (measurable_pi_apply r))
    have e := hYlimid.measure_mem_eq hS
    have hQ : P' ((fun ω (s : ℝ≥0) => Qlim ω s) ⁻¹' {x | x r i ≠ 0}) = 0 := by
      have hae : ∀ᵐ ω ∂P', Qlim ω r i = 0 := by
        filter_upwards [hlim.2.2.2.2.2] with ω hω
        exact (hω.1 r r.2).2 i hi
      exact ae_iff.mp hae
    rw [hQ] at e
    rw [ae_iff]
    exact e
  have hzero : ∀ᵐ ω ∂P'',
      (∀ q : ℚ, 0 ≤ (q : ℝ) → ∀ i, k + 1 ≤ i → Ylim ω (((q : ℝ).toNNReal : ℝ≥0) : ℝ) i = 0) ∧
      (∀ i, k + 1 ≤ i → Ylim ω ((t.toNNReal : ℝ≥0) : ℝ) i = 0) := by
    have h1 : ∀ᵐ ω ∂P'', ∀ q : ℚ, ∀ i : ℕ, k + 1 ≤ i →
        Ylim ω (((q : ℝ).toNNReal : ℝ≥0) : ℝ) i = 0 := by
      rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro i
      by_cases hi : k + 1 ≤ i
      · filter_upwards [hzero1 _ i hi] with ω hω; exact fun _ => hω
      · exact Eventually.of_forall fun _ h => absurd h hi
    have h2 : ∀ᵐ ω ∂P'', ∀ i : ℕ, k + 1 ≤ i → Ylim ω ((t.toNNReal : ℝ≥0) : ℝ) i = 0 := by
      rw [ae_all_iff]; intro i
      by_cases hi : k + 1 ≤ i
      · filter_upwards [hzero1 _ i hi] with ω hω; exact fun _ => hω
      · exact Eventually.of_forall fun _ h => absurd h hi
    filter_upwards [h1, h2] with ω h1 h2
    exact ⟨fun q _ i hi => h1 q i hi, h2⟩
  set G : ℕ → Ω'' → ℝ≥0∞ := fun n ω => F k t (fun s : ℝ≥0 => Y n ω s) with hG
  have hGlim : ∀ᵐ ω ∂P'', Tendsto (fun n => G n ω) atTop (𝓝 0) := by
    filter_upwards [hzero, hconv] with ω hz hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc t ht)
      (fun n => bot_le) (fun n => F_le_sup k t ht (Y n ω) (Ylim ω) hz)
  -- a common threshold
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp ((hYid.and hseq.system).and heq)
  set f : ℕ → Ω'' → ℝ := fun m ω => (min (G (m + N0) ω) 1).toReal with hf
  have hfm : ∀ m, AEStronglyMeasurable (f m) P'' := by
    intro m
    have hY := ((hN0 (m + N0) (by omega)).1.1).aemeasurable_fst
    have : AEMeasurable (fun ω => G (m + N0) ω) P'' := (measurable_F k t).comp_aemeasurable hY
    exact ((this.min aemeasurable_const).ennreal_toReal).aestronglyMeasurable
  have hflim : ∀ᵐ ω ∂P'', Tendsto (fun m => f m ω) atTop (𝓝 0) := by
    filter_upwards [hGlim] with ω hω
    have h1 : Tendsto (fun m => G (m + N0) ω) atTop (𝓝 0) :=
      hω.comp (tendsto_add_atTop_nat N0)
    have h2 : Tendsto (fun m => min (G (m + N0) ω) 1) atTop (𝓝 (min 0 1)) :=
      h1.min tendsto_const_nhds
    rw [min_eq_left (zero_le_one)] at h2
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    rw [ENNReal.toReal_zero] at this
    exact this
  have hTIM := tendstoInMeasure_of_tendsto_ae hfm hflim
  set ε₁ : ℝ := min ε 1
  have hε₁ : 0 < ε₁ := lt_min hε one_pos
  have hmeas := hTIM (ENNReal.ofReal ε₁) (ENNReal.ofReal_pos.mpr hε₁)
  rw [← tendsto_add_atTop_iff_nat N0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmeas
    (fun _ => bot_le) (fun m => ?_)
  obtain ⟨⟨hid, hsys⟩, hpath⟩ := hN0 (m + N0) (by omega)
  have hreg := (diffusionProcessRule_regular (P (m + N0)) (m + N0) (d (m + N0)) (lam (m + N0)) b
    (Q₀ (m + N0)) (E (m + N0)) (M (m + N0)) hsys jsqPosition).2
  set Z := fun ω (s : ℝ≥0) => diffusionProcess b (m + N0) (Q₀ (m + N0) ω) (E (m + N0) ω)
    (M' (m + N0) ω) s
  set Bad := {ω | ¬ IsCadlagL1 (diffusionProcessRule b (m + N0) jsqPosition (Q₀ (m + N0) ω)
    (E (m + N0) ω) (M (m + N0) ω))}
  have hBad : P (m + N0) Bad = 0 := ae_iff.mp hreg
  have hsub : {ω | ENNReal.ofReal ε ≤ PowerOfDUniversality.Fluid.supDistL1
      (diffusionProcessRule b (m + N0) jsqPosition (Q₀ (m + N0) ω) (E (m + N0) ω) (M (m + N0) ω))
      (fun s i => if i ≤ k then diffusionProcessRule b (m + N0) jsqPosition (Q₀ (m + N0) ω)
        (E (m + N0) ω) (M (m + N0) ω) s i else 0) t} ⊆
      Bad ∪ Z ⁻¹' {x | ENNReal.ofReal ε ≤ F k t x} := by
    intro ω hω
    by_cases hc : IsCadlagL1 (diffusionProcessRule b (m + N0) jsqPosition (Q₀ (m + N0) ω)
      (E (m + N0) ω) (M (m + N0) ω))
    · right
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
      refine hω.trans ?_
      have h1 := sup_le_F k t ht _ hc.2.1
      have hZ : (fun s : ℝ≥0 => diffusionProcessRule b (m + N0) jsqPosition (Q₀ (m + N0) ω)
          (E (m + N0) ω) (M (m + N0) ω) s) = Z ω := by
        funext s; exact (hpath ω s).symm
      rw [hZ] at h1
      exact h1
    · left; exact hc
  have hYeq := hid.measure_mem_eq (s := {x | ENNReal.ofReal ε ≤ F k t x})
    (measurable_F k t (measurableSet_Ici (a := ENNReal.ofReal ε)))
  beta_reduce
  calc P (m + N0) {ω | ENNReal.ofReal ε ≤ PowerOfDUniversality.Fluid.supDistL1
        (diffusionProcessRule b (m + N0) jsqPosition (Q₀ (m + N0) ω) (E (m + N0) ω) (M (m + N0) ω))
        (fun s i => if i ≤ k then diffusionProcessRule b (m + N0) jsqPosition (Q₀ (m + N0) ω)
          (E (m + N0) ω) (M (m + N0) ω) s i else 0) t}
      ≤ P (m + N0) (Bad ∪ Z ⁻¹' {x | ENNReal.ofReal ε ≤ F k t x}) := measure_mono hsub
    _ ≤ P (m + N0) Bad + P (m + N0) (Z ⁻¹' {x | ENNReal.ofReal ε ≤ F k t x}) :=
        measure_union_le _ _
    _ = P'' ((fun ω (s : ℝ≥0) => Y (m + N0) ω s) ⁻¹' {x | ENNReal.ofReal ε ≤ F k t x}) := by
        rw [hBad, zero_add, hYeq]
    _ ≤ P'' {ω | ENNReal.ofReal ε₁ ≤ edist (f m ω) 0} := by
        apply measure_mono
        intro ω hω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
        rw [edist_dist, Real.dist_eq, sub_zero]
        apply ENNReal.ofReal_le_ofReal
        have hG' : ENNReal.ofReal ε₁ ≤ min (G (m + N0) ω) 1 := by
          refine le_min (le_trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hω) ?_
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
        have hfin : min (G (m + N0) ω) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
        have := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hG'
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact this

end PowerOfDUniversality.Diffusion.JsqTailD

open PowerOfDUniversality.Diffusion in
theorem solution (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) :
    CloseInProb P
      (fun N ω => diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω))
      (fun N ω s i => if i ≤ k then
        diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω) s i else 0) :=
  PowerOfDUniversality.Diffusion.JsqTailD.jsqtail β hβ b hb k hk ν hJSQ d lam P Q₀ E M hseq
