-- Prove2me | solution 1 for EthierKurtz.boundaryDiffusionGraph_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:47:02.761689+00:00
-- url     : https://prove2.me/submissions/e9470e25-5db6-403d-93af-cbdd06b017a4

import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph


open Filter MeasureTheory Set
open scoped Topology ENNReal Interval

namespace EKAux

open EthierKurtz

/-- the open real interior -/
def JJ (r₀ r₁ : EReal) : Set ℝ := {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁}

/-- one-sided endpoint filter -/
noncomputable def FF (r₀ r₁ e : EReal) : Filter ℝ :=
  Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] e)

instance FF_countablyGenerated (r₀ r₁ e : EReal) : (FF r₀ r₁ e).IsCountablyGenerated := by
  unfold FF; infer_instance

lemma isOpen_JJ (r₀ r₁ : EReal) : IsOpen (JJ r₀ r₁) :=
  (isOpen_Ioo (a := r₀) (b := r₁)).preimage continuous_coe_real_ereal

lemma JJ_mem_FF (r₀ r₁ e : EReal) : JJ r₀ r₁ ∈ FF r₀ r₁ e :=
  Filter.preimage_mem_comap self_mem_nhdsWithin

lemma uIcc_subset_JJ {r₀ r₁ : EReal} {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁) :
    Set.uIcc x y ⊆ JJ r₀ r₁ := by
  intro z hz
  rcases Set.mem_uIcc.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨lt_of_lt_of_le hx.1 (EReal.coe_le_coe_iff.2 h1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.2 h2) hy.2⟩
  · exact ⟨lt_of_lt_of_le hy.1 (EReal.coe_le_coe_iff.2 h1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.2 h2) hx.2⟩

lemma Icc_subset_JJ {r₀ r₁ : EReal} {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁) :
    Set.Icc x y ⊆ JJ r₀ r₁ :=
  Set.Icc_subset_uIcc.trans (uIcc_subset_JJ hx hy)

lemma mem_JJ_of_between {r₀ r₁ : EReal} {x y z : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁)
    (h1 : x ≤ z) (h2 : z ≤ y) : z ∈ JJ r₀ r₁ := Icc_subset_JJ hx hy ⟨h1, h2⟩

lemma JJ_mem_nhds {r₀ r₁ : EReal} {x : ℝ} (hx : x ∈ JJ r₀ r₁) : JJ r₀ r₁ ∈ 𝓝 x :=
  (isOpen_JJ r₀ r₁).mem_nhds hx

lemma mem_Icc_of_JJ {r₀ r₁ : EReal} {x : ℝ} (hx : x ∈ JJ r₀ r₁) :
    (x : EReal) ∈ Set.Icc r₀ r₁ := ⟨hx.1.le, hx.2.le⟩

lemma R_apply_of_mem {r₀ r₁ : EReal} (f : C(Set.Icc r₀ r₁, ℝ)) {x : ℝ}
    (hx : (x : EReal) ∈ Set.Icc r₀ r₁) :
    intervalRealRestriction f x = f ⟨x, hx⟩ := by
  unfold intervalRealRestriction; rw [dif_pos hx]

lemma R_add {r₀ r₁ : EReal} (f g : C(Set.Icc r₀ r₁, ℝ)) :
    intervalRealRestriction (f + g) = intervalRealRestriction f + intervalRealRestriction g := by
  funext x; simp only [intervalRealRestriction, Pi.add_apply]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h, dif_neg h]; simp

lemma R_sub {r₀ r₁ : EReal} (f g : C(Set.Icc r₀ r₁, ℝ)) :
    intervalRealRestriction (f - g) = intervalRealRestriction f - intervalRealRestriction g := by
  funext x; simp only [intervalRealRestriction, Pi.sub_apply]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h, dif_neg h]; simp

lemma R_smul {r₀ r₁ : EReal} (c : ℝ) (f : C(Set.Icc r₀ r₁, ℝ)) :
    intervalRealRestriction (c • f) = c • intervalRealRestriction f := by
  funext x; simp only [intervalRealRestriction, Pi.smul_apply]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]; simp

lemma R_zero {r₀ r₁ : EReal} :
    intervalRealRestriction (0 : C(Set.Icc r₀ r₁, ℝ)) = 0 := by
  funext x; simp only [intervalRealRestriction]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]; rfl

/-- Unfolded membership. -/
lemma mem_iff (r₀ r₁ : EReal) (a b : ℝ → ℝ) (r : ℝ) (q : Fin 2 → ℝ)
    (f g : C(Set.Icc r₀ r₁, ℝ)) :
    (f, g) ∈ boundaryDiffusionGraph r₀ r₁ a b r q ↔
      (ContDiffOn ℝ 2 (intervalRealRestriction f) (JJ r₀ r₁) ∧
        (∀ x ∈ JJ r₀ r₁, intervalRealRestriction g x =
          (a x / 2) * deriv (deriv (intervalRealRestriction f)) x +
            b x * deriv (intervalRealRestriction f) x) ∧
        ∀ i : Fin 2,
          ((diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).1 < ∞ →
            (diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).2 = ∞ →
            Tendsto (intervalRealRestriction g) (FF r₀ r₁ (if i = 0 then r₀ else r₁)) (𝓝 0)) ∧
          ((diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).1 < ∞ →
            (diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).2 < ∞ → ∃ L H : ℝ,
            Tendsto (intervalRealRestriction g) (FF r₀ r₁ (if i = 0 then r₀ else r₁)) (𝓝 H) ∧
            Tendsto (fun x => Real.exp (boundaryDriftPrimitive a b r x) *
                deriv (intervalRealRestriction f) x)
              (FF r₀ r₁ (if i = 0 then r₀ else r₁)) (𝓝 L) ∧
            q i * H = (if i = 0 then 1 else -1) * (1 - q i) * L)) := Iff.rfl

/-- The restriction of a continuous function tends to its value at a point along the
one-sided filter. -/
lemma tendsto_R {r₀ r₁ : EReal} (h : C(Set.Icc r₀ r₁, ℝ)) (x : Set.Icc r₀ r₁) :
    Tendsto (intervalRealRestriction h) (FF r₀ r₁ x.1) (𝓝 (h x)) := by
  have hJ : JJ r₀ r₁ ∈ FF r₀ r₁ x.1 := JJ_mem_FF r₀ r₁ x.1
  -- the map y ↦ ⟨y, _⟩ into Icc
  let ι : ℝ → Set.Icc r₀ r₁ := fun y =>
    if hy : (y : EReal) ∈ Set.Icc r₀ r₁ then ⟨y, hy⟩ else x
  have hι : Tendsto ι (FF r₀ r₁ x.1) (𝓝 x) := by
    rw [nhds_subtype, tendsto_comap_iff]
    have h1 : Tendsto (fun y : ℝ => (y : EReal)) (FF r₀ r₁ x.1) (𝓝 x.1) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [hJ] with y hy
    simp only [Function.comp, ι, dif_pos (mem_Icc_of_JJ hy)]
  refine ((h.continuous.tendsto x).comp hι).congr' ?_
  filter_upwards [hJ] with y hy
  simp only [Function.comp, ι, dif_pos (mem_Icc_of_JJ hy)]
  rw [R_apply_of_mem h (mem_Icc_of_JJ hy)]

lemma FF_neBot {r₀ r₁ : EReal} (hends : r₀ < r₁) (x : Set.Icc r₀ r₁) :
    (FF r₀ r₁ x.1).NeBot := by
  have h1 : (𝓝[Set.Ioo r₀ r₁] x.1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hends.ne]
    exact x.2
  refine h1.comap_of_range_mem ?_
  refine mem_of_superset self_mem_nhdsWithin ?_
  intro z hz
  induction z using EReal.rec with
  | bot => exact absurd hz.1 (not_lt_bot)
  | top => exact absurd hz.2 (not_top_lt)
  | coe t => exact ⟨t, rfl⟩

lemma FF_neBot' {r₀ r₁ : EReal} (hends : r₀ < r₁) (e : EReal) (he : e ∈ Set.Icc r₀ r₁) :
    (FF r₀ r₁ e).NeBot := FF_neBot hends ⟨e, he⟩

/-- right endpoint: eventually along the filter means on a final real interval -/
lemma eventually_FF_right {r₀ r₁ : EReal} (hends : r₀ < r₁) {P : ℝ → Prop}
    (h : ∀ᶠ y in FF r₀ r₁ r₁, P y) :
    ∃ x0 : ℝ, x0 ∈ JJ r₀ r₁ ∧ ∀ y : ℝ, x0 < y → (y : EReal) < r₁ → P y := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 h
  rw [mem_nhdsWithin] at ht
  obtain ⟨U, hU, hrU, hUt⟩ := ht
  -- U open containing r₁: contains (c, r₁] for some c < r₁
  have : ∃ c, c < r₁ ∧ Set.Ioc c r₁ ⊆ U := by
    have hU' : U ∈ 𝓝 r₁ := hU.mem_nhds hrU
    obtain ⟨c, hc, hcU⟩ := exists_Ioc_subset_of_mem_nhds hU' ⟨r₀, hends⟩
    exact ⟨c, hc, hcU⟩
  obtain ⟨c, hc, hcU⟩ := this
  obtain ⟨x0, hx0a, hx0b⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt hc hends)
  refine ⟨x0, ⟨lt_of_le_of_lt (le_max_right _ _) hx0a, hx0b⟩, fun y hy1 hy2 => hsub ?_⟩
  have hy1' : (x0 : EReal) < y := EReal.coe_lt_coe_iff.2 hy1
  apply hUt
  refine ⟨hcU ⟨lt_trans (lt_of_le_of_lt (le_max_left _ _) hx0a) hy1', hy2.le⟩, ?_, hy2⟩
  exact lt_trans (lt_of_le_of_lt (le_max_right _ _) hx0a) hy1'

/-- left endpoint version -/
lemma eventually_FF_left {r₀ r₁ : EReal} (hends : r₀ < r₁) {P : ℝ → Prop}
    (h : ∀ᶠ y in FF r₀ r₁ r₀, P y) :
    ∃ x0 : ℝ, x0 ∈ JJ r₀ r₁ ∧ ∀ y : ℝ, y < x0 → r₀ < (y : EReal) → P y := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 h
  rw [mem_nhdsWithin] at ht
  obtain ⟨U, hU, hrU, hUt⟩ := ht
  have : ∃ c, r₀ < c ∧ Set.Ico r₀ c ⊆ U := by
    have hU' : U ∈ 𝓝 r₀ := hU.mem_nhds hrU
    obtain ⟨c, hc, hcU⟩ := exists_Ico_subset_of_mem_nhds hU' ⟨r₁, hends⟩
    exact ⟨c, hc, hcU⟩
  obtain ⟨c, hc, hcU⟩ := this
  obtain ⟨x0, hx0a, hx0b⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_min hc hends)
  refine ⟨x0, ⟨hx0a, lt_of_lt_of_le hx0b (min_le_right _ _)⟩, fun y hy1 hy2 => hsub ?_⟩
  have hy1' : (y : EReal) < x0 := EReal.coe_lt_coe_iff.2 hy1
  apply hUt
  refine ⟨hcU ⟨hy2.le, lt_trans hy1' (lt_of_lt_of_le hx0b (min_le_left _ _))⟩, hy2, ?_⟩
  exact lt_trans hy1' (lt_of_lt_of_le hx0b (min_le_right _ _))

/-- converse: a final real interval is eventually -/
lemma FF_right_of_interval {r₀ r₁ : EReal} {P : ℝ → Prop} (x0 : ℝ)
    (h : ∀ y : ℝ, x0 < y → (y : EReal) < r₁ → P y) (hx0 : (x0 : EReal) < r₁) :
    ∀ᶠ y in FF r₀ r₁ r₁, P y := by
  have h1 : Set.Ioi (x0 : EReal) ∈ 𝓝 r₁ := isOpen_Ioi.mem_nhds hx0
  have h2 : Set.Ioo r₀ r₁ ∩ Set.Ioi (x0 : EReal) ∈ 𝓝[Set.Ioo r₀ r₁] r₁ :=
    inter_mem_nhdsWithin _ h1
  refine Filter.mem_comap.2 ⟨_, h2, fun y hy => h y (EReal.coe_lt_coe_iff.1 hy.2) hy.1.2⟩

lemma FF_left_of_interval {r₀ r₁ : EReal} {P : ℝ → Prop} (x0 : ℝ)
    (h : ∀ y : ℝ, y < x0 → r₀ < (y : EReal) → P y) (hx0 : r₀ < (x0 : EReal)) :
    ∀ᶠ y in FF r₀ r₁ r₀, P y := by
  have h1 : Set.Iio (x0 : EReal) ∈ 𝓝 r₀ := isOpen_Iio.mem_nhds hx0
  have h2 : Set.Ioo r₀ r₁ ∩ Set.Iio (x0 : EReal) ∈ 𝓝[Set.Ioo r₀ r₁] r₀ :=
    inter_mem_nhdsWithin _ h1
  refine Filter.mem_comap.2 ⟨_, h2, fun y hy => h y (EReal.coe_lt_coe_iff.1 hy.2) hy.1.1⟩

/-! ## Calculus on the interior -/

section Calc

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

lemma contOn_ratio (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    ContinuousOn (fun y => 2 * b y / a y) (JJ r₀ r₁) :=
  (continuousOn_const.mul hb).div ha (fun x hx => (hpos x hx.1 hx.2).ne')

lemma hasDerivAt_B (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {x : ℝ}
    (hx : x ∈ JJ r₀ r₁) :
    HasDerivAt (boundaryDriftPrimitive a b r) (2 * b x / a x) x := by
  have hc := contOn_ratio ha hb hpos
  unfold boundaryDriftPrimitive
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (hc.mono (uIcc_subset_JJ hr hx)).intervalIntegrable
  · exact hc.stronglyMeasurableAtFilter (isOpen_JJ r₀ r₁) x hx
  · exact hc.continuousAt (JJ_mem_nhds hx)

lemma continuousOn_B (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    ContinuousOn (boundaryDriftPrimitive a b r) (JJ r₀ r₁) :=
  fun x hx => (hasDerivAt_B hr ha hb hpos hx).continuousAt.continuousWithinAt

/-- the speed density m' = 2 e^B / a -/
noncomputable def mden (a b : ℝ → ℝ) (r : ℝ) (x : ℝ) : ℝ :=
  2 * Real.exp (boundaryDriftPrimitive a b r x) / a x

/-- the scale density p' = e^{-B} -/
noncomputable def pden (a b : ℝ → ℝ) (r : ℝ) (x : ℝ) : ℝ :=
  Real.exp (-boundaryDriftPrimitive a b r x)

lemma mden_pos (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {x : ℝ}
    (hx : x ∈ JJ r₀ r₁) : 0 < mden a b r x :=
  div_pos (mul_pos two_pos (Real.exp_pos _)) (hpos x hx.1 hx.2)

lemma pden_pos {x : ℝ} : 0 < pden a b r x := Real.exp_pos _

lemma continuousOn_mden (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    ContinuousOn (mden a b r) (JJ r₀ r₁) :=
  (continuousOn_const.mul (continuousOn_B hr ha hb hpos).rexp).div ha
    (fun x hx => (hpos x hx.1 hx.2).ne')

lemma continuousOn_pden (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    ContinuousOn (pden a b r) (JJ r₀ r₁) :=
  (continuousOn_B hr ha hb hpos).neg.rexp

/-- Key identity: (e^B f')' = m' * Gf. -/
lemma hasDerivAt_scaleDeriv (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (JJ r₀ r₁))
    (hg : ∀ x ∈ JJ r₀ r₁, g x = (a x / 2) * deriv (deriv f) x + b x * deriv f x)
    {x : ℝ} (hx : x ∈ JJ r₀ r₁) :
    HasDerivAt (fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv f y)
      (mden a b r x * g x) x := by
  have hB := hasDerivAt_B hr ha hb hpos hx
  have hf1 : ContDiffOn ℝ 1 (deriv f) (JJ r₀ r₁) :=
    hf.deriv_of_isOpen (isOpen_JJ r₀ r₁) (by norm_num)
  have hd : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf1.differentiableOn (by norm_num)).differentiableAt (JJ_mem_nhds hx)).hasDerivAt
  have := (hB.exp).mul hd
  refine this.congr_deriv ?_
  have hax : a x ≠ 0 := (hpos x hx.1 hx.2).ne'
  rw [hg x hx, mden]
  field_simp
  ring

lemma hasDerivAt_f_of_contDiff {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (JJ r₀ r₁)) {x : ℝ}
    (hx : x ∈ JJ r₀ r₁) : HasDerivAt f (deriv f x) x :=
  ((hf.differentiableOn (by norm_num)).differentiableAt (JJ_mem_nhds hx)).hasDerivAt

/-- f' = p' * (e^B f') -/
lemma deriv_eq_pden_mul {f : ℝ → ℝ} (x : ℝ) :
    deriv f x = pden a b r x * (Real.exp (boundaryDriftPrimitive a b r x) * deriv f x) := by
  rw [pden, ← mul_assoc, ← Real.exp_add]; simp

end Calc


/-! ## Helpers on final intervals -/

section Helpers

/-- right final interval -/
def SR (r₁ : EReal) (x0 : ℝ) : Set ℝ := {y : ℝ | x0 < y ∧ (y : EReal) < r₁}

lemma SR_subset {r₀ r₁ : EReal} {x0 : ℝ} (hx0 : x0 ∈ JJ r₀ r₁) : SR r₁ x0 ⊆ JJ r₀ r₁ :=
  fun _ hy => ⟨lt_trans hx0.1 (EReal.coe_lt_coe_iff.2 hy.1), hy.2⟩

lemma SR_ordConnected (r₁ : EReal) (x0 : ℝ) : (SR r₁ x0).OrdConnected := by
  constructor
  intro y hy z hz w hw
  exact ⟨lt_of_lt_of_le hy.1 hw.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hw.2) hz.2⟩

lemma exists_SR {r₁ : EReal} {x0 : ℝ} (h : (x0 : EReal) < r₁) : ∃ y, y ∈ SR r₁ x0 := by
  obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  exact ⟨y, EReal.coe_lt_coe_iff.1 h1, h2⟩

lemma SR_mono {r₁ : EReal} {x0 y : ℝ} (hy : y ∈ SR r₁ x0) : SR r₁ y ⊆ SR r₁ x0 :=
  fun _ hz => ⟨lt_trans hy.1 hz.1, hz.2⟩

lemma measurableSet_SR (r₁ : EReal) (x0 : ℝ) : MeasurableSet (SR r₁ x0) :=
  measurableSet_Ioi.inter (measurableSet_lt continuous_coe_real_ereal.measurable measurable_const)

lemma eventually_SR {r₀ r₁ : EReal} {x0 : ℝ} (hx0 : (x0 : EReal) < r₁) :
    ∀ᶠ y in FF r₀ r₁ r₁, y ∈ SR r₁ x0 :=
  FF_right_of_interval x0 (fun _ h1 h2 => ⟨h1, h2⟩) hx0

lemma strictMonoOn_of_hasDeriv {S : Set ℝ} (hS : S.OrdConnected) {φ φ' : ℝ → ℝ}
    (hd : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (hp : ∀ y ∈ S, 0 < φ' y) : StrictMonoOn φ S := by
  intro y1 hy1 y2 hy2 hlt
  have hsub : Icc y1 y2 ⊆ S := hS.out hy1 hy2
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
    (fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (hsub (Ioo_subset_Icc_self hz)))
  have h1 := hp c (hsub (Ioo_subset_Icc_self hc))
  rw [hcd] at h1
  have h2 : 0 < y2 - y1 := sub_pos.2 hlt
  have h3 := (div_pos_iff_of_pos_right h2).1 h1
  linarith

lemma monotoneOn_of_hasDeriv {S : Set ℝ} (hS : S.OrdConnected) {φ φ' : ℝ → ℝ}
    (hd : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (hp : ∀ y ∈ S, 0 ≤ φ' y) : MonotoneOn φ S := by
  intro y1 hy1 y2 hy2 hle
  rcases hle.lt_or_eq with hlt | heq
  · have hsub : Icc y1 y2 ⊆ S := hS.out hy1 hy2
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
      (fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (hsub (Ioo_subset_Icc_self hz)))
    have h1 := hp c (hsub (Ioo_subset_Icc_self hc))
    rw [hcd] at h1
    have h2 : 0 < y2 - y1 := sub_pos.2 hlt
    have h3 := (div_nonneg_iff.1 h1)
    rcases h3 with ⟨h4, _⟩ | ⟨_, h5⟩
    · linarith
    · linarith
  · rw [heq]

lemma strictAntiOn_of_hasDeriv {S : Set ℝ} (hS : S.OrdConnected) {φ φ' : ℝ → ℝ}
    (hd : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (hp : ∀ y ∈ S, φ' y < 0) : StrictAntiOn φ S := by
  have := strictMonoOn_of_hasDeriv hS (φ := fun y => -φ y) (φ' := fun y => -φ' y)
    (fun y hy => (hd y hy).neg) (fun y hy => by linarith [hp y hy])
  intro y1 hy1 y2 hy2 hlt
  have := this hy1 hy2 hlt
  simp only at this
  linarith

/-- Fatou bound for the improper integral over a right final interval. -/
lemma lintegral_SR_le {r₀ r₁ : EReal} (hends : r₀ < r₁) {x0 : ℝ} (hx0 : x0 ∈ JJ r₀ r₁)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁)) {K : ℝ}
    (hK : ∀ y ∈ SR r₁ x0, ∫ z in x0..y, φ z ≤ K) (hnn : ∀ y ∈ SR r₁ x0, 0 ≤ φ y) :
    ∫⁻ z in SR r₁ x0, ENNReal.ofReal (φ z) ≤ ENNReal.ofReal K := by
  have := FF_neBot' hends r₁ ⟨hends.le, le_rfl⟩
  have hmeasS := measurableSet_SR r₁ x0
  set f : ℝ → ℝ → ℝ≥0∞ := fun y => (Ioc x0 y ∩ SR r₁ x0).indicator (fun z => ENNReal.ofReal (φ z))
    with hf
  have h1 : ∀ z, (SR r₁ x0).indicator (fun z => ENNReal.ofReal (φ z)) z ≤
      liminf (fun y => f y z) (FF r₀ r₁ r₁) := by
    intro z
    by_cases hz : z ∈ SR r₁ x0
    · rw [indicator_of_mem hz]
      have : ∀ᶠ y in FF r₀ r₁ r₁, f y z = ENNReal.ofReal (φ z) := by
        filter_upwards [eventually_SR (r₀ := r₀) hz.2] with y hy
        simp only [hf]
        rw [Set.indicator_of_mem (show z ∈ Ioc x0 y ∩ SR r₁ x0 from ⟨⟨hz.1, hy.1.le⟩, hz⟩)]
      rw [liminf_congr this, liminf_const]
    · rw [indicator_of_notMem hz]; exact zero_le
  have h2 : ∀ᶠ y in FF r₀ r₁ r₁, ∫⁻ z, f y z ≤ ENNReal.ofReal K := by
    filter_upwards [eventually_SR (r₀ := r₀) hx0.2] with y hy
    have hset : Ioc x0 y ∩ SR r₁ x0 = Ioc x0 y := by
      ext z; constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, h.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 h.2) hy.2⟩
    simp only [hf]
    rw [hset, lintegral_indicator measurableSet_Ioc]
    have hsub : Icc x0 y ⊆ JJ r₀ r₁ := Icc_subset_JJ hx0 (SR_subset hx0 hy)
    have hint : IntegrableOn φ (Ioc x0 y) :=
      ((hφ.mono hsub).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint ?_]
    · rw [← intervalIntegral.integral_of_le hy.1.le]; exact ENNReal.ofReal_le_ofReal (hK y hy)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact hnn z ⟨hz.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hz.2) hy.2⟩
  have hmeas : ∀ y, AEMeasurable (f y) := by
    intro y
    have hm2 : MeasurableSet (Ioc x0 y ∩ SR r₁ x0) := measurableSet_Ioc.inter hmeasS
    refine (aemeasurable_indicator_iff hm2).2 ?_
    exact ((hφ.mono ((inter_subset_right).trans (SR_subset hx0))).aemeasurable hm2).ennreal_ofReal
  calc ∫⁻ z in SR r₁ x0, ENNReal.ofReal (φ z)
      = ∫⁻ z, (SR r₁ x0).indicator (fun z => ENNReal.ofReal (φ z)) z :=
        (lintegral_indicator hmeasS _).symm
    _ ≤ ∫⁻ z, liminf (fun y => f y z) (FF r₀ r₁ r₁) := lintegral_mono h1
    _ ≤ liminf (fun y => ∫⁻ z, f y z) (FF r₀ r₁ r₁) := lintegral_liminf_le' hmeas
    _ ≤ ENNReal.ofReal K := liminf_le_of_frequently_le' h2.frequently

/-- finite lintegral of a continuous function over a compact subinterval of the interior -/
lemma lintegral_Icc_lt_top {r₀ r₁ : EReal} {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁)) :
    ∫⁻ z in Icc x y, ENNReal.ofReal (φ z) < ∞ :=
  ((hφ.mono (Icc_subset_JJ hx hy)).integrableOn_Icc).lintegral_lt_top

lemma hasDerivAt_primitive {r₀ r₁ : EReal} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁))
    {c x : ℝ} (hc : c ∈ JJ r₀ r₁) (hx : x ∈ JJ r₀ r₁) :
    HasDerivAt (fun z => ∫ w in c..z, φ w) (φ x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hφ.mono (uIcc_subset_JJ hc hx)).intervalIntegrable)
    (hφ.stronglyMeasurableAtFilter (isOpen_JJ r₀ r₁) x hx)
    (hφ.continuousAt (JJ_mem_nhds hx))

lemma continuousOn_primitive {r₀ r₁ : EReal} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁))
    {c : ℝ} (hc : c ∈ JJ r₀ r₁) :
    ContinuousOn (fun z => ∫ w in c..z, φ w) (JJ r₀ r₁) :=
  fun _ hx => (hasDerivAt_primitive hφ hc hx).continuousAt.continuousWithinAt

lemma intervalIntegrable_JJ {r₀ r₁ : EReal} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁))
    {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁) : IntervalIntegrable φ volume x y :=
  (hφ.mono (uIcc_subset_JJ hx hy)).intervalIntegrable

end Helpers

/-! ## Integral representation of interior solutions -/

section Rep

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

/-- scale primitive -/
noncomputable def Pfun (a b : ℝ → ℝ) (r y : ℝ) : ℝ := ∫ z in r..y, pden a b r z

/-- inner speed integral of `G` -/
noncomputable def Ifun (a b : ℝ → ℝ) (r : ℝ) (G : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ w in r..y, mden a b r w * G w

/-- double integral -/
noncomputable def Kfun (a b : ℝ → ℝ) (r : ℝ) (G : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in r..y, pden a b r z * Ifun a b r G z

lemma contOn_G (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (JJ r₀ r₁))
    (hG : ∀ x ∈ JJ r₀ r₁, G x = (a x / 2) * deriv (deriv F) x + b x * deriv F x) :
    ContinuousOn G (JJ r₀ r₁) := by
  have h1 : ContDiffOn ℝ 1 (deriv F) (JJ r₀ r₁) := hF.deriv_of_isOpen (isOpen_JJ r₀ r₁) (by norm_num)
  have h2 : ContDiffOn ℝ 0 (deriv (deriv F)) (JJ r₀ r₁) :=
    h1.deriv_of_isOpen (isOpen_JJ r₀ r₁) (by norm_num)
  have : ContinuousOn (fun x => (a x / 2) * deriv (deriv F) x + b x * deriv F x) (JJ r₀ r₁) :=
    ((ha.div_const 2).mul h2.continuousOn).add (hb.mul h1.continuousOn)
  exact this.congr hG

lemma hasDerivAt_Pfun (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    HasDerivAt (Pfun a b r) (pden a b r y) y :=
  hasDerivAt_primitive (continuousOn_pden hr ha hb hpos) hr hy

lemma continuousOn_Ifun (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {G : ℝ → ℝ}
    (hG : ContinuousOn G (JJ r₀ r₁)) : ContinuousOn (Ifun a b r G) (JJ r₀ r₁) :=
  continuousOn_primitive ((continuousOn_mden hr ha hb hpos).mul hG) hr

lemma hasDerivAt_Ifun (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {G : ℝ → ℝ}
    (hG : ContinuousOn G (JJ r₀ r₁)) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    HasDerivAt (Ifun a b r G) (mden a b r y * G y) y :=
  hasDerivAt_primitive ((continuousOn_mden hr ha hb hpos).mul hG) hr hy

lemma hasDerivAt_Kfun (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {G : ℝ → ℝ}
    (hG : ContinuousOn G (JJ r₀ r₁)) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    HasDerivAt (Kfun a b r G) (pden a b r y * Ifun a b r G y) y :=
  hasDerivAt_primitive ((continuousOn_pden hr ha hb hpos).mul
    (continuousOn_Ifun hr ha hb hpos hG)) hr hy

lemma hasDerivAt_pden (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    HasDerivAt (pden a b r) (pden a b r y * (-(2 * b y / a y))) y := by
  have := ((hasDerivAt_B hr ha hb hpos hy).neg).exp
  unfold pden
  exact this

lemma pden_mul_mden {y : ℝ} (_hay : a y ≠ 0) : pden a b r y * mden a b r y = 2 / a y := by
  unfold pden mden
  rw [mul_div_assoc', mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  simp

/-- scale derivative representation -/
lemma D_eq (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (JJ r₀ r₁))
    (hG : ∀ x ∈ JJ r₀ r₁, G x = (a x / 2) * deriv (deriv F) x + b x * deriv F x)
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    Real.exp (boundaryDriftPrimitive a b r y) * deriv F y =
      Real.exp (boundaryDriftPrimitive a b r r) * deriv F r + Ifun a b r G y := by
  have hGc := contOn_G ha hb hF hG
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv F y)
    (fun x hx => hasDerivAt_scaleDeriv hr ha hb hpos hF hG (uIcc_subset_JJ hr hy hx))
    (intervalIntegrable_JJ ((continuousOn_mden hr ha hb hpos).mul hGc) hr hy)
  unfold Ifun
  rw [this]; ring

lemma F_eq (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (JJ r₀ r₁))
    (hG : ∀ x ∈ JJ r₀ r₁, G x = (a x / 2) * deriv (deriv F) x + b x * deriv F x)
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    F y = F r + (Real.exp (boundaryDriftPrimitive a b r r) * deriv F r) * Pfun a b r y +
      Kfun a b r G y := by
  have hGc := contOn_G ha hb hF hG
  set c := Real.exp (boundaryDriftPrimitive a b r r) * deriv F r
  have hp := continuousOn_pden hr ha hb hpos
  have hI := continuousOn_Ifun hr ha hb hpos hGc
  have hderiv : ∀ x ∈ uIcc r y, HasDerivAt F (pden a b r x * c + pden a b r x * Ifun a b r G x) x := by
    intro x hx
    have hxJ := uIcc_subset_JJ hr hy hx
    have h1 := hasDerivAt_f_of_contDiff hF hxJ
    have h2 := deriv_eq_pden_mul (a := a) (b := b) (r := r) (f := F) x
    rw [D_eq hr ha hb hpos hF hG hxJ] at h2
    rw [h2] at h1
    convert h1 using 1; ring
  have hint : IntervalIntegrable (fun x => pden a b r x * c + pden a b r x * Ifun a b r G x)
      volume r y :=
    intervalIntegrable_JJ ((hp.mul continuousOn_const).add (hp.mul hI)) hr hy
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hsplit : (∫ x in r..y, (pden a b r x * c + pden a b r x * Ifun a b r G x)) =
      (∫ x in r..y, pden a b r x * c) + ∫ x in r..y, pden a b r x * Ifun a b r G x :=
    intervalIntegral.integral_add (intervalIntegrable_JJ (hp.mul continuousOn_const) hr hy)
      (intervalIntegrable_JJ (hp.mul hI) hr hy)
  rw [hsplit, intervalIntegral.integral_mul_const] at this
  unfold Pfun Kfun
  linarith

/-- converse: the representation formula implies the ODE -/
lemma rev (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {F G : ℝ → ℝ} (hGc : ContinuousOn G (JJ r₀ r₁)) (α β : ℝ)
    (hF : ∀ y ∈ JJ r₀ r₁, F y = α + β * Pfun a b r y + Kfun a b r G y) :
    ContDiffOn ℝ 2 F (JJ r₀ r₁) ∧
      ∀ x ∈ JJ r₀ r₁, G x = (a x / 2) * deriv (deriv F) x + b x * deriv F x := by
  set Φ : ℝ → ℝ := fun y => α + β * Pfun a b r y + Kfun a b r G y with hΦ
  set Ψ : ℝ → ℝ := fun y => pden a b r y * (β + Ifun a b r G y) with hΨ
  set Ψ' : ℝ → ℝ := fun y => pden a b r y * (-(2 * b y / a y)) * (β + Ifun a b r G y) +
    pden a b r y * (mden a b r y * G y) with hΨ'
  have hΦd : ∀ y ∈ JJ r₀ r₁, HasDerivAt Φ (Ψ y) y := by
    intro y hy
    have := ((hasDerivAt_Pfun hr ha hb hpos hy).const_mul β).const_add α |>.add
      (hasDerivAt_Kfun hr ha hb hpos hGc hy)
    exact this.congr_deriv (by simp only [hΨ]; ring)
  have hΨd : ∀ y ∈ JJ r₀ r₁, HasDerivAt Ψ (Ψ' y) y := by
    intro y hy
    have := (hasDerivAt_pden hr ha hb hpos hy).mul
      ((hasDerivAt_Ifun hr ha hb hpos hGc hy).const_add β)
    exact this
  have hFΦ : ∀ y ∈ JJ r₀ r₁, F =ᶠ[𝓝 y] Φ := fun y hy => by
    filter_upwards [JJ_mem_nhds hy] with z hz using hF z hz
  have hdF : ∀ y ∈ JJ r₀ r₁, deriv F y = Ψ y := fun y hy => by
    rw [(hFΦ y hy).deriv_eq]; exact (hΦd y hy).deriv
  have hdF' : ∀ y ∈ JJ r₀ r₁, deriv F =ᶠ[𝓝 y] Ψ := fun y hy => by
    filter_upwards [JJ_mem_nhds hy] with z hz using hdF z hz
  have hddF : ∀ y ∈ JJ r₀ r₁, deriv (deriv F) y = Ψ' y := fun y hy => by
    rw [(hdF' y hy).deriv_eq]; exact (hΨd y hy).deriv
  have hp := continuousOn_pden hr ha hb hpos
  have hm := continuousOn_mden hr ha hb hpos
  have hI := continuousOn_Ifun hr ha hb hpos hGc
  have hΨ'c : ContinuousOn Ψ' (JJ r₀ r₁) := by
    refine ((hp.mul ((contOn_ratio ha hb hpos).neg)).mul (continuousOn_const.add hI)).add
      (hp.mul (hm.mul hGc))
  refine ⟨?_, ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen (isOpen_JJ r₀ r₁)]
    refine ⟨fun y hy => ((hFΦ y hy).differentiableAt_iff.2 (hΦd y hy).differentiableAt).differentiableWithinAt,
      by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen (isOpen_JJ r₀ r₁)]
    refine ⟨fun y hy => ((hdF' y hy).differentiableAt_iff.2 (hΨd y hy).differentiableAt).differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hΨ'c.congr hddF
  · intro x hx
    rw [hddF x hx, hdF x hx]
    have hax : a x ≠ 0 := (hpos x hx.1 hx.2).ne'
    have hpm := pden_mul_mden (b := b) (r := r) hax
    simp only [hΨ', hΨ]
    have : a x / 2 * (pden a b r x * (-(2 * b x / a x)) * (β + Ifun a b r G x) +
        pden a b r x * (mden a b r x * G x)) + b x * (pden a b r x * (β + Ifun a b r G x)) =
        a x / 2 * (pden a b r x * mden a b r x) * G x := by
      field_simp
      ring
    rw [this, hpm]
    field_simp

end Rep

/-! ## More helpers -/

section More

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

/-- left initial interval -/
def SL (r₀ : EReal) (x0 : ℝ) : Set ℝ := {y : ℝ | r₀ < (y : EReal) ∧ y < x0}

lemma SL_subset {x0 : ℝ} (hx0 : x0 ∈ JJ r₀ r₁) : SL r₀ x0 ⊆ JJ r₀ r₁ :=
  fun _ hy => ⟨hy.1, lt_trans (EReal.coe_lt_coe_iff.2 hy.2) hx0.2⟩

lemma exists_SL {x0 : ℝ} (h : r₀ < (x0 : EReal)) : ∃ y, y ∈ SL r₀ x0 := by
  obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  exact ⟨y, h1, EReal.coe_lt_coe_iff.1 h2⟩

lemma eventually_SL {x0 : ℝ} (hx0 : r₀ < (x0 : EReal)) :
    ∀ᶠ y in FF r₀ r₁ r₀, y ∈ SL r₀ x0 :=
  FF_left_of_interval x0 (fun _ h1 h2 => ⟨h2, h1⟩) hx0

lemma continuousOn_R (h : C(Icc r₀ r₁, ℝ)) :
    ContinuousOn (intervalRealRestriction h) (JJ r₀ r₁) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (JJ r₀ r₁).domRestrict (intervalRealRestriction h) =
      h ∘ (fun z : JJ r₀ r₁ => (⟨(z.1 : EReal), mem_Icc_of_JJ z.2⟩ : Icc r₀ r₁)) := by
    funext z
    exact R_apply_of_mem h (mem_Icc_of_JJ z.2)
  rw [this]
  exact h.continuous.comp ((continuous_coe_real_ereal.comp continuous_subtype_val).subtype_mk _)

lemma abs_R_sub_le (g1 g2 : C(Icc r₀ r₁, ℝ)) (y : ℝ) :
    |intervalRealRestriction g1 y - intervalRealRestriction g2 y| ≤ ‖g1 - g2‖ := by
  unfold intervalRealRestriction
  by_cases h : (y : EReal) ∈ Icc r₀ r₁
  · rw [dif_pos h, dif_pos h]
    have := ContinuousMap.norm_coe_le_norm (g1 - g2) ⟨y, h⟩
    simpa [Real.norm_eq_abs] using this
  · rw [dif_neg h, dif_neg h]; simp

lemma tendsto_R_pt {h : ℕ → C(Icc r₀ r₁, ℝ)} {h0 : C(Icc r₀ r₁, ℝ)}
    (hh : Tendsto h atTop (𝓝 h0)) (y : ℝ) :
    Tendsto (fun n => intervalRealRestriction (h n) y) atTop
      (𝓝 (intervalRealRestriction h0 y)) := by
  unfold intervalRealRestriction
  by_cases hy : (y : EReal) ∈ Icc r₀ r₁
  · simp only [dif_pos hy]
    exact ((continuous_eval_const _).tendsto _).comp hh
  · simp only [dif_neg hy]; exact tendsto_const_nhds

lemma Ifun_sub (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {G1 G2 : ℝ → ℝ} (h1 : ContinuousOn G1 (JJ r₀ r₁)) (h2 : ContinuousOn G2 (JJ r₀ r₁))
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    Ifun a b r G1 y - Ifun a b r G2 y = Ifun a b r (fun w => G1 w - G2 w) y := by
  have hm := continuousOn_mden hr ha hb hpos
  unfold Ifun
  have := intervalIntegral.integral_sub (f := fun w => mden a b r w * G1 w)
    (g := fun w => mden a b r w * G2 w) (intervalIntegrable_JJ (hm.mul h1) hr hy)
    (intervalIntegrable_JJ (hm.mul h2) hr hy)
  rw [← this]
  congr 1; funext w; ring

lemma Kfun_sub (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {G1 G2 : ℝ → ℝ} (h1 : ContinuousOn G1 (JJ r₀ r₁)) (h2 : ContinuousOn G2 (JJ r₀ r₁))
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    Kfun a b r G1 y - Kfun a b r G2 y = Kfun a b r (fun w => G1 w - G2 w) y := by
  have hp := continuousOn_pden hr ha hb hpos
  have hI1 := continuousOn_Ifun hr ha hb hpos h1
  have hI2 := continuousOn_Ifun hr ha hb hpos h2
  unfold Kfun
  have := intervalIntegral.integral_sub (f := fun z => pden a b r z * Ifun a b r G1 z)
    (g := fun z => pden a b r z * Ifun a b r G2 z) (intervalIntegrable_JJ (hp.mul hI1) hr hy)
    (intervalIntegrable_JJ (hp.mul hI2) hr hy)
  rw [← this]
  refine intervalIntegral.integral_congr (fun z hz => ?_)
  rw [← mul_sub, Ifun_sub hr ha hb hpos h1 h2 (uIcc_subset_JJ hr hy hz)]

/-- uniform bound on the inner integral, weighted by the speed measure -/
lemma abs_Ifun_le (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {H : ℝ → ℝ} (hH : ContinuousOn H (JJ r₀ r₁)) {ε : ℝ}
    (hε : ∀ w ∈ JJ r₀ r₁, |H w| ≤ ε) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    |Ifun a b r H y| ≤ ε * |∫ w in r..y, mden a b r w| := by
  have hm := continuousOn_mden hr ha hb hpos
  unfold Ifun
  have key : ∀ u v : ℝ, u ≤ v → u ∈ JJ r₀ r₁ → v ∈ JJ r₀ r₁ →
      |∫ w in u..v, mden a b r w * H w| ≤ ε * ∫ w in u..v, mden a b r w := by
    intro u v huv hu hv
    calc |∫ w in u..v, mden a b r w * H w| ≤ ∫ w in u..v, |mden a b r w * H w| :=
          intervalIntegral.abs_integral_le_integral_abs huv
      _ ≤ ∫ w in u..v, ε * mden a b r w := by
          apply intervalIntegral.integral_mono_on huv
            (intervalIntegrable_JJ (hm.mul hH).abs hu hv)
            (intervalIntegrable_JJ (continuousOn_const.mul hm) hu hv)
          intro w hw
          have hwJ := mem_JJ_of_between hu hv hw.1 hw.2
          simp only [Pi.mul_apply]
          rw [abs_mul, abs_of_pos (mden_pos hpos hwJ), mul_comm]
          exact mul_le_mul_of_nonneg_right (hε w hwJ) (mden_pos hpos hwJ).le
      _ = ε * ∫ w in u..v, mden a b r w := intervalIntegral.integral_const_mul _ _
  rcases le_total r y with h | h
  · have := key r y h hr hy
    have hnn : 0 ≤ ∫ w in r..y, mden a b r w :=
      intervalIntegral.integral_nonneg h (fun w hw => (mden_pos hpos (mem_JJ_of_between hr hy hw.1 hw.2)).le)
    rwa [abs_of_nonneg hnn]
  · have := key y r h hy hr
    have hnn : 0 ≤ ∫ w in y..r, mden a b r w :=
      intervalIntegral.integral_nonneg h (fun w hw => (mden_pos hpos (mem_JJ_of_between hy hr hw.1 hw.2)).le)
    rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_symm y r, abs_neg,
      abs_of_nonneg hnn]
    exact this

/-- crude bound on the double integral -/
lemma abs_Kfun_le (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ → ℝ), ContinuousOn H (JJ r₀ r₁) →
      ∀ ε : ℝ, (∀ w ∈ JJ r₀ r₁, |H w| ≤ ε) → |Kfun a b r H y| ≤ C * ε := by
  have hp := continuousOn_pden hr ha hb hpos
  have hm := continuousOn_mden hr ha hb hpos
  obtain ⟨Mp, hMp⟩ := (isCompact_uIcc (a := r) (b := y)).exists_bound_of_continuousOn
    (hp.mono (uIcc_subset_JJ hr hy))
  obtain ⟨Mm, hMm⟩ := (isCompact_uIcc (a := r) (b := y)).exists_bound_of_continuousOn
    (hm.mono (uIcc_subset_JJ hr hy))
  have hMp0 : 0 ≤ Mp := le_trans (norm_nonneg _) (hMp r left_mem_uIcc)
  have hMm0 : 0 ≤ Mm := le_trans (norm_nonneg _) (hMm r left_mem_uIcc)
  refine ⟨Mp * Mm * |y - r| * |y - r|, by positivity, fun H hH ε hε => ?_⟩
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε r hr)
  have hI : ∀ z ∈ uIcc r y, |Ifun a b r H z| ≤ Mm * ε * |y - r| := by
    intro z hz
    unfold Ifun
    have h1 : ∀ w ∈ Ι r z, ‖mden a b r w * H w‖ ≤ Mm * ε := by
      intro w hw
      have hw' : w ∈ uIcc r y := uIcc_subset_uIcc left_mem_uIcc hz (uIoc_subset_uIcc hw)
      rw [norm_mul]
      exact mul_le_mul (hMm w hw') (by rw [Real.norm_eq_abs]; exact hε w (uIcc_subset_JJ hr hy hw'))
        (norm_nonneg _) hMm0
    have := intervalIntegral.norm_integral_le_of_norm_le_const h1
    rw [Real.norm_eq_abs] at this
    refine le_trans this (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact abs_sub_left_of_mem_uIcc hz
  unfold Kfun
  have h2 : ∀ z ∈ Ι r y, ‖pden a b r z * Ifun a b r H z‖ ≤ Mp * (Mm * ε * |y - r|) := by
    intro z hz
    have hz' := uIoc_subset_uIcc hz
    rw [norm_mul, Real.norm_eq_abs (Ifun a b r H z)]
    exact mul_le_mul (hMp z hz') (hI z hz') (abs_nonneg _) hMp0
  have := intervalIntegral.norm_integral_le_of_norm_le_const h2
  rw [Real.norm_eq_abs] at this
  calc |∫ z in r..y, pden a b r z * Ifun a b r H z| ≤ Mp * (Mm * ε * |y - r|) * |y - r| := this
    _ = Mp * Mm * |y - r| * |y - r| * ε := by ring

end More

end EKAux


open Filter MeasureTheory Set
open scoped Topology ENNReal Interval

namespace EKClosed
open EthierKurtz EKAux

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

lemma tests_snd_right (hr : r ∈ JJ r₀ r₁) :
    (diffusionBoundaryTests a b r r₁).2 =
      ∫⁻ z in SR r₁ r, ENNReal.ofReal (|Pfun a b r z| * mden a b r z) := by
  unfold diffusionBoundaryTests
  have hmin : min r₁ (r : EReal) = r := min_eq_right hr.2.le
  have hmax : max r₁ (r : EReal) = r₁ := max_eq_left hr.2.le
  simp only [hmin, hmax]
  have hset : {x : ℝ | (r : EReal) < (x : EReal) ∧ (x : EReal) < r₁} = SR r₁ r := by
    ext x; simp [SR, EReal.coe_lt_coe_iff]
  rw [hset]
  rfl

lemma tests_snd_left (hr : r ∈ JJ r₀ r₁) :
    (diffusionBoundaryTests a b r r₀).2 =
      ∫⁻ z in SL r₀ r, ENNReal.ofReal (|Pfun a b r z| * mden a b r z) := by
  unfold diffusionBoundaryTests
  have hmin : min r₀ (r : EReal) = r₀ := min_eq_left hr.1.le
  have hmax : max r₀ (r : EReal) = r := max_eq_right hr.1.le
  simp only [hmin, hmax]
  have hset : {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r} = SL r₀ r := by
    ext x; simp [SL, EReal.coe_lt_coe_iff]
  rw [hset]
  rfl

lemma partial_le_lintegral {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁)) {S : Set ℝ}
    {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁) (hxy : x ≤ y) (hS : Ioc x y ⊆ S)
    (hnn : ∀ z ∈ Ioc x y, 0 ≤ φ z) :
    ENNReal.ofReal (∫ z in x..y, φ z) ≤ ∫⁻ z in S, ENNReal.ofReal (φ z) := by
  have hint : IntegrableOn φ (Ioc x y) :=
    ((hφ.mono (Icc_subset_JJ hx hy)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hxy, ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono hnn)]
  exact lintegral_mono_set hS

lemma reg_bound_right (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (hv : (diffusionBoundaryTests a b r r₁).2 < ∞) :
    ∃ M, ∀ y ∈ SR r₁ r, ∫ w in r..y, mden a b r w ≤ M := by
  have hm := continuousOn_mden hr ha hb hpos
  have hp := continuousOn_pden hr ha hb hpos
  obtain ⟨x1, hx1⟩ := exists_SR hr.2
  have hx1J : x1 ∈ JJ r₀ r₁ := SR_subset hr hx1
  set c := Pfun a b r x1 with hc
  have hcpos : 0 < c :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_JJ hp hr hx1J)
      (fun _ _ => pden_pos) hx1.1
  set A := ∫ w in r..x1, mden a b r w
  set V := (diffusionBoundaryTests a b r r₁).2.toReal
  refine ⟨A + V / c, fun y hy => ?_⟩
  have hyJ : y ∈ JJ r₀ r₁ := SR_subset hr hy
  have hVnn : 0 ≤ V / c := div_nonneg ENNReal.toReal_nonneg hcpos.le
  rcases le_or_gt y x1 with h | h
  · have : ∫ w in r..y, mden a b r w ≤ A := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_JJ hm hr hyJ) (intervalIntegrable_JJ hm hyJ hx1J)
      have : 0 ≤ ∫ w in y..x1, mden a b r w := intervalIntegral.integral_nonneg h
        (fun w hw => (mden_pos hpos (mem_JJ_of_between hyJ hx1J hw.1 hw.2)).le)
      linarith
    linarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_JJ hm hr hx1J) (intervalIntegrable_JJ hm hx1J hyJ)
    have hPge : ∀ z ∈ Icc x1 y, c ≤ |Pfun a b r z| := by
      intro z hz
      have hzJ := mem_JJ_of_between hx1J hyJ hz.1 hz.2
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_JJ hp hr hx1J) (intervalIntegrable_JJ hp hx1J hzJ)
      have h3 : 0 ≤ ∫ w in x1..z, pden a b r w :=
        intervalIntegral.integral_nonneg hz.1 (fun _ _ => pden_pos.le)
      have : c ≤ Pfun a b r z := by unfold Pfun at *; linarith
      exact le_trans this (le_abs_self _)
    have hcont : ContinuousOn (fun z => |Pfun a b r z| * mden a b r z) (JJ r₀ r₁) :=
      (continuousOn_primitive hp hr).abs.mul hm
    have h1 : c * ∫ w in x1..y, mden a b r w ≤ ∫ w in x1..y, |Pfun a b r w| * mden a b r w := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on h.le
        (intervalIntegrable_JJ (continuousOn_const.mul hm) hx1J hyJ)
        (intervalIntegrable_JJ hcont hx1J hyJ)
      intro w hw
      exact mul_le_mul_of_nonneg_right (hPge w hw)
        (mden_pos hpos (mem_JJ_of_between hx1J hyJ hw.1 hw.2)).le
    have h2 : ∫ w in x1..y, |Pfun a b r w| * mden a b r w ≤ V := by
      have := partial_le_lintegral hcont hx1J hyJ h.le
        (S := SR r₁ r) (fun z hz => ⟨lt_trans hx1.1 hz.1,
          lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hz.2) hy.2⟩)
        (fun z hz => mul_nonneg (abs_nonneg _)
          (mden_pos hpos (mem_JJ_of_between hx1J hyJ hz.1.le hz.2)).le)
      rw [← tests_snd_right hr] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hv.ne).1 this
    have h3 : ∫ w in x1..y, mden a b r w ≤ V / c := by
      rw [le_div_iff₀ hcpos]; linarith
    linarith

lemma reg_bound_left (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (hv : (diffusionBoundaryTests a b r r₀).2 < ∞) :
    ∃ M, ∀ y ∈ SL r₀ r, ∫ w in y..r, mden a b r w ≤ M := by
  have hm := continuousOn_mden hr ha hb hpos
  have hp := continuousOn_pden hr ha hb hpos
  obtain ⟨x1, hx1⟩ := exists_SL hr.1
  have hx1J : x1 ∈ JJ r₀ r₁ := SL_subset hr hx1
  set c := ∫ w in x1..r, pden a b r w with hc
  have hcpos : 0 < c :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_JJ hp hx1J hr)
      (fun _ _ => pden_pos) hx1.2
  set A := ∫ w in x1..r, mden a b r w
  set V := (diffusionBoundaryTests a b r r₀).2.toReal
  refine ⟨A + V / c, fun y hy => ?_⟩
  have hyJ : y ∈ JJ r₀ r₁ := SL_subset hr hy
  have hVnn : 0 ≤ V / c := div_nonneg ENNReal.toReal_nonneg hcpos.le
  rcases le_or_gt x1 y with h | h
  · have : ∫ w in y..r, mden a b r w ≤ A := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_JJ hm hx1J hyJ) (intervalIntegrable_JJ hm hyJ hr)
      have : 0 ≤ ∫ w in x1..y, mden a b r w := intervalIntegral.integral_nonneg h
        (fun w hw => (mden_pos hpos (mem_JJ_of_between hx1J hyJ hw.1 hw.2)).le)
      linarith
    linarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_JJ hm hyJ hx1J) (intervalIntegrable_JJ hm hx1J hr)
    have hPge : ∀ z ∈ Icc y x1, c ≤ |Pfun a b r z| := by
      intro z hz
      have hzJ := mem_JJ_of_between hyJ hx1J hz.1 hz.2
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_JJ hp hzJ hx1J) (intervalIntegrable_JJ hp hx1J hr)
      have h3 : 0 ≤ ∫ w in z..x1, pden a b r w :=
        intervalIntegral.integral_nonneg hz.2 (fun _ _ => pden_pos.le)
      have : c ≤ -Pfun a b r z := by
        unfold Pfun
        rw [intervalIntegral.integral_symm, neg_neg]
        linarith
      exact le_trans this (neg_le_abs _)
    have hcont : ContinuousOn (fun z => |Pfun a b r z| * mden a b r z) (JJ r₀ r₁) :=
      (continuousOn_primitive hp hr).abs.mul hm
    have h1 : c * ∫ w in y..x1, mden a b r w ≤ ∫ w in y..x1, |Pfun a b r w| * mden a b r w := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on h.le
        (intervalIntegrable_JJ (continuousOn_const.mul hm) hyJ hx1J)
        (intervalIntegrable_JJ hcont hyJ hx1J)
      intro w hw
      exact mul_le_mul_of_nonneg_right (hPge w hw)
        (mden_pos hpos (mem_JJ_of_between hyJ hx1J hw.1 hw.2)).le
    have h2 : ∫ w in y..x1, |Pfun a b r w| * mden a b r w ≤ V := by
      have := partial_le_lintegral hcont hyJ hx1J h.le
        (S := SL r₀ r) (fun z hz => ⟨lt_of_lt_of_le hy.1 (EReal.coe_le_coe_iff.2 hz.1.le),
          lt_of_le_of_lt hz.2 hx1.2⟩)
        (fun z hz => mul_nonneg (abs_nonneg _)
          (mden_pos hpos (mem_JJ_of_between hyJ hx1J hz.1.le hz.2)).le)
      rw [← tests_snd_left hr] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hv.ne).1 this
    have h3 : ∫ w in y..x1, mden a b r w ≤ V / c := by
      rw [le_div_iff₀ hcpos]; linarith
    linarith

/-- at a regular endpoint the speed integral is eventually bounded -/
lemma reg_bound (_hends : r₀ < r₁) (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) (i : Fin 2)
    (hv : (diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).2 < ∞) :
    ∃ M, ∀ᶠ y in FF r₀ r₁ (if i = 0 then r₀ else r₁), |∫ w in r..y, mden a b r w| ≤ M := by
  have hm := continuousOn_mden hr ha hb hpos
  by_cases hi : i = 0
  · rw [if_pos hi] at hv ⊢
    obtain ⟨M, hM⟩ := reg_bound_left hr ha hb hpos hv
    refine ⟨M, ?_⟩
    filter_upwards [eventually_SL (r₁ := r₁) hr.1] with y hy
    have hyJ := SL_subset hr hy
    have hnn : 0 ≤ ∫ w in y..r, mden a b r w := intervalIntegral.integral_nonneg hy.2.le
      (fun w hw => (mden_pos hpos (mem_JJ_of_between hyJ hr hw.1 hw.2)).le)
    rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg hnn]
    exact hM y hy
  · rw [if_neg hi] at hv ⊢
    obtain ⟨M, hM⟩ := reg_bound_right hr ha hb hpos hv
    refine ⟨M, ?_⟩
    filter_upwards [eventually_SR (r₀ := r₀) hr.2] with y hy
    have hyJ := SR_subset hr hy
    have hnn : 0 ≤ ∫ w in r..y, mden a b r w := intervalIntegral.integral_nonneg hy.1.le
      (fun w hw => (mden_pos hpos (mem_JJ_of_between hr hyJ hw.1 hw.2)).le)
    rw [abs_of_nonneg hnn]
    exact hM y hy

end EKClosed

open EthierKurtz EKAux EKClosed in
theorem solution
    (r₀ r₁ : EReal) (hends : r₀ < r₁)
    (a b : ℝ → ℝ) (r : ℝ)
    (hr : r₀ < (r : EReal) ∧ (r : EReal) < r₁)
    (ha : ContinuousOn a {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hb : ContinuousOn b {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q : Fin 2 → ℝ) :
    IsClosed (boundaryDiffusionGraph r₀ r₁ a b r q) := by
  have hrJ : r ∈ JJ r₀ r₁ := hr
  have ha' : ContinuousOn a (JJ r₀ r₁) := ha
  have hb' : ContinuousOn b (JJ r₀ r₁) := hb
  refine IsSeqClosed.isClosed ?_
  intro u fg hu hlim
  obtain ⟨f, g⟩ := fg
  set fn : ℕ → C(Icc r₀ r₁, ℝ) := fun n => (u n).1 with hfndef
  set gn : ℕ → C(Icc r₀ r₁, ℝ) := fun n => (u n).2 with hgndef
  have hfn : Tendsto fn atTop (𝓝 f) := (continuous_fst.tendsto _).comp hlim
  have hgn : Tendsto gn atTop (𝓝 g) := (continuous_snd.tendsto _).comp hlim
  have hgnorm : Tendsto (fun n => ‖gn n - g‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hgn
  have hmem : ∀ n, (fn n, gn n) ∈ boundaryDiffusionGraph r₀ r₁ a b r q := fun n => hu n
  have hdata := fun n => (mem_iff r₀ r₁ a b r q (fn n) (gn n)).1 (hmem n)
  set Fn : ℕ → ℝ → ℝ := fun n => intervalRealRestriction (fn n) with hFndef
  set Gn : ℕ → ℝ → ℝ := fun n => intervalRealRestriction (gn n) with hGndef
  set F := intervalRealRestriction f with hFdef
  set G := intervalRealRestriction g with hGdef
  have hGc : ContinuousOn G (JJ r₀ r₁) := continuousOn_R g
  have hGnc : ∀ n, ContinuousOn (Gn n) (JJ r₀ r₁) := fun n => continuousOn_R (gn n)
  have hFpt : ∀ y, Tendsto (fun n => Fn n y) atTop (𝓝 (F y)) := tendsto_R_pt hfn
  have hunif : ∀ n, ∀ w, |Gn n w - G w| ≤ ‖gn n - g‖ := fun n w => abs_R_sub_le _ _ w
  have hK : ∀ y ∈ JJ r₀ r₁,
      Tendsto (fun n => Kfun a b r (Gn n) y) atTop (𝓝 (Kfun a b r G y)) := by
    intro y hy
    obtain ⟨C, _, hC⟩ := abs_Kfun_le hrJ ha' hb' hpos hy
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using hgnorm.const_mul C)
    rw [Real.norm_eq_abs, Kfun_sub hrJ ha' hb' hpos (hGnc n) hGc hy]
    exact hC _ ((hGnc n).sub hGc) _ (fun w _ => hunif n w)
  -- interior
  obtain ⟨x2, hx2⟩ := exists_SR hrJ.2
  have hx2J : x2 ∈ JJ r₀ r₁ := SR_subset hrJ hx2
  have hP2 : 0 < Pfun a b r x2 := intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_JJ (continuousOn_pden hrJ ha' hb' hpos) hrJ hx2J)
      (fun _ _ => pden_pos) hx2.1
  set Dr : ℕ → ℝ := fun n => Real.exp (boundaryDriftPrimitive a b r r) * deriv (Fn n) r
    with hDrdef
  have hFn_eq : ∀ n, ∀ y ∈ JJ r₀ r₁,
      Fn n y = Fn n r + Dr n * Pfun a b r y + Kfun a b r (Gn n) y :=
    fun n y hy => F_eq hrJ ha' hb' hpos (hdata n).1 (hdata n).2.1 hy
  set κ := (F x2 - F r - Kfun a b r G x2) / Pfun a b r x2 with hκ
  have hDr : Tendsto Dr atTop (𝓝 κ) := by
    have h1 : ∀ n, (Fn n x2 - Fn n r - Kfun a b r (Gn n) x2) / Pfun a b r x2 = Dr n := by
      intro n
      have := hFn_eq n x2 hx2J
      field_simp
      linarith
    exact ((((hFpt x2).sub (hFpt r)).sub (hK x2 hx2J)).div_const _).congr h1
  have hFrep : ∀ y ∈ JJ r₀ r₁, F y = F r + κ * Pfun a b r y + Kfun a b r G y := by
    intro y hy
    have h1 : Tendsto (fun n => Fn n r + Dr n * Pfun a b r y + Kfun a b r (Gn n) y) atTop
        (𝓝 (F r + κ * Pfun a b r y + Kfun a b r G y)) :=
      ((hFpt r).add (hDr.mul_const _)).add (hK y hy)
    exact tendsto_nhds_unique (hFpt y) (h1.congr (fun n => (hFn_eq n y hy).symm))
  obtain ⟨hFc, hFG⟩ := rev hrJ ha' hb' hpos hGc (F r) κ hFrep
  have hDrF : Real.exp (boundaryDriftPrimitive a b r r) * deriv F r = κ := by
    have h1 := F_eq hrJ ha' hb' hpos hFc hFG hx2J
    have h2 := hFrep x2 hx2J
    have h3 : (Real.exp (boundaryDriftPrimitive a b r r) * deriv F r - κ) * Pfun a b r x2 = 0 := by
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · linarith
  rw [mem_iff]
  refine ⟨hFc, hFG, fun i => ?_⟩
  set e := if i = 0 then r₀ else r₁ with he
  have heI : e ∈ Icc r₀ r₁ := by
    by_cases hi : i = 0
    · rw [he, if_pos hi]; exact ⟨le_rfl, hends.le⟩
    · rw [he, if_neg hi]; exact ⟨hends.le, le_rfl⟩
  set xe : Icc r₀ r₁ := ⟨e, heI⟩ with hxe
  have hNe : (FF r₀ r₁ e).NeBot := FF_neBot hends xe
  have tG : Tendsto G (FF r₀ r₁ e) (𝓝 (g xe)) := tendsto_R g xe
  have tGn : ∀ n, Tendsto (Gn n) (FF r₀ r₁ e) (𝓝 (gn n xe)) := fun n => tendsto_R (gn n) xe
  have hgxe : Tendsto (fun n => gn n xe) atTop (𝓝 (g xe)) :=
    ((continuous_eval_const xe).tendsto _).comp hgn
  refine ⟨fun hu hv => ?_, fun hu hv => ?_⟩
  · have h0 : ∀ n, gn n xe = 0 := fun n =>
      tendsto_nhds_unique (tGn n) (((hdata n).2.2 i).1 hu hv)
    have : g xe = 0 := tendsto_nhds_unique hgxe (by simp only [h0]; exact tendsto_const_nhds)
    rw [← this]; exact tG
  · choose L H htH htL hrel using fun n => ((hdata n).2.2 i).2 hu hv
    have hH : ∀ n, H n = gn n xe := fun n => tendsto_nhds_unique (htH n) (tGn n)
    obtain ⟨M, hM⟩ := reg_bound hends hrJ ha' hb' hpos i hv
    set Dn : ℕ → ℝ → ℝ := fun n y => Real.exp (boundaryDriftPrimitive a b r y) * deriv (Fn n) y
      with hDndef
    set D : ℝ → ℝ := fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv F y with hDdef
    have hDn : ∀ n, ∀ y ∈ JJ r₀ r₁, Dn n y = Dr n + Ifun a b r (Gn n) y :=
      fun n y hy => D_eq hrJ ha' hb' hpos (hdata n).1 (hdata n).2.1 hy
    have hD : ∀ y ∈ JJ r₀ r₁, D y = κ + Ifun a b r G y := fun y hy => by
      rw [← hDrF]; exact D_eq hrJ ha' hb' hpos hFc hFG hy
    set Q : ℝ → Prop := fun y => |∫ w in r..y, mden a b r w| ≤ M ∧ y ∈ JJ r₀ r₁ with hQ
    have hQev : ∀ᶠ y in FF r₀ r₁ e, Q y := hM.and (JJ_mem_FF r₀ r₁ e)
    set bn : ℕ → ℝ := fun n => |Dr n - κ| + ‖gn n - g‖ * M with hbn
    have hbound : ∀ n y, Q y → |Dn n y - D y| ≤ bn n := by
      intro n y hy
      rw [hDn n y hy.2, hD y hy.2]
      have h1 := abs_Ifun_le (H := fun w => Gn n w - G w) hrJ ha' hb' hpos ((hGnc n).sub hGc)
        (fun w _ => hunif n w) hy.2
      rw [← Ifun_sub hrJ ha' hb' hpos (hGnc n) hGc hy.2] at h1
      calc |Dr n + Ifun a b r (Gn n) y - (κ + Ifun a b r G y)|
          = |(Dr n - κ) + (Ifun a b r (Gn n) y - Ifun a b r G y)| := by ring_nf
        _ ≤ |Dr n - κ| + |Ifun a b r (Gn n) y - Ifun a b r G y| := abs_add_le _ _
        _ ≤ |Dr n - κ| + ‖gn n - g‖ * M := by
          gcongr
          exact le_trans h1 (mul_le_mul_of_nonneg_left hy.1 (norm_nonneg _))
    have hbnt : Tendsto bn atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => |Dr n - κ|) atTop (𝓝 0) := by
        have := (hDr.sub_const κ).abs; simpa using this
      simpa using h1.add (hgnorm.mul_const M)
    have hunifD : TendstoUniformlyOnFilter Dn D atTop (FF r₀ r₁ e) := by
      rw [Metric.tendstoUniformlyOnFilter_iff]
      intro ε hε
      rw [Filter.eventually_prod_iff]
      refine ⟨fun n => bn n < ε, hbnt.eventually (gt_mem_nhds hε), Q, hQev, ?_⟩
      intro n hn y hy
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt (hbound n y hy) hn
    have hLc : CauchySeq L := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hbnt.eventually (gt_mem_nhds
        (show (0 : ℝ) < ε / 4 by linarith)))
      refine ⟨N, fun n hn => ?_⟩
      have e1 := (htL n).eventually (Metric.ball_mem_nhds (L n) (show (0 : ℝ) < ε / 8 by linarith))
      have e2 := (htL N).eventually (Metric.ball_mem_nhds (L N) (show (0 : ℝ) < ε / 8 by linarith))
      obtain ⟨y, hy1, hy2, hyQ⟩ := (e1.and (e2.and hQev)).exists
      have b1 := hbound n y hyQ
      have b2 := hbound N y hyQ
      have c1 := hN n hn
      have c2 := hN N le_rfl
      simp only [Metric.mem_ball, Real.dist_eq] at hy1 hy2
      rw [Real.dist_eq]
      have : |L n - L N| ≤ |Dn n y - L n| + |Dn n y - D y| + |Dn N y - D y| + |Dn N y - L N| := by
        calc |L n - L N| = |-(Dn n y - L n) + (Dn n y - D y) - (Dn N y - D y) + (Dn N y - L N)| := by
              ring_nf
          _ ≤ |-(Dn n y - L n) + (Dn n y - D y) - (Dn N y - D y)| + |Dn N y - L N| := abs_add_le _ _
          _ ≤ |-(Dn n y - L n) + (Dn n y - D y)| + |Dn N y - D y| + |Dn N y - L N| := by
              gcongr; exact abs_sub _ _
          _ ≤ |-(Dn n y - L n)| + |Dn n y - D y| + |Dn N y - D y| + |Dn N y - L N| := by
              gcongr; exact abs_add_le _ _
          _ = _ := by rw [abs_neg]
      linarith
    obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hLc
    have hDℓ : Tendsto D (FF r₀ r₁ e) (𝓝 ℓ) :=
      hunifD.tendsto_of_eventually_tendsto (Eventually.of_forall htL) hℓ
    refine ⟨ℓ, g xe, tG, hDℓ, ?_⟩
    have t1 : Tendsto (fun n => q i * H n) atTop (𝓝 (q i * g xe)) := by
      have := hgxe.const_mul (q i)
      exact this.congr (fun n => by rw [hH n])
    have t2 : Tendsto (fun n => q i * H n) atTop
        (𝓝 ((if i = 0 then 1 else -1) * (1 - q i) * ℓ)) :=
      (hℓ.const_mul _).congr (fun n => (hrel n).symm)
    exact tendsto_nhds_unique t1 t2
