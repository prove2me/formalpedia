-- Prove2me | solution 1 for EthierKurtz.flat_ends_dense
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:59:37.426044+00:00
-- url     : https://prove2.me/submissions/649f8f0d-3b32-4e5b-8a17-74bde8a02f2f

import Mathlib

open Filter Set
open scoped Topology

namespace EKFlat

lemma coe_max' (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) :=
  EReal.coe_strictMono.monotone.map_max

lemma coe_min' (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) :=
  EReal.coe_strictMono.monotone.map_min

/-- clamp an extended real into `[c, d]` and read it as a real -/
noncomputable def κ (c d : ℝ) (z : EReal) : ℝ := (max (c : EReal) (min (d : EReal) z)).toReal

lemma clamp_ne_bot (c d : ℝ) (z : EReal) : max (c : EReal) (min (d : EReal) z) ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (le_max_left _ _)

lemma clamp_ne_top (c d : ℝ) (z : EReal) : max (c : EReal) (min (d : EReal) z) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (EReal.coe_ne_top (max c d))
  apply max_le
  · exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
  · exact le_trans (min_le_left _ _) (EReal.coe_le_coe_iff.2 (le_max_right _ _))

lemma κ_coe (c d : ℝ) (z : EReal) : ((κ c d z : ℝ) : EReal) = max (c : EReal) (min (d : EReal) z) :=
  EReal.coe_toReal (clamp_ne_top c d z) (clamp_ne_bot c d z)

lemma κ_of_le {c d : ℝ} {z : EReal} (hz : z ≤ c) : κ c d z = c := by
  have : max (c : EReal) (min (d : EReal) z) = c :=
    max_eq_left (le_trans (min_le_right _ _) hz)
  unfold κ; rw [this]; rfl

lemma κ_of_ge {c d : ℝ} (hcd : c ≤ d) {z : EReal} (hz : (d : EReal) ≤ z) : κ c d z = d := by
  have : max (c : EReal) (min (d : EReal) z) = d := by
    rw [min_eq_left hz]; exact max_eq_right (EReal.coe_le_coe_iff.2 hcd)
  unfold κ; rw [this]; rfl

lemma κ_real (c d y : ℝ) : κ c d y = max c (min d y) := by
  have := κ_coe c d y
  have h2 : ((max c (min d y) : ℝ) : EReal) = max (c : EReal) (min (d : EReal) (y : EReal)) := by
    rw [coe_max', coe_min']
  exact EReal.coe_injective (this.trans h2.symm)

lemma κ_le_of_le {c d c1 : ℝ} (hc : c ≤ c1) {z : EReal} (hz : z ≤ c1) : κ c d z ≤ c1 := by
  rw [← EReal.coe_le_coe_iff, κ_coe]
  exact max_le (EReal.coe_le_coe_iff.2 hc) (le_trans (min_le_right _ _) hz)

lemma ge_κ_of_ge {c d d1 : ℝ} (hd : d1 ≤ d) (hcd : c ≤ d) {z : EReal} (hz : (d1 : EReal) ≤ z) :
    d1 ≤ κ c d z := by
  rw [← EReal.coe_le_coe_iff, κ_coe]
  refine le_trans ?_ (le_max_right _ _)
  exact le_min (EReal.coe_le_coe_iff.2 hd) hz

lemma continuous_κ (c d : ℝ) : Continuous (κ c d) := by
  have h1 : Continuous fun z : EReal => max (c : EReal) (min (d : EReal) z) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact EReal.continuousOn_toReal.comp_continuous h1
    (fun z => by simp [clamp_ne_bot, clamp_ne_top])

/-- the predicate defining the subalgebra -/
def Pflat (r₀ r₁ : EReal) (h : C(Icc r₀ r₁, ℝ)) : Prop :=
  ∃ (φ : ℝ → ℝ) (c d : ℝ), r₀ < (c : EReal) ∧ c ≤ d ∧ (d : EReal) < r₁ ∧ ContDiff ℝ 2 φ ∧
    (∀ y, y ≤ c → φ y = φ c) ∧ (∀ y, d ≤ y → φ y = φ d) ∧ ∀ x, h x = φ (κ c d x.1)

/-- re-clamping to a larger window does not change the function -/
lemma reclamp {φ : ℝ → ℝ} {c d c1 d1 : ℝ} (hc : c ≤ c1) (hcd1 : c1 ≤ d1) (hd : d1 ≤ d)
    (h1 : ∀ y, y ≤ c1 → φ y = φ c1) (h2 : ∀ y, d1 ≤ y → φ y = φ d1) (z : EReal) :
    φ (κ c1 d1 z) = φ (κ c d z) := by
  have hcd : c ≤ d := le_trans hc (le_trans hcd1 hd)
  by_cases hz1 : z ≤ c1
  · rw [κ_of_le hz1, h1 _ (κ_le_of_le hc hz1)]
  by_cases hz2 : (d1 : EReal) ≤ z
  · rw [κ_of_ge hcd1 hz2, h2 _ (ge_κ_of_ge hd hcd hz2)]
  push Not at hz1 hz2
  -- z is a real strictly between c1 and d1
  have hzb : z ≠ ⊥ := ne_bot_of_gt hz1
  have hzt : z ≠ ⊤ := ne_top_of_lt hz2
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, z = t := ⟨z.toReal, (EReal.coe_toReal hzt hzb).symm⟩
  have ht1 : c1 < t := EReal.coe_lt_coe_iff.1 hz1
  have ht2 : t < d1 := EReal.coe_lt_coe_iff.1 hz2
  rw [κ_real, κ_real]
  congr 1
  rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
    max_eq_right (by linarith)]

lemma Pflat_widen {r₀ r₁ : EReal} {h : C(Icc r₀ r₁, ℝ)} (hP : Pflat r₀ r₁ h) (c' d' : ℝ)
    (hc' : r₀ < (c' : EReal)) (hd' : (d' : EReal) < r₁) :
    ∃ (φ : ℝ → ℝ) (c d : ℝ), r₀ < (c : EReal) ∧ c ≤ d ∧ (d : EReal) < r₁ ∧ c ≤ c' ∧ d' ≤ d ∧
      ContDiff ℝ 2 φ ∧ (∀ y, y ≤ c → φ y = φ c) ∧ (∀ y, d ≤ y → φ y = φ d) ∧
      ∀ x, h x = φ (κ c d x.1) := by
  obtain ⟨φ, c1, d1, hc1, hcd1, hd1, hφ, h1, h2, hh⟩ := hP
  refine ⟨φ, min c1 c', max d1 d', ?_, ?_, ?_, min_le_right _ _, le_max_right _ _, hφ, ?_, ?_, ?_⟩
  · rw [coe_min']; exact lt_min hc1 hc'
  · exact le_trans (min_le_left _ _) (le_trans hcd1 (le_max_left _ _))
  · rw [coe_max']; exact max_lt hd1 hd'
  · intro y hy
    rw [h1 y (le_trans hy (min_le_left _ _)), h1 _ (min_le_left _ _)]
  · intro y hy
    rw [h2 y (le_trans (le_max_left _ _) hy), h2 _ (le_max_left _ _)]
  · intro x
    rw [hh x]
    exact reclamp (min_le_left _ _) hcd1 (le_max_left _ _) h1 h2 x.1

noncomputable def flatAlg (r₀ r₁ : EReal) (hends : r₀ < r₁) : Subalgebra ℝ C(Icc r₀ r₁, ℝ) where
  carrier := {h | Pflat r₀ r₁ h}
  mul_mem' := by
    intro f g hf hg
    obtain ⟨c0, hc0a, hc0b⟩ := EReal.lt_iff_exists_real_btwn.1 hends
    obtain ⟨φ1, c, d, hc, hcd, hd, -, -, hφ1, h11, h12, hf'⟩ :=
      Pflat_widen hf c0 c0 hc0a hc0b
    obtain ⟨φ2, c2, d2, hc2, hcd2, hd2, hcc, hdd, hφ2, h21, h22, hg'⟩ :=
      Pflat_widen hg c d hc hd
    refine ⟨fun y => φ1 y * φ2 y, c2, d2, hc2, hcd2, hd2, hφ1.mul hφ2, ?_, ?_, ?_⟩
    · intro y hy
      simp only
      rw [h11 y (le_trans hy hcc), h11 c2 hcc, h21 y hy]
    · intro y hy
      simp only
      rw [h12 y (le_trans hdd hy), h12 d2 hdd, h22 y hy]
    · intro x
      simp only [ContinuousMap.mul_apply]
      rw [hf' x, hg' x, reclamp hcc hcd hdd h11 h12 x.1]
  add_mem' := by
    intro f g hf hg
    obtain ⟨c0, hc0a, hc0b⟩ := EReal.lt_iff_exists_real_btwn.1 hends
    obtain ⟨φ1, c, d, hc, hcd, hd, -, -, hφ1, h11, h12, hf'⟩ :=
      Pflat_widen hf c0 c0 hc0a hc0b
    obtain ⟨φ2, c2, d2, hc2, hcd2, hd2, hcc, hdd, hφ2, h21, h22, hg'⟩ :=
      Pflat_widen hg c d hc hd
    refine ⟨fun y => φ1 y + φ2 y, c2, d2, hc2, hcd2, hd2, hφ1.add hφ2, ?_, ?_, ?_⟩
    · intro y hy
      simp only
      rw [h11 y (le_trans hy hcc), h11 c2 hcc, h21 y hy]
    · intro y hy
      simp only
      rw [h12 y (le_trans hdd hy), h12 d2 hdd, h22 y hy]
    · intro x
      simp only [ContinuousMap.add_apply]
      rw [hf' x, hg' x, reclamp hcc hcd hdd h11 h12 x.1]
  algebraMap_mem' := by
    intro t
    obtain ⟨c0, hc0a, hc0b⟩ := EReal.lt_iff_exists_real_btwn.1 hends
    refine ⟨fun _ => t, c0, c0, hc0a, le_rfl, hc0b, contDiff_const, fun _ _ => rfl,
      fun _ _ => rfl, fun x => ?_⟩
    simp [Algebra.algebraMap_eq_smul_one]

lemma separates (r₀ r₁ : EReal) (hends : r₀ < r₁) : (flatAlg r₀ r₁ hends).SeparatesPoints := by
  have key : ∀ x y : Icc r₀ r₁, x.1 < y.1 → ∃ f ∈ (fun f : C(Icc r₀ r₁, ℝ) => (f : Icc r₀ r₁ → ℝ)) ''
      ((flatAlg r₀ r₁ hends : Set C(Icc r₀ r₁, ℝ))), f x ≠ f y := by
    intro x y hxy
    obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 hxy
    obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hs2
    have hst : s < t := EReal.coe_lt_coe_iff.1 ht1
    set φ : ℝ → ℝ := fun z => Real.smoothTransition ((z - s) / (t - s)) with hφ
    have hφ0 : ∀ z, z ≤ s → φ z = 0 := fun z hz =>
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hφ1 : ∀ z, t ≤ z → φ z = 1 := fun z hz =>
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
    let f : C(Icc r₀ r₁, ℝ) := ⟨fun x => φ (κ s t x.1),
      (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _)).comp
        ((continuous_κ s t).comp continuous_subtype_val)⟩
    refine ⟨f, ⟨f, ⟨φ, s, t, lt_of_le_of_lt x.2.1 hs1, hst.le, lt_of_lt_of_le ht2 y.2.2,
      ?_, fun z hz => by rw [hφ0 z hz, hφ0 s le_rfl], fun z hz => by rw [hφ1 z hz, hφ1 t le_rfl],
      fun x => rfl⟩, rfl⟩, ?_⟩
    · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    · show φ (κ s t x.1) ≠ φ (κ s t y.1)
      rw [κ_of_le hs1.le, κ_of_ge hst.le (le_of_lt ht2), hφ0 s le_rfl, hφ1 t le_rfl]
      norm_num
  intro x y hne
  rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext h)) with h | h
  · exact key x y h
  · obtain ⟨f, hf, hfne⟩ := key y x h
    exact ⟨f, hf, hfne.symm⟩

end EKFlat

open EKFlat in
theorem solution (r₀ r₁ : EReal) (hends : r₀ < r₁)
    (h : C(Set.Icc r₀ r₁, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (h' : C(Set.Icc r₀ r₁, ℝ)) (φ : ℝ → ℝ) (c d : ℝ),
      r₀ < (c : EReal) ∧ c ≤ d ∧ (d : EReal) < r₁ ∧ ContDiff ℝ 2 φ ∧
      (∀ y, y ≤ c → φ y = φ c) ∧ (∀ y, d ≤ y → φ y = φ d) ∧
      (∀ x : Set.Icc r₀ r₁, x.1 ≤ (c : EReal) → h' x = φ c) ∧
      (∀ x : Set.Icc r₀ r₁, (d : EReal) ≤ x.1 → h' x = φ d) ∧
      (∀ (y : ℝ) (hy : (y : EReal) ∈ Set.Icc r₀ r₁), h' ⟨y, hy⟩ = φ y) ∧
      ‖h' - h‖ < ε := by
  obtain ⟨⟨g, hg⟩, hgh⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (flatAlg r₀ r₁ hends) (separates r₀ r₁ hends) h ε hε
  obtain ⟨φ, c, d, hc, hcd, hd, hφ, h1, h2, hgφ⟩ := hg
  refine ⟨g, φ, c, d, hc, hcd, hd, hφ, h1, h2, fun x hx => ?_, fun x hx => ?_, fun y hy => ?_, hgh⟩
  · rw [hgφ x, κ_of_le hx]
  · rw [hgφ x, κ_of_ge hcd hx]
  · rw [hgφ, κ_real]
    by_cases hyc : y ≤ c
    · rw [min_eq_right (le_trans hyc hcd), max_eq_left hyc, h1 y hyc]
    by_cases hyd : d ≤ y
    · rw [min_eq_left hyd, max_eq_right hcd, h2 y hyd]
    push Not at hyc hyd
    rw [min_eq_right hyd.le, max_eq_right hyc.le]
