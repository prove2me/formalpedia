-- Prove2me | solution 1 for EthierKurtz.SMI.coupling_of_fidi_modulus_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:51:35.944689+00:00
-- url     : https://prove2.me/submissions/bb4a47ba-16f3-4e6d-a118-f3bf0e7628c8

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_17.hex_fa.Def_Reiman84_QueueLength_Paths
import Theorems.hex_e6.hex_62.Thm_Reiman84_QueueLength_weakConvD_of_fdd_and_modulus
import Theorems.hex_a6.hex_7a.Thm_ManyServerQED_Scheduling_unit_interval_coupling_lift

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction

namespace EthierKurtz.SMI.CouplingTailAux

noncomputable def cm (t : ℝ) : ℝ := t / (1 + |t|)
noncomputable def wt (t : ℝ) : ℝ := (1 + |t|) ^ 2
noncomputable def ui (s : ℝ) : ℝ := max s 0 / (1 - max s 0)
noncomputable def gi (s : ℝ) : ℝ≥0 := Real.toNNReal (ui s)
noncomputable def comp (f : ℝ≥0 → ℝ) (s : ℝ) : ℝ :=
  if s < 1 then (1 - max s 0) ^ 2 * f (gi s) else 0

lemma cm_continuous : Continuous cm := by
  unfold cm
  exact continuous_id.div (continuous_const.add continuous_abs)
    (fun x => by positivity)

lemma wt_continuous : Continuous wt := by
  unfold wt; fun_prop

lemma cm_of_nonneg {t : ℝ} (ht : 0 ≤ t) : cm t = t / (1 + t) := by
  simp [cm, abs_of_nonneg ht]

lemma cm_strictMonoOn : StrictMonoOn cm (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  rw [cm_of_nonneg ha, cm_of_nonneg hb, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma cm_mem {t : ℝ} (ht : 0 ≤ t) : cm t ∈ Ico 0 1 := by
  rw [cm_of_nonneg ht]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

lemma ui_of_mem {s : ℝ} (hs0 : 0 ≤ s) : ui s = s / (1 - s) := by
  simp [ui, max_eq_left hs0]

lemma gi_coe {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : (gi s : ℝ) = s / (1 - s) := by
  rw [gi, ui_of_mem hs0, Real.coe_toNNReal _ (div_nonneg hs0 (by linarith))]

lemma comp_eq (f : ℝ≥0 → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    comp f s = (1 - s) ^ 2 * f (gi s) := by
  simp [comp, hs1, max_eq_left hs0]

lemma one_sub_eq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : 1 - s = 1 / (1 + (gi s : ℝ)) := by
  rw [gi_coe hs0 hs1]
  have : (1 - s) ≠ 0 := by linarith
  field_simp
  ring

lemma comp_eq' (f : ℝ≥0 → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    comp f s = f (gi s) / (1 + (gi s : ℝ)) ^ 2 := by
  rw [comp_eq f hs0 hs1, one_sub_eq hs0 hs1]
  field_simp

lemma gi_cm {t : ℝ} (ht : 0 ≤ t) : gi (cm t) = t.toNNReal := by
  rw [gi, cm_of_nonneg ht, ui_of_mem (by positivity)]
  congr 1
  have : (1 + t) ≠ 0 := by linarith
  field_simp
  ring

lemma wt_comp_cm (f : ℝ≥0 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    wt t * comp f (cm t) = f t.toNNReal := by
  obtain ⟨h0, h1⟩ := cm_mem ht
  rw [comp_eq f h0 h1, gi_cm ht, wt, abs_of_nonneg ht, cm_of_nonneg ht]
  have : (1 + t) ≠ 0 := by linarith
  field_simp
  ring

lemma ui_continuousOn : ContinuousOn ui (Iio 1) := by
  unfold ui
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  simp only [mem_Iio] at hx
  have : max x 0 < 1 := max_lt hx one_pos
  linarith

lemma gi_continuousAt {s : ℝ} (hs : s < 1) : ContinuousAt gi s := by
  have : ContinuousAt ui s := ui_continuousOn.continuousAt (Iio_mem_nhds hs)
  exact continuous_real_toNNReal.continuousAt.comp this

lemma ui_le_ui {s s' : ℝ} (hs0 : 0 ≤ s) (hss : s ≤ s') (hs' : s' < 1) : ui s ≤ ui s' := by
  rw [ui_of_mem hs0, ui_of_mem (hs0.trans hss)]
  exact div_le_div₀ (by linarith) hss (by linarith) (by linarith)

lemma ui_lt_ui {s s' : ℝ} (hs0 : 0 ≤ s) (hss : s < s') (hs' : s' < 1) : ui s < ui s' := by
  rw [ui_of_mem hs0, ui_of_mem (hs0.trans hss.le), div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma gi_le_gi {s s' : ℝ} (hs0 : 0 ≤ s) (hss : s ≤ s') (hs' : s' < 1) : gi s ≤ gi s' :=
  Real.toNNReal_le_toNNReal (ui_le_ui hs0 hss hs')

lemma gi_lt_gi {s s' : ℝ} (hs0 : 0 ≤ s) (hss : s < s') (hs' : s' < 1) : gi s < gi s' := by
  have h1 := ui_lt_ui hs0 hss hs'
  have h2 : 0 < ui s' := by
    rw [ui_of_mem (hs0.trans hss.le)]; exact div_pos (by linarith) (by linarith)
  exact (Real.toNNReal_lt_toNNReal_iff h2).2 h1

lemma gi_tendsto_atTop : Tendsto gi (𝓝[Ico 0 1] 1) atTop := by
  rw [tendsto_atTop]
  intro b
  have hb := cm_mem b.coe_nonneg
  have hmem : Ioo (cm b) 1 ∈ 𝓝[Ico 0 1] (1 : ℝ) :=
    nhdsWithin_mono _ (fun x hx => hx.2) (Ioo_mem_nhdsLT hb.2)
  filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs'
  have := gi_le_gi hb.1 hs.1.le hs.2
  rwa [gi_cm b.coe_nonneg, Real.toNNReal_coe] at this

/-- `H f u = f u / (1+u)^2`. -/
lemma comp_tendsto_one (f : ℝ≥0 → ℝ)
    (hg : Tendsto (fun t : ℝ≥0 => f t / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0)) :
    Tendsto (comp f) (𝓝[Ico 0 1] 1) (𝓝 0) := by
  have := hg.comp gi_tendsto_atTop
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [comp_eq' f hs.1 hs.2]


lemma comp_rc (f : ℝ≥0 → ℝ) (hr : ∀ t, ContinuousWithinAt f (Ici t) t) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : ContinuousWithinAt (comp f) (Icc s 1) s := by
  obtain ⟨hs0, hs1⟩ := hs
  have hgi : ContinuousWithinAt (fun r => f (gi r)) (Ico s 1) s := by
    refine (hr (gi s)).comp (gi_continuousAt hs1).continuousWithinAt ?_
    intro r hr'
    exact gi_le_gi hs0 hr'.1 hr'.2
  have h1 : ContinuousWithinAt (fun r => (1 - r) ^ 2 * f (gi r)) (Ico s 1) s :=
    ((continuous_const.sub continuous_id).pow 2).continuousWithinAt.mul hgi
  have h2 : ContinuousWithinAt (comp f) (Ico s 1) s :=
    h1.congr (fun r hr' => comp_eq f (hs0.trans hr'.1) hr'.2) (comp_eq f hs0 hs1)
  refine h2.mono_of_mem_nhdsWithin ?_
  have : Icc s 1 ∩ Iio 1 = Ico s 1 := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
    constructor
    · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, c.le⟩, c⟩
  rw [← this]
  exact inter_mem_nhdsWithin _ (Iio_mem_nhds hs1)

lemma comp_ll (f : ℝ≥0 → ℝ) (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto f (𝓝[<] t) (𝓝 a))
    (hg : Tendsto (fun t : ℝ≥0 => f t / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0)) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : ∃ l : ℝ, Tendsto (comp f) (𝓝[Ico 0 t] t) (𝓝 l) := by
  obtain ⟨ht0, ht1⟩ := ht
  rcases ht1.lt_or_eq with ht1 | rfl
  · have hpos : 0 < gi t := by
      have := gi_lt_gi le_rfl ht0 ht1
      exact lt_of_le_of_lt bot_le this
    obtain ⟨a, ha⟩ := hl (gi t) hpos
    refine ⟨(1 - t) ^ 2 * a, ?_⟩
    have hgt : Tendsto gi (𝓝[Ico 0 t] t) (𝓝[<] (gi t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (gi_continuousAt ht1).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact gi_lt_gi hr.1 hr.2 ht1
    have h1 : Tendsto (fun r => (1 - r) ^ 2 * f (gi r)) (𝓝[Ico 0 t] t) (𝓝 ((1 - t) ^ 2 * a)) := by
      refine Tendsto.mul ?_ (ha.comp hgt)
      exact (((continuous_const.sub continuous_id).pow 2).tendsto t).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (comp_eq f hr.1 (hr.2.trans ht1)).symm
  · exact ⟨0, comp_tendsto_one f hg⟩

lemma isCadlag01_comp (f : ℝ≥0 → ℝ) (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto f (𝓝[<] t) (𝓝 a))
    (hg : Tendsto (fun t : ℝ≥0 => f t / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0)) :
    Reiman84.QueueLength.IsCadlag01 (fun s => fun _ : Fin 1 => comp f s) := by
  refine ⟨fun t ht => continuousWithinAt_pi.2 (fun _ => comp_rc f hr ht), fun t ht => ?_⟩
  obtain ⟨l, hl'⟩ := comp_ll f hl hg ht
  exact ⟨fun _ => l, tendsto_pi_nhds.2 (fun _ => hl')⟩

lemma comp_continuousOn (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hg : Tendsto (fun t : ℝ≥0 => f t / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0)) :
    ContinuousOn (fun s => fun _ : Fin 1 => comp f s) (Icc 0 1) := by
  refine continuousOn_pi.2 (fun _ => ?_)
  intro s hs
  rcases hs.2.lt_or_eq with hs1 | rfl
  · have hc : ContinuousOn (fun r => (1 - max r 0) ^ 2 * f (gi r)) (Iio 1) := by
      intro r hr
      exact (((continuous_const.sub (continuous_id.max continuous_const)).pow 2).continuousAt.mul
        (hf.continuousAt.comp (gi_continuousAt hr))).continuousWithinAt
    have hc' : ContinuousOn (comp f) (Iio 1) :=
      hc.congr (fun r hr => by simp [comp, show r < 1 from hr])
    exact (hc'.continuousAt (Iio_mem_nhds hs1)).continuousWithinAt
  · rw [← Ico_insert_right zero_le_one, continuousWithinAt_insert_self]
    have : comp f 1 = 0 := by simp [comp]
    rw [ContinuousWithinAt, this]
    exact comp_tendsto_one f hg

lemma gi_le_of_le_cm {s : ℝ} (T : ℝ≥0) (hs0 : 0 ≤ s) (hs : s ≤ cm T) : gi s ≤ T := by
  have hT := cm_mem T.coe_nonneg
  have := gi_le_gi hs0 hs hT.2
  rwa [gi_cm T.coe_nonneg, Real.toNNReal_coe] at this

lemma le_gi_of_cm_le {s : ℝ} (T : ℝ≥0) (hs : cm T ≤ s) (hs1 : s < 1) : T ≤ gi s := by
  have hT := cm_mem T.coe_nonneg
  have := gi_le_gi hT.1 hs hs1
  rwa [gi_cm T.coe_nonneg, Real.toNNReal_coe] at this

lemma gi_lip {s s' : ℝ} (T : ℝ≥0) (hs0 : 0 ≤ s) (hss : s ≤ s') (hs' : s' ≤ cm T) :
    (gi s' : ℝ) - gi s ≤ (1 + (T : ℝ)) ^ 2 * (s' - s) := by
  have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  rw [cm_of_nonneg hT0, le_div_iff₀ (by linarith)] at hs'
  have e1 : 1 ≤ (1 + (T : ℝ)) * (1 - s') := by nlinarith
  have e2 : 1 ≤ (1 + (T : ℝ)) * (1 - s) := by nlinarith
  have hs1' : s' < 1 := by
    by_contra h; push Not at h; nlinarith
  rw [gi_coe (hs0.trans hss) hs1', gi_coe hs0 (by linarith),
    div_sub_div _ _ (by linarith) (by linarith), div_le_iff₀ (by nlinarith)]
  have e3 : 1 ≤ ((1 + (T : ℝ)) * (1 - s')) * ((1 + (T : ℝ)) * (1 - s)) := by nlinarith
  nlinarith

lemma chain_bound (f : ℝ≥0 → ℝ) (hf0 : f 0 = 0) {d : ℝ} (hd : 0 < d) (T : ℝ≥0)
    (hm : ∀ s ≤ T, ∀ t ≤ T, |(s : ℝ) - t| ≤ d → |f s - f t| < 1) :
    ∀ k : ℕ, ∀ u ≤ T, (u : ℝ) ≤ k * d → |f u| ≤ k := by
  intro k
  induction k with
  | zero =>
    intro u _ hu
    have : u = 0 := by
      have : (u : ℝ) ≤ 0 := by simpa using hu
      exact le_antisymm (by exact_mod_cast this) bot_le
    simp [this, hf0]
  | succ k ih =>
    intro u huT hu
    push_cast at hu ⊢
    by_cases h : (u : ℝ) ≤ k * d
    · have := ih u huT h; linarith
    · push Not at h
      set u' : ℝ≥0 := Real.toNNReal ((u : ℝ) - d) with hu'def
      have hu0 : (0 : ℝ) ≤ u := u.coe_nonneg
      have hu'u : u' ≤ u := by
        rw [hu'def, Real.toNNReal_le_iff_le_coe]; linarith
      have hk0 : (0 : ℝ) ≤ k * d := by positivity
      have hu'k : (u' : ℝ) ≤ k * d := by
        rw [hu'def, Real.coe_toNNReal']; exact max_le (by linarith) hk0
      have hd' : |(u : ℝ) - u'| ≤ d := by
        rw [hu'def, Real.coe_toNNReal', abs_le]
        constructor
        · have : max ((u : ℝ) - d) 0 ≤ u + d := max_le (by linarith) (by linarith)
          linarith
        · have := le_max_left ((u : ℝ) - d) 0; linarith
      have h1 := ih u' (hu'u.trans huT) hu'k
      have h2 := hm u huT u' (hu'u.trans huT) hd'
      have h3 := abs_sub_abs_le_abs_sub (f u) (f u')
      linarith

lemma sup_bound (f : ℝ≥0 → ℝ) (hf0 : f 0 = 0) {d : ℝ} (hd : 0 < d) (T : ℝ≥0)
    (hm : ∀ s ≤ T, ∀ t ≤ T, |(s : ℝ) - t| ≤ d → |f s - f t| < 1) :
    ∀ u ≤ T, |f u| ≤ (⌈(T : ℝ) / d⌉₊ : ℝ) := by
  intro u hu
  refine chain_bound f hf0 hd T hm _ u hu ?_
  have h1 : (u : ℝ) ≤ T := by exact_mod_cast hu
  have h2 : (T : ℝ) / d ≤ ⌈(T : ℝ) / d⌉₊ := Nat.le_ceil _
  rw [div_le_iff₀ hd] at h2
  linarith

lemma tail_small (f : ℝ≥0 → ℝ) {ε : ℝ} (hε : 0 < ε) (U : ℝ≥0)
    (ht : ∀ t, U ≤ t → |f t| < ε / 4 * (1 + (t : ℝ)) ^ 2) {r : ℝ} (hr : cm U ≤ r)
    (hr1 : r ≤ 1) : |comp f r| < ε / 4 := by
  rcases hr1.lt_or_eq with hr1 | rfl
  · have hr0 : 0 ≤ r := (cm_mem U.coe_nonneg).1.trans hr
    rw [comp_eq' f hr0 hr1, abs_div, div_lt_iff₀ (by positivity),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + (gi r : ℝ)) ^ 2)]
    exact ht _ (le_gi_of_cm_le U hr hr1)
  · simp [comp]; linarith

noncomputable def dl (ε : ℝ) (U : ℝ≥0) (d₁ d₂ : ℝ) : ℝ :=
  min (cm ((U : ℝ) + 1) - cm U)
    (min (d₂ / (1 + ((U : ℝ) + 1)) ^ 2) (ε / (8 * ((⌈((U : ℝ) + 1) / d₁⌉₊ : ℝ) + 1))))

lemma dl_pos {ε : ℝ} (hε : 0 < ε) (U : ℝ≥0) {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) :
    0 < dl ε U d₁ d₂ := by
  have h0 : (0 : ℝ) ≤ U := U.coe_nonneg
  have : cm U < cm ((U : ℝ) + 1) :=
    cm_strictMonoOn (show (U : ℝ) ∈ Ici 0 from h0) (show (U : ℝ) + 1 ∈ Ici 0 by
      simp only [mem_Ici]; linarith) (by linarith)
  refine lt_min (by linarith) (lt_min (by positivity) (by positivity))

lemma path_mod_core (f : ℝ≥0 → ℝ) (hf0 : f 0 = 0) {ε : ℝ} (hε : 0 < ε) (U : ℝ≥0)
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ht : ∀ t, U ≤ t → |f t| < ε / 4 * (1 + (t : ℝ)) ^ 2)
    (hm1 : ∀ s ≤ U + 1, ∀ t ≤ U + 1, |(s : ℝ) - t| ≤ d₁ → |f s - f t| < 1)
    (hm2 : ∀ s ≤ U + 1, ∀ t ≤ U + 1, |(s : ℝ) - t| ≤ d₂ → |f s - f t| < ε / 2)
    {s s' : ℝ} (hs0 : 0 ≤ s) (hss : s ≤ s') (hs'1 : s' ≤ 1) (hd : s' - s ≤ dl ε U d₁ d₂) :
    |comp f s - comp f s'| < ε := by
  have hU1 : ((U + 1 : ℝ≥0) : ℝ) = (U : ℝ) + 1 := by push_cast; ring
  set M : ℝ := (⌈((U : ℝ) + 1) / d₁⌉₊ : ℝ) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hM : ∀ u ≤ U + 1, |f u| ≤ M := by
    have := sup_bound f hf0 hd₁ (U + 1) hm1
    rwa [hU1] at this
  by_cases hsU : cm U ≤ s
  · have h1 := tail_small f hε U ht hsU (by linarith)
    have h2 := tail_small f hε U ht (hsU.trans hss) hs'1
    calc |comp f s - comp f s'| ≤ |comp f s| + |comp f s'| := abs_sub _ _
      _ < ε := by linarith
  · push Not at hsU
    have hd1 : s' - s ≤ cm ((U : ℝ) + 1) - cm U := hd.trans (min_le_left _ _)
    have hd2 : s' - s ≤ d₂ / (1 + ((U : ℝ) + 1)) ^ 2 :=
      hd.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hd3 : s' - s ≤ ε / (8 * (M + 1)) :=
      hd.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hgap : s' ≤ cm ((U + 1 : ℝ≥0) : ℝ) := by rw [hU1]; linarith
    have hT := cm_mem (U + 1 : ℝ≥0).coe_nonneg
    have hs'1' : s' < 1 := hgap.trans_lt hT.2
    rw [comp_eq f hs0 (by linarith), comp_eq f (hs0.trans hss) hs'1']
    have hg1 : gi s ≤ U + 1 := gi_le_of_le_cm (U + 1) hs0 (by linarith)
    have hg2 : gi s' ≤ U + 1 := gi_le_of_le_cm (U + 1) (hs0.trans hss) hgap
    have hlip := gi_lip (U + 1) hs0 hss hgap
    rw [hU1] at hlip
    have hgs : gi s ≤ gi s' := gi_le_gi hs0 hss hs'1'
    have hdist : |(gi s : ℝ) - gi s'| ≤ d₂ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hgs))]
      calc _ ≤ (1 + ((U : ℝ) + 1)) ^ 2 * (s' - s) := hlip
        _ ≤ (1 + ((U : ℝ) + 1)) ^ 2 * (d₂ / (1 + ((U : ℝ) + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
        _ = d₂ := by
          have : (1 + ((U : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
          field_simp
    have hA := hm2 _ hg1 _ hg2 hdist
    have hB := hM _ hg2
    have ha0 : 0 ≤ (1 - s) ^ 2 := sq_nonneg _
    have ha1 : (1 - s) ^ 2 ≤ 1 := by nlinarith
    have hab : |(1 - s) ^ 2 - (1 - s') ^ 2| ≤ 2 * (s' - s) := by
      have e : (1 - s) ^ 2 - (1 - s') ^ 2 = (s' - s) * (2 - s - s') := by ring
      rw [e, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      nlinarith
    have hδ : 2 * M * (s' - s) ≤ ε / 4 := by
      rw [le_div_iff₀ (by positivity)] at hd3
      nlinarith
    calc |(1 - s) ^ 2 * f (gi s) - (1 - s') ^ 2 * f (gi s')|
        = |(1 - s) ^ 2 * (f (gi s) - f (gi s')) + f (gi s') * ((1 - s) ^ 2 - (1 - s') ^ 2)| := by
          congr 1; ring
      _ ≤ |(1 - s) ^ 2 * (f (gi s) - f (gi s'))| + |f (gi s') * ((1 - s) ^ 2 - (1 - s') ^ 2)| :=
          abs_add_le _ _
      _ = (1 - s) ^ 2 * |f (gi s) - f (gi s')| + |f (gi s')| * |(1 - s) ^ 2 - (1 - s') ^ 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha0]
      _ ≤ 1 * |f (gi s) - f (gi s')| + M * (2 * (s' - s)) :=
          add_le_add (mul_le_mul_of_nonneg_right ha1 (abs_nonneg _))
            (mul_le_mul hB hab (abs_nonneg _) hM0)
      _ < ε := by nlinarith

lemma path_mod (f : ℝ≥0 → ℝ) (hf0 : f 0 = 0) {ε : ℝ} (hε : 0 < ε) (U : ℝ≥0)
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (ht : ∀ t, U ≤ t → |f t| < ε / 4 * (1 + (t : ℝ)) ^ 2)
    (hm1 : ∀ s ≤ U + 1, ∀ t ≤ U + 1, |(s : ℝ) - t| ≤ d₁ → |f s - f t| < 1)
    (hm2 : ∀ s ≤ U + 1, ∀ t ≤ U + 1, |(s : ℝ) - t| ≤ d₂ → |f s - f t| < ε / 2)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hd : |s - s'| ≤ dl ε U d₁ d₂) : |comp f s - comp f s'| < ε := by
  rcases le_total s s' with h | h
  · rw [abs_sub_comm] at hd
    exact path_mod_core f hf0 hε U hd₁ hd₂ ht hm1 hm2 hs.1 h hs'.2
      (by rwa [abs_of_nonneg (by linarith)] at hd)
  · rw [abs_sub_comm]
    exact path_mod_core f hf0 hε U hd₁ hd₂ ht hm1 hm2 hs'.1 h hs.2
      (by rwa [abs_of_nonneg (by linarith)] at hd)

lemma comp_measurable {Ω : Type} [MeasurableSpace Ω] (Y : ℝ≥0 → Ω → ℝ)
    (hY : ∀ t, Measurable (Y t)) (r : ℝ) : Measurable (fun ω => comp (fun t => Y t ω) r) := by
  unfold comp
  split_ifs
  · exact (hY _).const_mul _
  · exact measurable_const

lemma onUnit_measurable {Ω : Type} [MeasurableSpace Ω] (Y : ℝ≥0 → Ω → ℝ)
    (hY : ∀ t, Measurable (Y t)) :
    Measurable (fun ω => Reiman84.QueueLength.onUnit
      (fun s => fun _ : Fin 1 => comp (fun t => Y t ω) s)) := by
  refine measurable_pi_lambda _ (fun s => measurable_pi_lambda _ (fun _ => ?_))
  exact comp_measurable Y hY _

lemma comp_split (f : ℝ≥0 → ℝ) (r : ℝ) :
    comp f r = (if r < 1 then (1 - max r 0) ^ 2 else 0) * f (gi r) := by
  unfold comp; split_ifs <;> simp

lemma fidi_part {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → ℝ≥0 → Ω → ℝ) (hmeas : ∀ n t, Measurable (X n t)) (v : ℝ)
    (hfidi : ∀ (q : ℕ) (t : Fin q → ℝ≥0),
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (fun i : Fin q => X n (t i) ω)) atTop
        id (fun _ => P)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q))
          (Matrix.of fun i j : Fin q => v * min (t i : ℝ) (t j))))
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W : ℝ≥0 → Ω' → ℝ) (hWm : ∀ t, Measurable (W t))
    (hWlaw : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → ℝ≥0),
        P'.map (fun ω => WithLp.toLp 2 (fun i : ι => W (t i) ω)) =
          multivariateGaussian (0 : EuclideanSpace ℝ ι)
            (Matrix.of fun i j : ι => v * min (t i : ℝ) (t j)))
    (m : ℕ) (τ : Fin m → ℝ) (f : (Fin m → Fin 1 → ℝ) → ℝ) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (hf : Continuous f) :
    Tendsto (fun n => ∫ ω, f (fun i => (fun _ : Fin 1 => comp (fun t => X n t ω) (τ i))) ∂P)
      atTop (𝓝 (∫ ω, f (fun i => (fun _ : Fin 1 => comp (fun t => W t ω) (τ i))) ∂P')) := by
  classical
  set a : Fin m → ℝ := fun i => if τ i < 1 then (1 - max (τ i) 0) ^ 2 else 0 with ha
  set t : Fin m → ℝ≥0 := fun i => gi (τ i) with ht
  let L : EuclideanSpace ℝ (Fin m) → (Fin m → Fin 1 → ℝ) := fun y i _ => a i * y i
  have hL : Continuous L := continuous_pi fun i => continuous_pi fun _ =>
    continuous_const.mul (PiLp.continuous_apply 2 _ i)
  let F : EuclideanSpace ℝ (Fin m) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (f ∘ L) (hf.comp hL) C
      (fun x => by simpa [Real.norm_eq_abs] using hC (L x))
  have h := (hfidi m t).tendsto
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).1 h F
  simp only [ProbabilityMeasure.coe_mk] at h2
  have hV : ∀ (Y : ℝ≥0 → Ω' → ℝ), (∀ t, Measurable (Y t)) →
      Measurable (fun ω => WithLp.toLp 2 (fun i : Fin m => Y (t i) ω)) := fun Y hY =>
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ (fun i => hY (t i)))
  have hVX : ∀ n, Measurable (fun ω => WithLp.toLp 2 (fun i : Fin m => X n (t i) ω)) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ (fun i => hmeas n (t i)))
  have hlhs : ∀ n, ∫ y, F y ∂(P.map (fun ω => WithLp.toLp 2 (fun i : Fin m => X n (t i) ω))) =
      ∫ ω, f (fun i => (fun _ : Fin 1 => comp (fun t => X n t ω) (τ i))) ∂P := by
    intro n
    rw [integral_map (hVX n).aemeasurable F.continuous.aestronglyMeasurable]
    congr 1; funext ω
    simp only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Function.comp_apply, L]
    congr 1; funext i j
    rw [comp_split]
  have hrhs : ∫ y, F y ∂((multivariateGaussian (0 : EuclideanSpace ℝ (Fin m))
          (Matrix.of fun i j : Fin m => v * min (t i : ℝ) (t j))).map id) =
      ∫ ω, f (fun i => (fun _ : Fin 1 => comp (fun t => W t ω) (τ i))) ∂P' := by
    rw [Measure.map_id, ← hWlaw (Fin m) t,
      integral_map (hV W hWm).aemeasurable F.continuous.aestronglyMeasurable]
    congr 1; funext ω
    simp only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Function.comp_apply, L]
    congr 1; funext i j
    rw [comp_split]
  rw [← hrhs]
  exact h2.congr hlhs

lemma hT_part {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → ℝ≥0 → Ω → ℝ) (hzero : ∀ n ω, X n 0 ω = 0)
    (hmod : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      P {ω | ∃ s ≤ T, ∃ t ≤ T, |(s : ℝ) - t| ≤ d ∧ ε ≤ |X n s ω - X n t ω|} ≤ ENNReal.ofReal η)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ T : ℝ≥0, ∃ N : ℕ, ∀ n, N ≤ n →
      P {ω | ∃ t, T ≤ t ∧ ε * (1 + (t : ℝ)) ^ 2 ≤ |X n t ω|} ≤ ENNReal.ofReal η) :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      P {ω | ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1, |s - t| ≤ δ ∧
        ε ≤ ‖(fun _ : Fin 1 => comp (fun u => X n u ω) s) -
          (fun _ : Fin 1 => comp (fun u => X n u ω) t)‖} ≤ ENNReal.ofReal η := by
  intro ε hε η hη
  obtain ⟨U, N1, hN1⟩ := htail (ε / 4) (by positivity) (η / 3) (by positivity)
  obtain ⟨d₁, hd₁, N2, hN2⟩ := hmod (U + 1) 1 one_pos (η / 3) (by positivity)
  obtain ⟨d₂, hd₂, N3, hN3⟩ := hmod (U + 1) (ε / 2) (by positivity) (η / 3) (by positivity)
  refine ⟨dl ε U d₁ d₂, dl_pos hε U hd₂, max N1 (max N2 N3), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_of_max_le_left hn
  have hn2 : N2 ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn3 : N3 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  set A := {ω | ∃ t, U ≤ t ∧ ε / 4 * (1 + (t : ℝ)) ^ 2 ≤ |X n t ω|} with hAdef
  set B := {ω | ∃ s ≤ U + 1, ∃ t ≤ U + 1, |(s : ℝ) - t| ≤ d₁ ∧ 1 ≤ |X n s ω - X n t ω|}
    with hBdef
  set C := {ω | ∃ s ≤ U + 1, ∃ t ≤ U + 1, |(s : ℝ) - t| ≤ d₂ ∧ ε / 2 ≤ |X n s ω - X n t ω|}
    with hCdef
  have hsub : {ω | ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1, |s - t| ≤ dl ε U d₁ d₂ ∧
        ε ≤ ‖(fun _ : Fin 1 => comp (fun u => X n u ω) s) -
          (fun _ : Fin 1 => comp (fun u => X n u ω) t)‖} ⊆ A ∪ B ∪ C := by
    intro ω hω
    obtain ⟨s, hs, t, ht, hst, hεst⟩ := hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨hA, hB⟩, hC⟩ := hnot
    have hA' : ∀ t, U ≤ t → |X n t ω| < ε / 4 * (1 + (t : ℝ)) ^ 2 := by
      intro t ht
      by_contra h; push Not at h; exact hA ⟨t, ht, h⟩
    have hB' : ∀ s ≤ U + 1, ∀ t ≤ U + 1, |(s : ℝ) - t| ≤ d₁ → |X n s ω - X n t ω| < 1 := by
      intro s hs t ht hst
      by_contra h; push Not at h; exact hB ⟨s, hs, t, ht, hst, h⟩
    have hC' : ∀ s ≤ U + 1, ∀ t ≤ U + 1, |(s : ℝ) - t| ≤ d₂ → |X n s ω - X n t ω| < ε / 2 := by
      intro s hs t ht hst
      by_contra h; push Not at h; exact hC ⟨s, hs, t, ht, hst, h⟩
    have key := path_mod (fun u => X n u ω) (hzero n ω) hε U hd₁ hd₂ hA' hB' hC' hs ht hst
    have e : (fun _ : Fin 1 => comp (fun u => X n u ω) s) -
        (fun _ : Fin 1 => comp (fun u => X n u ω) t) =
        fun _ : Fin 1 => comp (fun u => X n u ω) s - comp (fun u => X n u ω) t := rfl
    rw [e, pi_norm_const, Real.norm_eq_abs] at hεst
    linarith
  calc P _ ≤ P (A ∪ B ∪ C) := measure_mono hsub
    _ ≤ P A + P B + P C :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
        add_le_add (add_le_add (hN1 n hn1) (hN2 n hn2)) (hN3 n hn3)
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end EthierKurtz.SMI.CouplingTailAux

open EthierKurtz.SMI.CouplingTailAux in
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → ℝ≥0 → Ω → ℝ) (hmeas : ∀ n t, Measurable (X n t))
    (hcadlag : ∀ n ω, (∀ t, ContinuousWithinAt (fun s => X n s ω) (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => X n s ω) (𝓝[<] t) (𝓝 a))
    (hzero : ∀ n ω, X n 0 ω = 0)
    (hgrowth : ∀ n, ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => X n t ω / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0))
    (v : ℝ) (hv : 0 ≤ v)
    (hfidi : ∀ (q : ℕ) (t : Fin q → ℝ≥0),
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (fun i : Fin q => X n (t i) ω)) atTop
        id (fun _ => P)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q))
          (Matrix.of fun i j : Fin q => v * min (t i : ℝ) (t j))))
    (hmod : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      P {ω | ∃ s ≤ T, ∃ t ≤ T, |(s : ℝ) - t| ≤ d ∧ ε ≤ |X n s ω - X n t ω|} ≤ ENNReal.ofReal η)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ T : ℝ≥0, ∃ N : ℕ, ∀ n, N ≤ n →
      P {ω | ∃ t, T ≤ t ∧ ε * (1 + (t : ℝ)) ^ 2 ≤ |X n t ω|} ≤ ENNReal.ofReal η)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W : ℝ≥0 → Ω' → ℝ) (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous (fun t => W t ω))
    (hW0 : ∀ ω, W 0 ω = 0)
    (hWg : ∀ ω, Tendsto (fun t : ℝ≥0 => W t ω / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0))
    (hWlaw : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → ℝ≥0),
        P'.map (fun ω => WithLp.toLp 2 (fun i : ι => W (t i) ω)) =
          multivariateGaussian (0 : EuclideanSpace ℝ ι)
            (Matrix.of fun i j : ι => v * min (t i : ℝ) (t j))) :
    BellWilliams2001.ThresholdPolicy.CouplingConverges P P'
      (fun n ω (t : ℝ) => fun _ : Fin 1 => X n t.toNNReal ω)
      (fun ω (t : ℝ) => fun _ : Fin 1 => W t.toNNReal ω) := by
  let Z : ℕ → Ω → ℝ → Fin 1 → ℝ := fun n ω s _ => comp (fun t => X n t ω) s
  let z : Ω' → ℝ → Fin 1 → ℝ := fun ω s _ => comp (fun t => W t ω) s
  have hZm : ∀ n, Measurable (fun ω => Reiman84.QueueLength.onUnit (Z n ω)) :=
    fun n => onUnit_measurable (X n) (hmeas n)
  have hzm : Measurable (fun ω => Reiman84.QueueLength.onUnit (z ω)) := onUnit_measurable W hWm
  have hzc : ∀ ω, ContinuousOn (z ω) (Set.Icc 0 1) :=
    fun ω => comp_continuousOn _ (hWc ω) (hWg ω)
  have hweak : Reiman84.QueueLength.WeakConvD (fun _ : ℕ => P) Z P' z := by
    refine Reiman84.QueueLength.weakConvD_of_fdd_and_modulus (K := 1) (fun _ => P) Z P' z
      (fun _ => inferInstance) inferInstance ?_ ?_ hzc ?_ ?_
    · intro n
      refine ⟨(hZm n).aemeasurable, ?_⟩
      filter_upwards [hgrowth n] with ω hω
      exact isCadlag01_comp _ (hcadlag n ω).1 (hcadlag n ω).2 hω
    · intro t
      exact measurable_pi_lambda _ (fun _ => comp_measurable W hWm t)
    · rintro m τ - f ⟨C, hC⟩ ⟨L, hL⟩
      exact fidi_part P X hmeas v hfidi P' W hWm hWlaw m τ f C hC hL.continuous
    · exact hT_part P X hzero hmod htail
  refine ManyServerQED.Scheduling.unit_interval_coupling_lift P P' _ _ Z z cm wt cm_continuous
    wt_continuous cm_strictMonoOn (fun t ht => cm_mem ht) ?_ ?_ (fun n => (hZm n).aemeasurable)
    hzm.aemeasurable hzc hweak
  · intro n ω t ht
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Z]
    exact wt_comp_cm _ ht
  · intro ω t ht
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, z]
    exact wt_comp_cm _ ht
