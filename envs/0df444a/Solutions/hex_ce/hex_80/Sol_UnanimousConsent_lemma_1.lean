-- Prove2me | solution 1 for UnanimousConsent.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:43:36.557479+00:00
-- url     : https://prove2.me/submissions/0a94d96d-3df3-4a16-bd23-9d2c81bd7748

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_c6.hex_62.Def_UnanimousConsent_P1P2

open MeasureTheory Set Filter Topology

namespace UCNP

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma cont_Ici (hμ : ∀ x, μ {x} = 0) {h : ℝ → ℝ} (hh : Integrable h μ) :
    Continuous (fun t => ∫ x in Ici t, h x ∂μ) := by
  simp_rw [← integral_indicator measurableSet_Ici]
  rw [continuous_iff_continuousAt]
  intro t0
  apply continuousAt_of_dominated (bound := fun x => ‖h x‖)
  · exact Eventually.of_forall fun t => (hh.indicator measurableSet_Ici).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Ici t
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  · exact hh.norm
  · have : ∀ᵐ x ∂μ, x ≠ t0 := by rw [ae_iff]; simpa using hμ t0
    filter_upwards [this] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hlt
    · have e : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t0] fun t => (Ici t).indicator h x := by
        filter_upwards [Ioi_mem_nhds hlt] with t ht
        simp [indicator, not_le.mpr (show x < t from ht)]
      exact continuousAt_const.congr e
    · have e : (fun _ : ℝ => h x) =ᶠ[𝓝 t0] fun t => (Ici t).indicator h x := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        simp [indicator, (show t ≤ x from le_of_lt ht)]
      exact continuousAt_const.congr e

/-- the Neyman–Pearson family. -/
def Pc (f g : ℝ → ℝ) (c : ℝ) : Set ℝ := {x | 0 < f x + c * g x}
def Zp (f g : ℝ → ℝ) (c : ℝ) : Set ℝ := {x | f x + c * g x = 0 ∧ 0 < g x}
def Zn (f g : ℝ → ℝ) (c : ℝ) : Set ℝ := {x | f x + c * g x = 0 ∧ g x < 0}
def Rcs (f g : ℝ → ℝ) (c s : ℝ) : Set ℝ := Pc f g c ∪ (Zp f g c ∩ Iio s) ∪ (Zn f g c ∩ Ici s)

variable {f g : ℝ → ℝ}

lemma meas_Pc (hf : Measurable f) (hg : Measurable g) (c : ℝ) : MeasurableSet (Pc f g c) :=
  measurableSet_lt measurable_const (hf.add (hg.const_mul c))
lemma meas_Zp (hf : Measurable f) (hg : Measurable g) (c : ℝ) : MeasurableSet (Zp f g c) :=
  (measurableSet_eq_fun (hf.add (hg.const_mul c)) measurable_const).inter
    (measurableSet_lt measurable_const hg)
lemma meas_Zn (hf : Measurable f) (hg : Measurable g) (c : ℝ) : MeasurableSet (Zn f g c) :=
  (measurableSet_eq_fun (hf.add (hg.const_mul c)) measurable_const).inter
    (measurableSet_lt hg measurable_const)
lemma meas_Rcs (hf : Measurable f) (hg : Measurable g) (c s : ℝ) : MeasurableSet (Rcs f g c s) :=
  ((meas_Pc hf hg c).union ((meas_Zp hf hg c).inter measurableSet_Iio)).union
    ((meas_Zn hf hg c).inter measurableSet_Ici)

/-- `(f + c g) 1_R = (f + c g)^+`. -/
lemma indicator_Rcs (c s x : ℝ) :
    (Rcs f g c s).indicator (fun x => f x + c * g x) x = max (f x + c * g x) 0 := by
  by_cases hx : x ∈ Rcs f g c s
  · rw [indicator_of_mem hx]
    rcases hx with (hx | hx) | hx
    · exact (max_eq_left (le_of_lt hx)).symm
    · rw [hx.1.1]; simp
    · rw [hx.1.1]; simp
  · rw [indicator_of_notMem hx]
    have : ¬ (0 < f x + c * g x) := fun h => hx (Or.inl (Or.inl h))
    exact (max_eq_right (not_lt.mp this)).symm

lemma int_Rcs_lin (hfi : Integrable f μ) (hgi : Integrable g μ) (hf : Measurable f)
    (hg : Measurable g) (c s : ℝ) :
    ∫ x in Rcs f g c s, f x ∂μ + c * ∫ x in Rcs f g c s, g x ∂μ =
      ∫ x, max (f x + c * g x) 0 ∂μ := by
  rw [← integral_const_mul, ← integral_add hfi.integrableOn (hgi.const_mul c).integrableOn,
    ← integral_indicator (meas_Rcs hf hg c s)]
  congr 1; funext x; exact indicator_Rcs c s x


lemma disj_PZp {c x : ℝ} (h1 : x ∈ Pc f g c) (h2 : x ∈ Zp f g c) : False := by
  simp only [Pc, Zp, mem_setOf_eq] at h1 h2; linarith [h2.1]
lemma disj_PZn {c x : ℝ} (h1 : x ∈ Pc f g c) (h2 : x ∈ Zn f g c) : False := by
  simp only [Pc, Zn, mem_setOf_eq] at h1 h2; linarith [h2.1]
lemma disj_ZpZn {c x : ℝ} (h1 : x ∈ Zp f g c) (h2 : x ∈ Zn f g c) : False := by
  simp only [Zp, Zn, mem_setOf_eq] at h1 h2; linarith [h1.2, h2.2]

lemma indicator_Rcs_g (c s x : ℝ) :
    (Rcs f g c s).indicator g x = (Pc f g c ∪ Zp f g c).indicator g x
      - (Ici s).indicator ((Zp f g c).indicator g) x + (Ici s).indicator ((Zn f g c).indicator g) x := by
  by_cases hP : x ∈ Pc f g c
  · have hx : x ∈ Rcs f g c s := Or.inl (Or.inl hP)
    have hzp : x ∉ Zp f g c := fun h => disj_PZp hP h
    have hzn : x ∉ Zn f g c := fun h => disj_PZn hP h
    simp [indicator, hx, hP, hzp, hzn]
  by_cases hp : x ∈ Zp f g c
  · have hzn : x ∉ Zn f g c := fun h => disj_ZpZn hp h
    by_cases hs : x ∈ Ici s
    · have hx : x ∉ Rcs f g c s := by
        rintro ((h | h) | h)
        · exact hP h
        · exact not_lt.mpr (mem_Ici.mp hs) h.2
        · exact hzn h.1
      simp [indicator, hx, hp, hzn, hs]
    · have hx : x ∈ Rcs f g c s := Or.inl (Or.inr ⟨hp, mem_Iio.mpr (not_le.mp hs)⟩)
      simp [indicator, hx, hp, hzn, hs]
  by_cases hn : x ∈ Zn f g c
  · by_cases hs : x ∈ Ici s
    · have hx : x ∈ Rcs f g c s := Or.inr ⟨hn, hs⟩
      simp [indicator, hx, hp, hn, hs, hP]
    · have hx : x ∉ Rcs f g c s := by
        rintro ((h | h) | h)
        · exact hP h
        · exact hp h.1
        · exact hs h.2
      simp [indicator, hx, hp, hn, hs, hP]
  · have hx : x ∉ Rcs f g c s := by
      rintro ((h | h) | h)
      · exact hP h
      · exact hp h.1
      · exact hn h.1
    simp [indicator, hx, hp, hn, hP]

lemma cont_k (hμ : ∀ x, μ {x} = 0) (hgi : Integrable g μ) (hf : Measurable f) (hg : Measurable g)
    (c : ℝ) : Continuous (fun s => ∫ x in Rcs f g c s, g x ∂μ) := by
  have hzp := hgi.indicator (meas_Zp hf hg c)
  have hzn := hgi.indicator (meas_Zn hf hg c)
  have hpz := hgi.indicator ((meas_Pc hf hg c).union (meas_Zp hf hg c))
  have e : (fun s => ∫ x in Rcs f g c s, g x ∂μ) = fun s =>
      ∫ x, (Pc f g c ∪ Zp f g c).indicator g x ∂μ
        - ∫ x in Ici s, (Zp f g c).indicator g x ∂μ + ∫ x in Ici s, (Zn f g c).indicator g x ∂μ := by
    funext s
    rw [← integral_indicator (meas_Rcs hf hg c s), ← integral_indicator measurableSet_Ici,
      ← integral_indicator measurableSet_Ici]
    have hB := hzp.indicator (measurableSet_Ici (a := s))
    have hC := hzn.indicator (measurableSet_Ici (a := s))
    calc ∫ x, (Rcs f g c s).indicator g x ∂μ
        = ∫ x, ((Pc f g c ∪ Zp f g c).indicator g x
            - (Ici s).indicator ((Zp f g c).indicator g) x
            + (Ici s).indicator ((Zn f g c).indicator g) x) ∂μ := by
          congr 1; funext x; exact indicator_Rcs_g c s x
      _ = _ := by
          rw [integral_add (f := fun x => (Pc f g c ∪ Zp f g c).indicator g x
            - (Ici s).indicator ((Zp f g c).indicator g) x) (hpz.sub hB) hC, integral_sub hpz hB]
  rw [e]
  exact (continuous_const.sub (cont_Ici hμ hzp)).add (cont_Ici hμ hzn)


lemma lim_sets {S : ℕ → Set ℝ} {L : Set ℝ} (hS : ∀ n, MeasurableSet (S n)) (hL : MeasurableSet L)
    (hconv : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (x ∈ S n ↔ x ∈ L)) {h : ℝ → ℝ} (hh : Integrable h μ) :
    Tendsto (fun n => ∫ x in S n, h x ∂μ) atTop (𝓝 (∫ x in L, h x ∂μ)) := by
  simp_rw [← integral_indicator (hS _), ← integral_indicator hL]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖h x‖)
  · exact fun n => (hh.indicator (hS n)).aestronglyMeasurable
  · exact hh.norm
  · intro n; refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S n
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  · filter_upwards [hconv] with x hx
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hx] with n hn
    by_cases h1 : x ∈ L
    · rw [indicator_of_mem (hn.mpr h1), indicator_of_mem h1]
    · rw [indicator_of_notMem (fun h => h1 (hn.mp h)), indicator_of_notMem h1]

lemma ptwise_right {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) (hgt : ∀ n, c0 < c n)
    (x : ℝ) : ∀ᶠ n in atTop, (x ∈ Pc f g (c n) ∪ Zp f g (c n) ↔ x ∈ Pc f g c0 ∪ Zp f g c0) := by
  have ht : Tendsto (fun n => f x + c n * g x) atTop (𝓝 (f x + c0 * g x)) :=
    tendsto_const_nhds.add (hc.mul_const _)
  simp only [Pc, Zp, mem_union, mem_setOf_eq]
  rcases lt_trichotomy (f x + c0 * g x) 0 with hd | hd | hd
  · filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
    constructor
    · rintro (h | h) <;> [linarith; linarith [h.1]]
    · rintro (h | h) <;> [linarith; linarith [h.1]]
  · refine Eventually.of_forall fun n => ?_
    have e : f x + c n * g x = (c n - c0) * g x := by linarith
    have hpos := sub_pos.mpr (hgt n)
    rw [e]
    rcases lt_trichotomy (g x) 0 with hg | hg | hg
    · constructor
      · rintro (h | h)
        · nlinarith
        · linarith [h.2]
      · rintro (h | h) <;> [linarith; linarith [h.2]]
    · have hf0 : f x = 0 := by rw [hg] at hd; linarith
      simp [hg, hf0]
    · constructor
      · intro _; exact Or.inr ⟨hd, hg⟩
      · intro _; exact Or.inl (mul_pos hpos hg)
  · filter_upwards [ht.eventually (lt_mem_nhds hd)] with n hn
    exact ⟨fun _ => Or.inl hd, fun _ => Or.inl hn⟩

lemma ptwise_left {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) (hlt : ∀ n, c n < c0)
    (x : ℝ) : ∀ᶠ n in atTop, (x ∈ Pc f g (c n) ∪ Zp f g (c n) ↔ x ∈ Pc f g c0 ∪ Zn f g c0) := by
  have ht : Tendsto (fun n => f x + c n * g x) atTop (𝓝 (f x + c0 * g x)) :=
    tendsto_const_nhds.add (hc.mul_const _)
  simp only [Pc, Zp, Zn, mem_union, mem_setOf_eq]
  rcases lt_trichotomy (f x + c0 * g x) 0 with hd | hd | hd
  · filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
    constructor
    · rintro (h | h) <;> [linarith; linarith [h.1]]
    · rintro (h | h) <;> [linarith; linarith [h.1]]
  · refine Eventually.of_forall fun n => ?_
    have e : f x + c n * g x = (c n - c0) * g x := by linarith
    have hneg := sub_neg.mpr (hlt n)
    rw [e]
    rcases lt_trichotomy (g x) 0 with hg | hg | hg
    · constructor
      · intro _; exact Or.inr ⟨hd, hg⟩
      · intro _; exact Or.inl (mul_pos_of_neg_of_neg hneg hg)
    · have hf0 : f x = 0 := by rw [hg] at hd; linarith
      simp [hg, hf0]
    · constructor
      · rintro (h | h)
        · nlinarith
        · exact absurd h.1 (by nlinarith)
      · rintro (h | h) <;> [linarith; linarith [h.2]]
  · filter_upwards [ht.eventually (lt_mem_nhds hd)] with n hn
    exact ⟨fun _ => Or.inl hd, fun _ => Or.inl hn⟩

lemma ptwise_top {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (x : ℝ) :
    ∀ᶠ n in atTop, (x ∈ Pc f g (c n) ∪ Zp f g (c n) ↔ x ∈ {y | 0 < g y} ∪ {y | g y = 0 ∧ 0 < f y}) := by
  simp only [Pc, Zp, mem_union, mem_setOf_eq]
  rcases lt_trichotomy (g x) 0 with hg | hg | hg
  · have ht : Tendsto (fun n => f x + c n * g x) atTop atBot :=
      tendsto_atBot_add_const_left _ _ (hc.atTop_mul_const_of_neg hg)
    filter_upwards [ht.eventually (eventually_lt_atBot 0)] with n hn
    constructor
    · rintro (h | h) <;> [linarith; linarith [h.2]]
    · rintro (h | h) <;> [linarith; linarith [h.1]]
  · refine Eventually.of_forall fun n => ?_
    simp [hg]
  · have ht : Tendsto (fun n => f x + c n * g x) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (hc.atTop_mul_const hg)
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    exact ⟨fun _ => Or.inl hg, fun _ => Or.inl hn⟩


lemma Rcs_two {c x : ℝ} (hx : x < 2) : (x ∈ Rcs f g c 2 ↔ x ∈ Pc f g c ∪ Zp f g c) := by
  simp only [Rcs, mem_union, mem_inter_iff, mem_Iio, mem_Ici]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr h.1
    · exact absurd h.2 (not_le.mpr hx)
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h, hx⟩)

lemma Rcs_mtwo {c x : ℝ} (hx : -2 < x) : (x ∈ Rcs f g c (-2) ↔ x ∈ Pc f g c ∪ Zn f g c) := by
  simp only [Rcs, mem_union, mem_inter_iff, mem_Iio, mem_Ici]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact absurd h.2 (not_lt.mpr hx.le)
    · exact Or.inr h.1
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨h, hx.le⟩

/-- **Neyman–Pearson domination.** -/
theorem np_domination (hμ : ∀ x, μ {x} = 0) (hsupp : μ (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hfi : Integrable f μ) (hgi : Integrable g μ) (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ} (h1 : ∀ c, 0 ≤ c → a + c * b ≤ ∫ x, max (f x + c * g x) 0 ∂μ)
    (h2 : b ≤ ∫ x, max (g x) 0 ∂μ) :
    ∃ R, MeasurableSet R ∧ a ≤ ∫ x in R, f x ∂μ ∧ b ≤ ∫ x in R, g x ∂μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ Ioo (-2 : ℝ) 2 := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hsupp
    intro h; exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
  -- value of `f` on an NP set
  have fval : ∀ c s, ∫ x in Rcs f g c s, f x ∂μ =
      ∫ x, max (f x + c * g x) 0 ∂μ - c * ∫ x in Rcs f g c s, g x ∂μ := by
    intro c s; rw [← int_Rcs_lin hfi hgi hf hg c s]; ring
  -- exact hit
  have hit : ∀ c s, 0 ≤ c → ∫ x in Rcs f g c s, g x ∂μ = b →
      ∃ R, MeasurableSet R ∧ a ≤ ∫ x in R, f x ∂μ ∧ b ≤ ∫ x in R, g x ∂μ := by
    intro c s hc he
    refine ⟨_, meas_Rcs hf hg c s, ?_, he.ge⟩
    rw [fval, he]; linarith [h1 c hc]
  by_cases h0 : b ≤ ∫ x in Rcs f g 0 2, g x ∂μ
  · refine ⟨_, meas_Rcs hf hg 0 2, ?_, h0⟩
    rw [fval]; have := h1 0 le_rfl; simp only [zero_mul, add_zero] at this ⊢; linarith
  push Not at h0
  set C : Set ℝ := {c | 0 ≤ c ∧ ∫ x in Rcs f g c 2, g x ∂μ < b} with hC
  have hC0 : (0:ℝ) ∈ C := ⟨le_rfl, h0⟩
  by_cases hbdd : BddAbove C
  · -- bounded case
    have hcs0 : 0 ≤ sSup C := le_csSup hbdd hC0
    -- right limit: hi(c*) ≥ b
    have hhi : b ≤ ∫ x in Rcs f g (sSup C) 2, g x ∂μ := by
      let cn : ℕ → ℝ := fun n => sSup C + 1 / ((n:ℝ) + 1)
      have hcn : Tendsto cn atTop (𝓝 (sSup C)) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (sSup C)
        simpa [cn] using this
      have hgt : ∀ n, sSup C < cn n := fun n => by
        simp only [cn]; have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
      have hlim := lim_sets (μ := μ) (S := fun n => Rcs f g (cn n) 2) (L := Rcs f g (sSup C) 2)
        (fun n => meas_Rcs hf hg _ _) (meas_Rcs hf hg _ _) (by
          filter_upwards [hae] with x hx
          filter_upwards [ptwise_right (f := f) (g := g) hcn hgt x] with n hn
          rw [Rcs_two hx.2, Rcs_two hx.2]; exact hn) hgi
      refine ge_of_tendsto' hlim (fun n => ?_)
      by_contra hlt; push Not at hlt
      have : cn n ≤ sSup C := le_csSup hbdd ⟨by linarith [hgt n], hlt⟩
      linarith [hgt n]
    have hnot : sSup C ∉ C := fun h => absurd hhi (not_le.mpr h.2)
    have hpos : 0 < sSup C := lt_of_le_of_ne hcs0 (fun h => hnot (h ▸ hC0))
    -- left limit: lo(c*) ≤ b
    have hlo : ∫ x in Rcs f g (sSup C) (-2), g x ∂μ ≤ b := by
      obtain ⟨u, _, hu, huC⟩ := exists_seq_tendsto_sSup ⟨0, hC0⟩ hbdd
      have hlt : ∀ n, u n < sSup C := fun n =>
        lt_of_le_of_ne (le_csSup hbdd (huC n)) (fun h => hnot (h ▸ huC n))
      have hlim := lim_sets (μ := μ) (S := fun n => Rcs f g (u n) 2) (L := Rcs f g (sSup C) (-2))
        (fun n => meas_Rcs hf hg _ _) (meas_Rcs hf hg _ _) (by
          filter_upwards [hae] with x hx
          filter_upwards [ptwise_left (f := f) (g := g) hu hlt x] with n hn
          rw [Rcs_two hx.2, Rcs_mtwo hx.1]; exact hn) hgi
      exact le_of_tendsto' hlim (fun n => (huC n).2.le)
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (show (-2:ℝ) ≤ 2 by norm_num)
      ((cont_k hμ hgi hf hg (sSup C)).continuousOn) ⟨hlo, hhi⟩
    exact hit _ _ hcs0 hs
  · -- unbounded case
    have hex : ∀ n : ℕ, ∃ c ∈ C, (n:ℝ) < c := by
      intro n; by_contra h; push Not at h; exact hbdd ⟨n, h⟩
    choose cn hcnC hcnn using hex
    have hcn : Tendsto cn atTop atTop :=
      tendsto_atTop_mono (fun n => (hcnn n).le) tendsto_natCast_atTop_atTop
    let L : Set ℝ := {y | 0 < g y} ∪ {y | g y = 0 ∧ 0 < f y}
    have hL : MeasurableSet L := (measurableSet_lt measurable_const hg).union
      ((measurableSet_eq_fun hg measurable_const).inter (measurableSet_lt measurable_const hf))
    have hconv : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (x ∈ (fun n => Rcs f g (cn n) 2) n ↔ x ∈ L) := by
      filter_upwards [hae] with x hx
      filter_upwards [ptwise_top (f := f) (g := g) hcn x] with n hn
      rw [Rcs_two hx.2]; exact hn
    have hlimf := lim_sets (fun n => meas_Rcs hf hg _ _) hL hconv hfi
    refine ⟨L, hL, ge_of_tendsto' hlimf (fun n => ?_), ?_⟩
    · rw [fval]
      have := h1 (cn n) (hcnC n).1
      have h3 := (hcnC n).2
      nlinarith [(hcnC n).1]
    · have e : ∫ x in L, g x ∂μ = ∫ x, max (g x) 0 ∂μ := by
        rw [← integral_indicator hL]; congr 1; funext x
        by_cases hx : x ∈ L
        · rw [indicator_of_mem hx]
          rcases hx with h | h
          · exact (max_eq_left (le_of_lt h)).symm
          · rw [h.1]; simp
        · rw [indicator_of_notMem hx]
          have : ¬ 0 < g x := fun h => hx (Or.inl h)
          exact (max_eq_right (not_lt.mp this)).symm
      rw [e]; exact h2

end UCNP

namespace UnanimousConsent

lemma int_bdd_restrict (E : Env) (hE : E.Standing) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ θ ∈ stateSpace, |φ θ| ≤ C) : Integrable φ (E.G.restrict stateSpace) := by
  have := hE.G_prob
  refine Integrable.of_bound hφ.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet stateSpace from measurableSet_Icc)] with θ hθ
  simpa [Real.norm_eq_abs] using hC θ hθ

lemma G_atom (E : Env) (hE : E.Standing) (x : ℝ) : E.G.restrict stateSpace {x} = 0 := by
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (hE.G_density (Real.volume_singleton))

lemma int_indicator_one (E : Env) {φ : ℝ → ℝ} {R : Set ℝ} (hR : MeasurableSet R) :
    ∫ θ in stateSpace, φ θ * R.indicator (fun _ => (1:ℝ)) θ ∂E.G =
      ∫ θ in R, φ θ ∂(E.G.restrict stateSpace) := by
  rw [← integral_indicator hR]
  congr 1; funext θ
  by_cases h : θ ∈ R <;> simp [indicator, h]

/-- the NP domination lemma packaged for Problem (P2). -/
lemma bang_bang_dom (E : Env) (hE : E.Standing) (ls : ℝ) (hls : ls ∈ E.Λ) {ω : ℝ → ℝ}
    (hω : IsProposalRule ω) :
    ∃ R, MeasurableSet R ∧
      ∫ θ in stateSpace, E.u θ * ω θ ∂E.G ≤ ∫ θ in R, E.u θ ∂(E.G.restrict stateSpace) ∧
      ∫ θ in stateSpace, E.v θ ls * ω θ ∂E.G ≤ ∫ θ in R, E.v θ ls ∂(E.G.restrict stateSpace) := by
  have := hE.G_prob
  obtain ⟨Cu, hCu⟩ := hE.u_bdd
  obtain ⟨Cv, hCv'⟩ := hE.v_bdd
  have hCv : ∀ θ ∈ stateSpace, |E.v θ ls| ≤ Cv := fun θ hθ => hCv' θ hθ ls hls
  have hvm : Measurable (fun θ => E.v θ ls) :=
    hE.v_meas.comp (measurable_id.prodMk measurable_const)
  obtain ⟨hωm, hω01⟩ := hω
  have hum := hE.u_meas
  have hab : ∀ t : ℝ, ∀ θ, t * ω θ ≤ max t 0 := by
    intro t θ
    have h0 := (hω01 θ).1; have h1 := (hω01 θ).2
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht]; nlinarith
    · rw [max_eq_right ht]; nlinarith
  have bdω : ∀ θ, |ω θ| ≤ 1 := fun θ => abs_le.mpr ⟨by linarith [(hω01 θ).1], (hω01 θ).2⟩
  have hfi : Integrable E.u (E.G.restrict stateSpace) := int_bdd_restrict E hE hum hCu
  have hgi : Integrable (fun θ => E.v θ ls) (E.G.restrict stateSpace) :=
    int_bdd_restrict E hE hvm hCv
  have hfωi : Integrable (fun θ => E.u θ * ω θ) (E.G.restrict stateSpace) :=
    int_bdd_restrict E hE (hum.mul hωm) (C := Cu * 1) (fun θ hθ => by
      rw [abs_mul]; exact mul_le_mul (hCu θ hθ) (bdω θ) (abs_nonneg _)
        ((abs_nonneg _).trans (hCu θ hθ)))
  have hgωi : Integrable (fun θ => E.v θ ls * ω θ) (E.G.restrict stateSpace) :=
    int_bdd_restrict E hE (hvm.mul hωm) (C := Cv * 1) (fun θ hθ => by
      rw [abs_mul]; exact mul_le_mul (hCv θ hθ) (bdω θ) (abs_nonneg _)
        ((abs_nonneg _).trans (hCv θ hθ)))
  have h1 : ∀ c, 0 ≤ c → (∫ θ in stateSpace, E.u θ * ω θ ∂E.G) +
      c * (∫ θ in stateSpace, E.v θ ls * ω θ ∂E.G) ≤
      ∫ θ, max (E.u θ + c * E.v θ ls) 0 ∂(E.G.restrict stateSpace) := by
    intro c _
    rw [← integral_const_mul, ← integral_add hfωi (hgωi.const_mul c)]
    apply integral_mono (hfωi.add (hgωi.const_mul c))
    · exact (hfi.add (hgi.const_mul c)).pos_part
    · intro θ; have := hab (E.u θ + c * E.v θ ls) θ; simp only [Pi.add_apply]; nlinarith
  have h2 : (∫ θ in stateSpace, E.v θ ls * ω θ ∂E.G) ≤
      ∫ θ, max (E.v θ ls) 0 ∂(E.G.restrict stateSpace) :=
    integral_mono hgωi hgi.pos_part (fun θ => hab _ θ)
  have hsupp : E.G.restrict stateSpace (Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl]
    simp [stateSpace]
  exact UCNP.np_domination (G_atom E hE) hsupp hfi hgi hum hvm h1 h2

end UnanimousConsent

open UnanimousConsent

theorem solution (E : Env) (hE : E.Standing) (ls : ℝ) (hls : ls ∈ E.Λ)
    (h : ∃ ω, E.SolvesP2 ls ω) :
    ∃ ω, E.SolvesP2 ls ω ∧ ∀ θ ∈ stateSpace, ω θ = 0 ∨ ω θ = 1 := by
  have := hE.G_prob
  obtain ⟨ω, ⟨⟨hωr, hu, hv⟩, hopt⟩⟩ := h
  obtain ⟨R, hR, hRu, hRv⟩ := bang_bang_dom E hE ls hls hωr
  set ω' : ℝ → ℝ := R.indicator (fun _ => (1:ℝ)) with hω'
  obtain ⟨Cu, hCu⟩ := hE.u_bdd
  have hui : IntegrableOn E.u stateSpace E.G := int_bdd_restrict E hE hE.u_meas hCu
  have hωr' : IsProposalRule ω' := by
    refine ⟨measurable_const.indicator hR, fun θ => ?_⟩
    by_cases h : θ ∈ R <;> simp [hω', indicator, h]
  have hbb : ∀ θ, ω' θ = 0 ∨ ω' θ = 1 := by
    intro θ; by_cases h : θ ∈ R <;> simp [hω', indicator, h]
  have hmul : ∀ φ : ℝ → ℝ, IntegrableOn φ stateSpace E.G → IsProposalRule φ →
      ∫ θ in stateSpace, E.u θ * (1 - φ θ) ∂E.G =
        ∫ θ in stateSpace, E.u θ ∂E.G - ∫ θ in stateSpace, E.u θ * φ θ ∂E.G := by
    intro φ _ hφ
    have hφi : IntegrableOn (fun θ => E.u θ * φ θ) stateSpace E.G :=
      int_bdd_restrict E hE (hE.u_meas.mul hφ.1) (C := Cu * 1) (fun θ hθ => by
        rw [abs_mul]
        have : |φ θ| ≤ 1 := abs_le.mpr ⟨by linarith [(hφ.2 θ).1], (hφ.2 θ).2⟩
        exact mul_le_mul (hCu θ hθ) this (abs_nonneg _) ((abs_nonneg _).trans (hCu θ hθ)))
    rw [← integral_sub hui hφi]
    congr 1; funext θ; ring
  have key : ∫ θ in stateSpace, E.u θ * ω θ ∂E.G ≤ ∫ θ in stateSpace, E.u θ * ω' θ ∂E.G := by
    rw [hω', int_indicator_one E hR]; exact hRu
  have hfeas : E.P2Feasible ls ω' := by
    refine ⟨hωr', ?_, ?_⟩
    · rw [hmul ω' (int_bdd_restrict E hE hωr'.1 (C := 1) (fun θ _ => by
        rcases hbb θ with h | h <;> simp [h])) hωr']
      rw [hmul ω (int_bdd_restrict E hE hωr.1 (C := 1) (fun θ _ =>
        abs_le.mpr ⟨by linarith [(hωr.2 θ).1], (hωr.2 θ).2⟩)) hωr] at hu
      linarith
    · rw [hω', int_indicator_one E hR]; linarith
  refine ⟨ω', ⟨hfeas, fun ω'' h'' => ?_⟩, fun θ _ => hbb θ⟩
  refine (hopt ω'' h'').trans ?_
  unfold Env.P2Obj
  exact mul_le_mul_of_nonneg_right key measureReal_nonneg
