-- Prove2me | solution 1 for MassartDKW.Tight.dminus_distribution_free
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T11:52:26.629393+00:00
-- url     : https://prove2.me/submissions/8c6242b3-721d-4526-9ab6-63dfc5c81085

import Mathlib
import Definitions.hex_9b.hex_be.Def_MassartDKW_Tight_EmpiricalProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace MassartDKW.Tight
namespace DMD

noncomputable def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

noncomputable def cnt {n : ℕ} (u : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i => u i ≤ t)).card : ℝ) / n

noncomputable def H {n : ℕ} (u : Fin n → ℝ) : ℝ := Real.sqrt n * ⨆ t : ℝ, (clamp t - cnt u t)

lemma law_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hF : Continuous (cdf μ)) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t < 1) : μ {x | cdf μ x ≤ t} = ENNReal.ofReal t := by
  set S : Set ℝ := {x | cdf μ x ≤ t} with hS
  by_cases hne : S.Nonempty
  · have hbdd : BddAbove S := by
      have := (tendsto_cdf_atTop (μ := μ)).eventually (lt_mem_nhds h1)
      obtain ⟨a, ha⟩ := eventually_atTop.1 this
      refine ⟨a, fun x hx => ?_⟩
      by_contra hxa
      push_neg at hxa
      exact absurd (ha x hxa.le) (not_lt.2 hx)
    have hcl : IsClosed S := isClosed_le hF continuous_const
    have hbS : sSup S ∈ S := hcl.csSup_mem hne hbdd
    have hSb : S = Iic (sSup S) := by
      ext x; constructor
      · intro hx; exact le_csSup hbdd hx
      · intro hx; exact le_trans ((monotone_cdf μ) hx) hbS
    have hFb : cdf μ (sSup S) = t := by
      refine le_antisymm hbS ?_
      by_contra hlt
      push_neg at hlt
      have hev : ∀ᶠ x in 𝓝 (sSup S), cdf μ x < t := hF.continuousAt.eventually (gt_mem_nhds hlt)
      obtain ⟨x, hxb, hx⟩ := hev.exists_gt
      exact absurd (le_csSup hbdd (show x ∈ S from hx.le)) (not_le.2 hxb)
    rw [hSb, ← ofReal_cdf, hFb]
  · have ht : t = 0 := by
      by_contra ht
      have htpos : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht)
      have := (tendsto_cdf_atBot (μ := μ)).eventually (gt_mem_nhds htpos)
      obtain ⟨x, hx⟩ := this.exists
      exact hne ⟨x, hx.le⟩
    rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp [ht]

lemma law_le' (μ : Measure ℝ) [IsProbabilityMeasure μ] (hF : Continuous (cdf μ)) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : μ {x | cdf μ x ≤ t} = ENNReal.ofReal t := by
  rcases h1.lt_or_eq with h | h
  · exact law_le μ hF t h0 h
  · subst h
    have : {x | cdf μ x ≤ 1} = Set.univ := by
      ext x; simp [cdf_le_one]
    rw [this]; simp

lemma map_cdf_Iic (μ : Measure ℝ) [IsProbabilityMeasure μ] (hF : Continuous (cdf μ)) (t : ℝ) :
    μ.map (cdf μ) (Iic t) = ENNReal.ofReal (clamp t) := by
  rw [Measure.map_apply hF.measurable measurableSet_Iic]
  have e : cdf μ ⁻¹' Iic t = {x | cdf μ x ≤ t} := rfl
  rw [e]
  by_cases ht : t < 0
  · have : {x | cdf μ x ≤ t} = ∅ := by
      ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ht (cdf_nonneg μ x)
    rw [this]
    have : clamp t = 0 := by unfold clamp; simp [ht.le]
    simp [this]
  · push_neg at ht
    by_cases h1 : t ≤ 1
    · have : clamp t = t := by
        unfold clamp; rw [min_eq_right h1, max_eq_right ht]
      rw [this]; exact law_le' μ hF t ht h1
    · push_neg at h1
      have : {x | cdf μ x ≤ t} = Set.univ := by
        ext x; simp only [mem_setOf_eq, mem_univ, iff_true]
        exact le_trans (cdf_le_one μ x) h1.le
      have hc : clamp t = 1 := by unfold clamp; rw [min_eq_left h1.le]; simp
      rw [this, hc]; simp

lemma flat_null (μ : Measure ℝ) [IsProbabilityMeasure μ] (hF : Continuous (cdf μ)) (q : ℝ) :
    μ {z | q < z ∧ cdf μ z ≤ cdf μ q} = 0 := by
  have hsub : Iic q ⊆ {z | cdf μ z ≤ cdf μ q} := fun z hz => (monotone_cdf μ) hz
  have e : {z | q < z ∧ cdf μ z ≤ cdf μ q} = {z | cdf μ z ≤ cdf μ q} \ Iic q := by
    ext z; simp only [mem_setOf_eq, mem_diff, mem_Iic, not_le]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨h1, h2⟩
  rw [e, measure_diff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
    law_le' μ hF _ (cdf_nonneg μ q) (cdf_le_one μ q), ofReal_cdf]
  simp

def Good (F : ℝ → ℝ) (z : ℝ) : Prop := ∀ x, F z ≤ F x → z ≤ x

lemma ae_good (μ : Measure ℝ) [IsProbabilityMeasure μ] (hF : Continuous (cdf μ)) :
    ∀ᵐ z ∂μ, Good (cdf μ) z := by
  have h0 : μ (⋃ q : ℚ, {z | (q : ℝ) < z ∧ cdf μ z ≤ cdf μ q}) = 0 :=
    measure_iUnion_null (fun q => flat_null μ hF q)
  rw [measure_eq_zero_iff_ae_notMem] at h0
  filter_upwards [h0] with z hz x hx
  by_contra hxz
  push_neg at hxz
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxz
  apply hz
  simp only [mem_iUnion, mem_setOf_eq]
  refine ⟨q, hq2, ?_⟩
  have := (monotone_cdf μ) hq1.le
  have := (monotone_cdf μ) hq2.le
  linarith


lemma cnt_nonneg {n : ℕ} (u : Fin n → ℝ) (t : ℝ) : 0 ≤ cnt u t := by
  unfold cnt; positivity

lemma exists_cdf_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hF : Continuous (cdf μ)) (t : ℝ)
    (h0 : 0 < t) (h1 : t < 1) : ∃ s, cdf μ s = t := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (μ := μ)).eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (μ := μ)).eventually (lt_mem_nhds h1)).exists
  have hab : a ≤ b := by
    by_contra h
    push_neg at h
    have := (monotone_cdf μ) h.le
    linarith
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc hab hF.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨s, hs⟩ 

lemma sup_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hF : Continuous (cdf μ)) {n : ℕ}
    (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, Good (cdf μ) (x i)) :
    (⨆ t : ℝ, (cdf μ t - cnt x t)) = ⨆ t : ℝ, (clamp t - cnt (fun i => cdf μ (x i)) t) := by
  have hcnt : ∀ t, cnt (fun i => cdf μ (x i)) (cdf μ t) = cnt x t := by
    intro t
    unfold cnt
    congr 3
    apply Finset.filter_congr
    intro i _
    exact ⟨fun h => hx i t h, fun h => (monotone_cdf μ) h⟩
  have hclamp : ∀ t, 0 ≤ t → t ≤ 1 → clamp t = t := by
    intro t h0 h1; unfold clamp; rw [min_eq_right h1, max_eq_right h0]
  have hb1 : BddAbove (range fun t : ℝ => cdf μ t - cnt x t) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; have := cdf_le_one μ t; have := cnt_nonneg x t; simp only; linarith⟩
  have hb2 : BddAbove (range fun t : ℝ => clamp t - cnt (fun i => cdf μ (x i)) t) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    have := cnt_nonneg (fun i => cdf μ (x i)) t
    have : clamp t ≤ 1 := by unfold clamp; simp
    simp only; linarith
  have hlow : 0 ≤ ⨆ t : ℝ, (cdf μ t - cnt x t) := by
    obtain ⟨s0, hs0⟩ : ∃ s, ∀ i, s < x i := by
      obtain ⟨s, hs⟩ := (Set.finite_range x).bddBelow
      exact ⟨s - 1, fun i => by have := hs (mem_range_self i); linarith⟩
    have : cnt x s0 = 0 := by
      unfold cnt
      have : (Finset.univ.filter (fun i => x i ≤ s0)) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro i _; exact not_le.2 (hs0 i)
      simp [this]
    calc (0:ℝ) ≤ cdf μ s0 - cnt x s0 := by rw [this]; simpa using cdf_nonneg μ s0
      _ ≤ _ := le_ciSup hb1 s0
  apply le_antisymm
  · apply ciSup_le
    intro t
    have : cdf μ t - cnt x t = clamp (cdf μ t) - cnt (fun i => cdf μ (x i)) (cdf μ t) := by
      rw [hcnt, hclamp _ (cdf_nonneg μ t) (cdf_le_one μ t)]
    rw [this]
    exact le_ciSup hb2 (cdf μ t)
  · apply ciSup_le
    intro t
    by_cases ht0 : t ≤ 0
    · have : clamp t = 0 := by unfold clamp; simp [ht0]
      rw [this]
      have := cnt_nonneg (fun i => cdf μ (x i)) t
      linarith
    push_neg at ht0
    by_cases ht1 : 1 ≤ t
    · have : clamp t = 1 := by unfold clamp; rw [min_eq_left ht1]; simp
      have hc : cnt (fun i => cdf μ (x i)) t = 1 := by
        unfold cnt
        have : (Finset.univ.filter (fun i => cdf μ (x i) ≤ t)) = Finset.univ := by
          apply Finset.filter_true_of_mem
          intro i _; exact le_trans (cdf_le_one μ _) ht1
        rw [this]
        simp only [Finset.card_univ, Fintype.card_fin]
        have : (n : ℝ) ≠ 0 := by positivity
        exact div_self this
      rw [this, hc]; simpa using hlow
    push_neg at ht1
    obtain ⟨s, hs⟩ := exists_cdf_eq μ hF t ht0 ht1
    have : clamp t - cnt (fun i => cdf μ (x i)) t = cdf μ s - cnt x s := by
      rw [← hcnt s, hs, hclamp t ht0.le ht1.le]
    rw [this]
    exact le_ciSup hb1 s

lemma meas_cnt {n : ℕ} (q : ℝ) : Measurable fun u : Fin n → ℝ => cnt u q := by
  unfold cnt
  have : (fun u : Fin n → ℝ => ((Finset.univ.filter (fun i => u i ≤ q)).card : ℝ) / n) =
      fun u => (∑ i, if u i ≤ q then (1:ℝ) else 0) / n := by
    funext u
    rw [Finset.card_filter]; push_cast; rfl
  rw [this]
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
  exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

lemma rat_exists {n : ℕ} (u : Fin n → ℝ) (r t : ℝ) (h : r < clamp t - cnt u t) :
    ∃ q : ℚ, r < clamp q - cnt u q := by
  have h1 : ∀ᶠ s in 𝓝 t, r < clamp s - cnt u t := by
    have hc : Continuous clamp := by unfold clamp; fun_prop
    exact (hc.continuousAt.tendsto.sub_const (cnt u t)).eventually (lt_mem_nhds h)
  have h2 : ∀ᶠ s in 𝓝 t, t ≤ s → cnt u s = cnt u t := by
    have : ∀ᶠ s in 𝓝 t, ∀ i, (t ≤ s → (u i ≤ s ↔ u i ≤ t)) := by
      rw [eventually_all]
      intro i
      by_cases hi : u i ≤ t
      · exact Eventually.of_forall fun s hs => ⟨fun _ => hi, fun _ => hi.trans hs⟩
      · push_neg at hi
        filter_upwards [Iio_mem_nhds hi] with s hs _
        exact ⟨fun h => absurd h (not_le.2 hs), fun h => absurd h (not_le.2 hi)⟩
    filter_upwards [this] with s hs hts
    unfold cnt
    congr 3
    apply Finset.filter_congr
    intro i _
    exact hs i hts
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
  have hd : dist (q : ℝ) t < ε := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨ha, hb⟩ := hball hd
  refine ⟨q, ?_⟩
  rw [hb hq1.le]; exact ha

lemma meas_S {n : ℕ} (hn : 1 ≤ n) (l : ℝ) : MeasurableSet {u : Fin n → ℝ | l < H u} := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have e : {u : Fin n → ℝ | l < H u} =
      ⋃ q : ℚ, {u | l / Real.sqrt n < clamp q - cnt u q} := by
    ext u
    simp only [mem_setOf_eq, mem_iUnion]
    have hb : BddAbove (range fun t : ℝ => clamp t - cnt u t) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      have := cnt_nonneg u t
      have : clamp t ≤ 1 := by unfold clamp; simp
      simp only; linarith
    unfold H
    rw [← div_lt_iff₀' hs, lt_ciSup_iff hb]
    constructor
    · rintro ⟨t, ht⟩; exact rat_exists u _ t ht
    · rintro ⟨q, hq⟩; exact ⟨q, hq⟩
  rw [e]
  refine MeasurableSet.iUnion fun q => ?_
  exact measurableSet_lt measurable_const (measurable_const.sub (meas_cnt (q : ℝ)))


lemma tail_eq_pi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 1 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hF : Continuous (cdf μ))
    (X : Fin n → Ω → ℝ) (hlaw : ∀ i, HasLaw (X i) μ P) (hind : iIndepFun X P) (l : ℝ) :
    P {ω | l < Dminus μ X ω} = (Measure.pi fun _ : Fin n => μ.map (cdf μ)) {u | l < H u} := by
  have hXae : ∀ i, AEMeasurable (X i) P := fun i => (hlaw i).aemeasurable
  have hUi : ∀ i, AEMeasurable (fun ω => cdf μ (X i ω)) P :=
    fun i => hF.measurable.comp_aemeasurable (hXae i)
  have hU : AEMeasurable (fun ω i => cdf μ (X i ω)) P := aemeasurable_pi_lambda _ hUi
  have hind' : iIndepFun (fun i ω => cdf μ (X i ω)) P :=
    hind.comp (fun _ => cdf μ) (fun _ => hF.measurable)
  have hmap : P.map (fun ω i => cdf μ (X i ω)) = Measure.pi fun _ => μ.map (cdf μ) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hUi).1 hind']
    congr 1; funext i
    have := (AEMeasurable.map_map_of_aemeasurable hF.measurable.aemeasurable (hXae i)).symm
    rw [show (fun ω => cdf μ (X i ω)) = cdf μ ∘ X i from rfl, this, (hlaw i).map_eq]
  have hgood : ∀ᵐ ω ∂P, ∀ i, Good (cdf μ) (X i ω) := by
    rw [ae_all_iff]; intro i
    exact ae_of_ae_map (hXae i) (by rw [(hlaw i).map_eq]; exact ae_good μ hF)
  have h1 : P {ω | l < Dminus μ X ω} = P {ω | l < H (fun i => cdf μ (X i ω))} := by
    apply measure_congr
    filter_upwards [hgood] with ω hω
    have hD : Dminus μ X ω = H (fun i => cdf μ (X i ω)) := by
      unfold Dminus H
      congr 1
      exact sup_eq μ hF hn (fun i => X i ω) hω
    show (l < Dminus μ X ω) = (l < H (fun i => cdf μ (X i ω)))
    rw [hD]
  rw [h1, ← hmap]
  exact (Measure.map_apply_of_aemeasurable hU (meas_S hn l)).symm

theorem main {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (n : ℕ) (hn : 1 ≤ n) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hFμ : Continuous (cdf μ)) (hFν : Continuous (cdf ν))
    (X : Fin n → Ω → ℝ) (hlawX : ∀ i, HasLaw (X i) μ P) (hindX : iIndepFun X P)
    (Y : Fin n → Ω' → ℝ) (hlawY : ∀ i, HasLaw (Y i) ν P') (hindY : iIndepFun Y P') :
    ∀ l : ℝ, P {ω | l < Dminus μ X ω} = P' {ω | l < Dminus ν Y ω} := by
  intro l
  rw [tail_eq_pi P n hn μ hFμ X hlawX hindX l, tail_eq_pi P' n hn ν hFν Y hlawY hindY l]
  have : μ.map (cdf μ) = ν.map (cdf ν) :=
    Measure.ext_of_Iic _ _ (fun a => by rw [map_cdf_Iic μ hFμ, map_cdf_Iic ν hFν])
  rw [this]

end DMD
end MassartDKW.Tight

theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (P' : MeasureTheory.Measure Ω') [MeasureTheory.IsProbabilityMeasure P']
    (n : ℕ) (hn : 1 ≤ n) (μ ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
    (hFμ : Continuous (ProbabilityTheory.cdf μ)) (hFν : Continuous (ProbabilityTheory.cdf ν))
    (X : Fin n → Ω → ℝ) (hlawX : ∀ i, ProbabilityTheory.HasLaw (X i) μ P)
    (hindX : ProbabilityTheory.iIndepFun X P)
    (Y : Fin n → Ω' → ℝ) (hlawY : ∀ i, ProbabilityTheory.HasLaw (Y i) ν P')
    (hindY : ProbabilityTheory.iIndepFun Y P') :
    ∀ l : ℝ, P {ω | l < MassartDKW.Tight.Dminus μ X ω} =
      P' {ω | l < MassartDKW.Tight.Dminus ν Y ω} :=
  MassartDKW.Tight.DMD.main P P' n hn μ ν hFμ hFν X hlawX hindX Y hlawY hindY
