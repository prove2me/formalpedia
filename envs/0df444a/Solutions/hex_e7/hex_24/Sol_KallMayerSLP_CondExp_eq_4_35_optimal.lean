-- Prove2me | solution 1 for KallMayerSLP.CondExp.eq_4_35_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:23:14.423181+00:00
-- url     : https://prove2.me/submissions/a21da145-3ea0-4707-ba72-0f8bef4168d6

-- Scalar CVaR foundation adapted from the Apache-2.0 licensed accepted
-- RUCVaR.MinFormula.theorem_10 source, submission 6c873573-25a3-4c41-9e5f-789a008b152c.
import Mathlib
import Definitions.hex_ed.hex_32.Def_MultistageStochastic_RiskFunctional
import Definitions.hex_22.hex_a0.Def_KallMayerSLP_CondExp_IsQuantile
import Definitions.hex_0b.hex_25.Def_KallMayerSLP_CondExp_cvarObjective
import Definitions.hex_c4.hex_88.Def_KallMayerSLP_CondExp_cvar
import Definitions.hex_02.hex_58.Def_KallMayerSLP_CondExp_wC

set_option autoImplicit false
set_option maxHeartbeats 1500000
open MeasureTheory Filter Topology

namespace CVaRProof

open MeasureTheory

noncomputable def lowerQuantile (ν : Measure ℝ) (β : ℝ) : ℝ :=
  sInf {a : ℝ | β ≤ ν.real (Set.Iic a)}

noncomputable def upperQuantile (ν : Measure ℝ) (β : ℝ) : ℝ :=
  sInf {a : ℝ | β < ν.real (Set.Iic a)}

noncomputable def scalarObjective (ν : Measure ℝ) (β a : ℝ) : ℝ :=
  a + (1 - β)⁻¹ * ∫ z, max (z - a) 0 ∂ν

end CVaRProof


namespace CVaRProof

open MeasureTheory

lemma hinge_difference_le (z a b : ℝ) :
    max (z - a) 0 - max (z - b) 0 ≤ |a - b| := by
  have hab : b - a ≤ |a - b| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have h0 : 0 ≤ |a - b| := abs_nonneg _
  have h1 := le_max_left (z - b) 0
  have h2 := le_max_right (z - b) 0
  apply sub_le_iff_le_add.mpr
  apply max_le <;> linarith

lemma hinge_abs_difference (z a b : ℝ) :
    |max (z - a) 0 - max (z - b) 0| ≤ |a - b| := by
  apply abs_le.mpr
  constructor
  · have h := hinge_difference_le z b a
    rw [abs_sub_comm b a] at h
    linarith
  · exact hinge_difference_le z a b

lemma hinge_chord_lower (z a b : ℝ) (hab : a ≤ b) :
    -(b - a) * (if a < z then 1 else 0) ≤
      max (z - b) 0 - max (z - a) 0 := by
  split_ifs with hz
  · by_cases hzb : b ≤ z
    · rw [max_eq_left (by linarith : 0 ≤ z - b),
        max_eq_left (by linarith : 0 ≤ z - a)]
      ring_nf
      exact le_refl _
    · rw [max_eq_right (by linarith : z - b ≤ 0),
        max_eq_left (by linarith : 0 ≤ z - a)]
      linarith
  · rw [max_eq_right (by linarith : z - b ≤ 0),
      max_eq_right (by linarith : z - a ≤ 0)]
    simp

lemma hinge_chord_upper (z a b : ℝ) (hab : a ≤ b) :
    max (z - b) 0 - max (z - a) 0 ≤
      -(b - a) * (if b ≤ z then 1 else 0) := by
  split_ifs with hz
  · rw [max_eq_left (by linarith : 0 ≤ z - b),
      max_eq_left (by linarith : 0 ≤ z - a)]
    ring_nf
    exact le_refl _
  · rw [max_eq_right (by linarith : z - b ≤ 0)]
    have h := le_max_right (z - a) 0
    simp only [mul_zero]
    linarith

lemma hinge_integrable (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hi : Integrable (fun z : ℝ => z) ν) (a : ℝ) :
    Integrable (fun z => max (z - a) 0) ν := by
  exact (hi.sub (integrable_const a)).sup (integrable_const 0)

end CVaRProof


namespace CVaRProof

open MeasureTheory

lemma hinge_convex (z x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    max (z - (a * x + b * y)) 0 ≤ a * max (z - x) 0 + b * max (z - y) 0 := by
  have hxa := mul_le_mul_of_nonneg_left (le_max_left (z-x) 0) ha
  have hyb := mul_le_mul_of_nonneg_left (le_max_left (z-y) 0) hb
  have hxa0 := mul_nonneg ha (le_max_right (z-x) 0)
  have hyb0 := mul_nonneg hb (le_max_right (z-y) 0)
  have hz := congrArg (fun t : ℝ => t * z) hab
  apply max_le <;> nlinarith

lemma scalarObjective_convex (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℝ => z) ν) {β : ℝ} (hβ : β < 1) :
    ConvexOn ℝ Set.univ (scalarObjective ν β) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := integral_mono (hinge_integrable ν hi (a*x+b*y))
    (((hinge_integrable ν hi x).const_mul a).add ((hinge_integrable ν hi y).const_mul b))
    (fun z => hinge_convex z x y a b ha hb hab)
  simp only [Pi.add_def, integral_add ((hinge_integrable ν hi x).const_mul a)
    ((hinge_integrable ν hi y).const_mul b), integral_const_mul] at h
  have hp : 0 ≤ (1-β)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hβ).le
  have hh := mul_le_mul_of_nonneg_left h hp
  simp only [scalarObjective, smul_eq_mul]
  nlinarith

lemma scalarObjective_continuous (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℝ => z) ν) {β : ℝ} (hβ : β < 1) :
    Continuous (scalarObjective ν β) := by
  exact continuousOn_univ.mp ((scalarObjective_convex ν hi hβ).continuousOn isOpen_univ)

end CVaRProof


namespace CVaRProof

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem cdf_left_eq (a : ℝ) : Function.leftLim (cdf ν) a = ν.real (Iio a) := by
  have hn : 0 ≤ Function.leftLim (cdf ν) a :=
    (cdf_nonneg ν (a - 1)).trans ((monotone_cdf ν).le_leftLim (by linarith))
  have he := (cdf ν).measure_Iio (tendsto_cdf_atBot ν) a
  rw [measure_cdf ν, sub_zero] at he
  rw [measureReal_def, he, ENNReal.toReal_ofReal hn]

theorem cdf_left_tendsto (a : ℝ) :
    Tendsto (fun b => ν.real (Iic b)) (𝓝[<] a) (𝓝 (ν.real (Iio a))) := by
  have h := (monotone_cdf ν).tendsto_leftLim a
  rw [cdf_left_eq] at h
  exact h.congr (fun b => cdf_eq_real ν b)

theorem cdf_right_tendsto (a : ℝ) :
    Tendsto (fun b => ν.real (Iic b)) (𝓝[>] a) (𝓝 (ν.real (Iic a))) := by
  have h : Tendsto (cdf ν) (𝓝[>] a) (𝓝 (cdf ν a)) :=
    ((cdf ν).right_continuous a).mono Ioi_subset_Ici_self
  rw [cdf_eq_real] at h
  exact h.congr (fun b => cdf_eq_real ν b)

theorem cdf_below_exists {β : ℝ} (hβ : 0 < β) :
    ∃ a : ℝ, ν.real (Iic a) < β := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hβ)).exists
  exact ⟨a, by simpa only [cdf_eq_real] using ha⟩

theorem cdf_above_exists {β : ℝ} (hβ : β < 1) :
    ∃ a : ℝ, β < ν.real (Iic a) := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hβ)).exists
  exact ⟨a, by simpa only [cdf_eq_real] using ha⟩

theorem quantile_sets {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ({a : ℝ | β ≤ ν.real (Iic a)}).Nonempty ∧
    BddBelow {a : ℝ | β ≤ ν.real (Iic a)} ∧
    ({a : ℝ | β < ν.real (Iic a)}).Nonempty ∧
    BddBelow {a : ℝ | β < ν.real (Iic a)} := by
  obtain ⟨a, ha⟩ := cdf_below_exists ν hβ0
  obtain ⟨b, hb⟩ := cdf_above_exists ν hβ1
  have hlow : ∀ z, β ≤ ν.real (Iic z) → a ≤ z := by
    intro z hz
    by_contra hn
    have hm := (monotone_cdf ν) (le_of_lt (lt_of_not_ge hn))
    rw [cdf_eq_real, cdf_eq_real] at hm
    linarith
  exact ⟨⟨b, hb.le⟩, ⟨a, fun z hz => hlow z hz⟩,
    ⟨b, hb⟩, ⟨a, fun z hz => hlow z hz.le⟩⟩

theorem cdf_left_le_cdf (a : ℝ) : ν.real (Iio a) ≤ ν.real (Iic a) := by
  exact measureReal_mono Iio_subset_Iic_self

theorem cdf_le_left {a b : ℝ} (hab : a < b) :
    ν.real (Iic a) ≤ ν.real (Iio b) := by
  exact measureReal_mono (Iic_subset_Iio.mpr hab)

theorem cdf_right_witness {a β : ℝ} (h : ν.real (Iic a) < β) :
    ∃ b, a < b ∧ ν.real (Iic b) < β := by
  have he := (cdf_right_tendsto ν a).eventually (gt_mem_nhds h)
  have hs : ∀ᶠ b in 𝓝[>] a, a < b := self_mem_nhdsWithin
  obtain ⟨b, hb, hc⟩ := (hs.and he).exists
  exact ⟨b, hb, hc⟩

theorem cdf_left_witness {a β : ℝ} (h : β < ν.real (Iio a)) :
    ∃ b, b < a ∧ β < ν.real (Iic b) := by
  have he := (cdf_left_tendsto ν a).eventually (lt_mem_nhds h)
  have hs : ∀ᶠ b in 𝓝[<] a, b < a := self_mem_nhdsWithin
  obtain ⟨b, hb, hc⟩ := (hs.and he).exists
  exact ⟨b, hb, hc⟩

end CVaRProof


namespace CVaRProof

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ}

theorem lowerQuantile_le_iff (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℝ) :
    lowerQuantile ν β ≤ a ↔ β ≤ ν.real (Iic a) := by
  obtain ⟨hne, hbd, _, _⟩ := quantile_sets ν hβ0 hβ1
  have hstrict : ∀ b, lowerQuantile ν β < b → β ≤ ν.real (Iic b) := by
    intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_lt_of_csInf_lt hne hb
    exact hc.trans (by simpa only [cdf_eq_real] using (monotone_cdf ν) hcb.le)
  have hq : β ≤ ν.real (Iic (lowerQuantile ν β)) := by
    apply ge_of_tendsto (cdf_right_tendsto ν (lowerQuantile ν β))
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact hstrict b hb
  constructor
  · intro ha
    exact hq.trans (by simpa only [cdf_eq_real] using (monotone_cdf ν) ha)
  · intro ha
    exact csInf_le hbd ha

theorem le_upperQuantile_iff (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℝ) :
    a ≤ upperQuantile ν β ↔ ν.real (Iio a) ≤ β := by
  obtain ⟨_, _, hne, hbd⟩ := quantile_sets ν hβ0 hβ1
  constructor
  · intro ha
    apply le_of_tendsto (cdf_left_tendsto ν a)
    filter_upwards [self_mem_nhdsWithin] with b hb
    apply le_of_not_gt
    intro hh
    have hle : upperQuantile ν β ≤ b := csInf_le hbd hh
    exact (not_le_of_gt hb) (ha.trans hle)
  · intro ha
    by_contra hn
    obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt hne (lt_of_not_ge hn)
    exact (not_lt_of_ge ((cdf_le_left ν hba).trans ha)) hb

theorem lowerQuantile_left (hβ0 : 0 < β) (hβ1 : β < 1) :
    ν.real (Iio (lowerQuantile ν β)) ≤ β := by
  apply le_of_tendsto (cdf_left_tendsto ν (lowerQuantile ν β))
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (lt_of_not_ge (fun h => (not_le_of_gt ha)
    ((lowerQuantile_le_iff ν hβ0 hβ1 a).mpr h))).le

theorem quantile_interval (hβ0 : 0 < β) (hβ1 : β < 1) :
    lowerQuantile ν β ≤ upperQuantile ν β ∧
    ∀ a, (ν.real (Iio a) ≤ β ∧ β ≤ ν.real (Iic a)) ↔
      a ∈ Icc (lowerQuantile ν β) (upperQuantile ν β) := by
  refine ⟨(le_upperQuantile_iff ν hβ0 hβ1 _).mpr
    (lowerQuantile_left ν hβ0 hβ1), ?_⟩
  intro a
  rw [mem_Icc, lowerQuantile_le_iff ν hβ0 hβ1,
    le_upperQuantile_iff ν hβ0 hβ1]
  exact and_comm

end CVaRProof


namespace CVaRProof

open MeasureTheory Set

lemma integral_indicator_one (ν : Measure ℝ) (s : Set ℝ) [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    ∫ z, (if z ∈ s then (1 : ℝ) else 0) ∂ν = ν.real s := by
  simpa [Set.indicator_apply] using
    (integral_indicator (μ := ν) (f := fun _ : ℝ => (1 : ℝ)) hs)

lemma scalarObjective_chord (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℝ => z) ν) {β a b : ℝ} (hβ : β < 1) (hab : a ≤ b) :
    (b-a)*(ν.real (Iic a)-β)/(1-β) ≤ scalarObjective ν β b - scalarObjective ν β a ∧
    scalarObjective ν β b - scalarObjective ν β a ≤ (b-a)*(ν.real (Iio b)-β)/(1-β) := by
  have ia : Integrable (fun z : ℝ => if a < z then (1 : ℝ) else 0) ν :=
    (integrable_const 1).indicator measurableSet_Ioi
  have ib : Integrable (fun z : ℝ => if b ≤ z then (1 : ℝ) else 0) ν :=
    (integrable_const 1).indicator measurableSet_Ici
  have hd := (hinge_integrable ν hi b).sub (hinge_integrable ν hi a)
  have hlo := integral_mono (ia.const_mul (-(b-a))) hd (fun z => hinge_chord_lower z a b hab)
  have hup := integral_mono hd (ib.const_mul (-(b-a))) (fun z => hinge_chord_upper z a b hab)
  simp only [Pi.sub_apply] at hlo hup
  rw [integral_const_mul, integral_sub (hinge_integrable ν hi b) (hinge_integrable ν hi a)] at hlo
  rw [integral_const_mul, integral_sub (hinge_integrable ν hi b) (hinge_integrable ν hi a)] at hup
  have hea : (∫ z : ℝ, (if a < z then (1 : ℝ) else 0) ∂ν) = 1-ν.real (Iic a) := by
    have h := integral_indicator_one ν (Ioi a) measurableSet_Ioi
    simp only [mem_Ioi] at h
    rw [h, ← compl_Iic,
      measureReal_compl measurableSet_Iic, probReal_univ]
  have heb : (∫ z : ℝ, (if b ≤ z then (1 : ℝ) else 0) ∂ν) = 1-ν.real (Iio b) := by
    have h := integral_indicator_one ν (Ici b) measurableSet_Ici
    simp only [mem_Ici] at h
    rw [h, ← compl_Iio,
      measureReal_compl measurableSet_Iio, probReal_univ]
  rw [hea] at hlo
  rw [heb] at hup
  have hp : 0 < (1-β)⁻¹ := inv_pos.mpr (sub_pos.mpr hβ)
  have hl := mul_le_mul_of_nonneg_left hlo hp.le
  have hu := mul_le_mul_of_nonneg_left hup hp.le
  have he : (1-β)⁻¹ * (1-β) = 1 := inv_mul_cancel₀ (sub_pos.mpr hβ).ne'
  simp only [scalarObjective, div_eq_mul_inv]
  constructor <;> nlinarith

end CVaRProof


namespace CVaRProof

open MeasureTheory Set

lemma scalarObjective_min_iff (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℝ => z) ν) {β : ℝ} (hβ : β < 1) (a : ℝ) :
    IsMinOn (scalarObjective ν β) univ a ↔
      ν.real (Iio a) ≤ β ∧ β ≤ ν.real (Iic a) := by
  have hd : 0 < 1-β := sub_pos.mpr hβ
  constructor
  · intro hm
    constructor
    · by_contra hn
      obtain ⟨b, hba, hb⟩ := cdf_left_witness ν (lt_of_not_ge hn)
      have hc := (scalarObjective_chord ν hi hβ hba.le).1
      have hp : 0 < (a-b)*(ν.real (Iic b)-β)/(1-β) :=
        div_pos (mul_pos (sub_pos.mpr hba) (sub_pos.mpr hb)) hd
      have hh : scalarObjective ν β a ≤ scalarObjective ν β b := hm (mem_univ b)
      linarith
    · by_contra hn
      obtain ⟨b, hab, hb⟩ := cdf_right_witness ν (lt_of_not_ge hn)
      have hc := (scalarObjective_chord ν hi hβ hab.le).2
      have hb' := (cdf_left_le_cdf ν b).trans_lt hb
      have hp : (b-a)*(ν.real (Iio b)-β)/(1-β) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hab) (sub_neg.mpr hb')) hd
      have hh : scalarObjective ν β a ≤ scalarObjective ν β b := hm (mem_univ b)
      linarith
  · rintro ⟨hl, hr⟩ b _
    change scalarObjective ν β a ≤ scalarObjective ν β b
    rcases le_total a b with hab | hba
    · have hc := (scalarObjective_chord ν hi hβ hab).1
      have hp : 0 ≤ (b-a)*(ν.real (Iic a)-β)/(1-β) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hr)) hd.le
      linarith
    · have hc := (scalarObjective_chord ν hi hβ hba).2
      have hp : (a-b)*(ν.real (Iio a)-β)/(1-β) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hba) (sub_nonpos.mpr hl)) hd.le
      linarith

lemma scalarObjective_argmin (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℝ => z) ν) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    {a | IsMinOn (scalarObjective ν β) univ a} =
      Icc (lowerQuantile ν β) (upperQuantile ν β) := by
  ext a
  exact (scalarObjective_min_iff ν hi hβ1 a).trans ((quantile_interval ν hβ0 hβ1).2 a)

lemma scalarObjective_min_lower (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℝ => z) ν) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsMinOn (scalarObjective ν β) univ (lowerQuantile ν β) := by
  have h := (quantile_interval ν hβ0 hβ1).1
  have hm : lowerQuantile ν β ∈ Icc (lowerQuantile ν β) (upperQuantile ν β) := ⟨le_rfl,h⟩
  rw [← scalarObjective_argmin ν hi hβ0 hβ1] at hm
  exact hm

end CVaRProof

namespace Round5DocsCVaR
open MeasureTheory KallMayerSLP.CondExp

theorem cdf_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ϑ : Ω → ℝ)
    (hϑ : Measurable ϑ) (z : ℝ) :
    (μ.map ϑ).real (Set.Iic z) = μ.real {ω | ϑ ω ≤ z} :=
  map_measureReal_apply hϑ measurableSet_Iic

theorem leftcdf_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ϑ : Ω → ℝ)
    (hϑ : Measurable ϑ) (z : ℝ) :
    (μ.map ϑ).real (Set.Iio z) = μ.real {ω | ϑ ω < z} :=
  map_measureReal_apply hϑ measurableSet_Iio

theorem lower_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ϑ : Ω → ℝ) (hϑ : Measurable ϑ) (α : ℝ) :
    CVaRProof.lowerQuantile (μ.map ϑ) α = MultistageStochastic.valueAtRisk μ ϑ α := by
  unfold CVaRProof.lowerQuantile MultistageStochastic.valueAtRisk
  congr 1
  ext z
  change (α ≤ (μ.map ϑ).real (Set.Iic z)) ↔ ENNReal.ofReal α ≤ μ {ω | ϑ ω ≤ z}
  rw [cdf_map μ ϑ hϑ z]
  exact (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).symm

theorem upper_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ϑ : Ω → ℝ) (hϑ : Measurable ϑ) (α : ℝ) :
    CVaRProof.upperQuantile (μ.map ϑ) α = sInf {z : ℝ | α < μ.real {ω | ϑ ω ≤ z}} := by
  unfold CVaRProof.upperQuantile
  congr 1
  ext z
  change (α < (μ.map ϑ).real (Set.Iic z)) ↔ α < μ.real {ω | ϑ ω ≤ z}
  rw [cdf_map μ ϑ hϑ z]

theorem objective_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ϑ : Ω → ℝ) (hϑ : Measurable ϑ) (α : ℝ) :
    CVaRProof.scalarObjective (μ.map ϑ) α = cvarObjective μ ϑ α := by
  funext z
  unfold CVaRProof.scalarObjective cvarObjective
  rw [one_div, integral_map_of_stronglyMeasurable hϑ (by fun_prop)]

theorem map_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ϑ : Ω → ℝ) (hϑ : Measurable ϑ) (hint : Integrable ϑ μ) :
    Integrable (fun z : ℝ => z) (μ.map ϑ) :=
  (integrable_map_measure (by fun_prop) hϑ.aemeasurable).mpr hint

theorem quantile_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ϑ : Ω → ℝ) (hϑ : Measurable ϑ) (α z : ℝ) :
    IsQuantile μ ϑ α z ↔
      (μ.map ϑ).real (Set.Iio z) ≤ α ∧ α ≤ (μ.map ϑ).real (Set.Iic z) := by
  have he : {ω | z ≤ ϑ ω} = ({ω | ϑ ω < z})ᶜ := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]
  have ht : μ.real {ω | z ≤ ϑ ω} = 1 - μ.real {ω | ϑ ω < z} := by
    rw [he, probReal_compl_eq_one_sub (measurableSet_lt hϑ measurable_const)]
  rw [IsQuantile, ht, cdf_map μ ϑ hϑ z, leftcdf_map μ ϑ hϑ z]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith⟩

theorem cvar_eq_of_min {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ϑ : Ω → ℝ) (α z : ℝ) (hm : IsMinOn (cvarObjective μ ϑ α) Set.univ z) :
    cvar μ ϑ α = cvarObjective μ ϑ α z := by
  have hl : IsLeast (Set.range (cvarObjective μ ϑ α)) (cvarObjective μ ϑ α z) := by
    refine ⟨⟨z, rfl⟩, ?_⟩
    rintro v ⟨t, rfl⟩
    exact hm (Set.mem_univ t)
  exact hl.csInf_eq

end Round5DocsCVaR

open MeasureTheory KallMayerSLP.CondExp

theorem solution {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : Ω → Fin n → ℝ) (h : Ω → ℝ) (htm : Measurable t)
    (hhm : Measurable h) (ht : ∀ i, Integrable (fun ω => t ω i) μ) (hh : Integrable h μ) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (c : Fin n → ℝ) (B : Set (Fin n → ℝ)) (xs : Fin n → ℝ) (zs : ℝ)
    (hxs : xs ∈ B)
    (hopt : IsMinOn (fun p : (Fin n → ℝ) × ℝ => c ⬝ᵥ p.1 + wC μ t h α p.1 p.2)
      {p | p.1 ∈ B} (xs, zs)) :
    IsQuantile μ (fun ω => t ω ⬝ᵥ xs - h ω) α zs ∧
      MultistageStochastic.valueAtRisk μ (fun ω => t ω ⬝ᵥ xs - h ω) α ≤ zs ∧
      cvar μ (fun ω => t ω ⬝ᵥ xs - h ω) α =
        cvarObjective μ (fun ω => t ω ⬝ᵥ xs - h ω) α zs := by
  let Y : Ω → ℝ := fun ω => t ω ⬝ᵥ xs - h ω
  have hY : Measurable Y := by
    dsimp [Y]
    unfold dotProduct
    exact (Finset.measurable_sum _ (fun i _ =>
      ((measurable_pi_apply i).comp htm).mul measurable_const)).sub hhm
  have hi : Integrable Y μ := by
    dsimp [Y]
    unfold dotProduct
    exact (integrable_finset_sum _ (fun i _ => (ht i).mul_const (xs i))).sub hh
  letI : IsProbabilityMeasure (μ.map Y) := μ.isProbabilityMeasure_map hY.aemeasurable
  have hm : IsMinOn (cvarObjective μ Y α) Set.univ zs := by
    intro z hz
    have h := hopt (show (xs, z) ∈ {p : (Fin n → ℝ) × ℝ | p.1 ∈ B} from hxs)
    change c ⬝ᵥ xs + cvarObjective μ Y α zs ≤ c ⬝ᵥ xs + cvarObjective μ Y α z at h
    change cvarObjective μ Y α zs ≤ cvarObjective μ Y α z
    exact le_of_add_le_add_left h
  have hsm : IsMinOn (CVaRProof.scalarObjective (μ.map Y) α) Set.univ zs := by
    simpa only [Round5DocsCVaR.objective_map μ Y hY α] using hm
  have hprob := (CVaRProof.scalarObjective_min_iff (μ.map Y)
    (Round5DocsCVaR.map_integrable μ Y hY hi) hα1 zs).mp hsm
  have hquant := (Round5DocsCVaR.quantile_iff μ Y hY α zs).mpr hprob
  have hvar : MultistageStochastic.valueAtRisk μ Y α ≤ zs := by
    have h := (CVaRProof.lowerQuantile_le_iff (μ.map Y) hα0 hα1 zs).mpr hprob.2
    simpa only [Round5DocsCVaR.lower_map μ Y hY α] using h
  exact ⟨hquant, hvar, Round5DocsCVaR.cvar_eq_of_min μ Y α zs hm⟩
