-- Prove2me | solution 1 for Avram2004.Russian.lemma2_ii_kappa
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:30:00.890483+00:00
-- url     : https://prove2.me/submissions/e8ed0ce4-3702-47e1-a88c-663ac7b4fd78

import Mathlib
import Definitions.hex_6b.hex_a6.Def_Avram2004_EXL_U08
import Definitions.hex_a7.hex_b2.Def_Avram2004_Russian_russianProblem
import Theorems.hex_df.hex_b8.Thm_Avram2004_EX_S_W_mono
import Theorems.hex_5d.hex_5d.Thm_Avram2004_EX_S_W_pos
import Theorems.hex_27.hex_13.Thm_Avram2004_EX_S_W_logconcave
import Theorems.hex_64.hex_a6.Thm_Avram2004_EX_S_exists_filtration

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.Russian.L2

open Avram2004 Avram2004.Markov92562e40

lemma W_strictMonoOn {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) : StrictMonoOn (Shared.W P X 0 q) (Ioi 0) := by
  have hmono : Monotone (Shared.W P X 0 q) := EX.S_W_mono 𝓕 P X hX hq
  have hpos : ∀ x, 0 < x → 0 < Shared.W P X 0 q x := fun x hx => EX.S_W_pos 𝓕 P X hX hq hx
  have hconc : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (Shared.W P X 0 q x)) :=
    EX.S_W_logconcave 𝓕 P X hX hq
  intro x hx y hy hxy
  by_contra hcon
  have heq : Shared.W P X 0 q x = Shared.W P X 0 q y := le_antisymm (hmono hxy.le) (not_lt.1 hcon)
  obtain ⟨u, hu, hWu⟩ := exists_Wq_ge 𝓕 P X hX hq (Shared.W P X 0 q x + 1)
  rw [← W_eq_Wq 𝓕 P X hX hq] at hWu
  set z := max u (y + 1) with hz
  have hyz : y < z := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hWz : Shared.W P X 0 q x + 1 ≤ Shared.W P X 0 q z := le_trans hWu (hmono (le_max_left _ _))
  have hx0 : (0:ℝ) < x := hx
  have hz0 : (0:ℝ) < z := by linarith [show (0:ℝ) < y from hy]
  set a := (z - y) / (z - x) with ha
  set b := (y - x) / (z - x) with hb
  have hzx : 0 < z - x := by linarith
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hzx.le
  have hb0 : 0 < b := div_pos (by linarith) hzx
  have hab : a + b = 1 := by rw [ha, hb]; field_simp; ring
  have hcomb : a • x + b • z = y := by
    simp only [smul_eq_mul]; rw [ha, hb]; field_simp; ring
  have h := hconc.2 (show x ∈ Ioi (0:ℝ) from hx0) (show z ∈ Ioi (0:ℝ) from hz0) ha0 hb0.le hab
  rw [hcomb] at h
  simp only [smul_eq_mul] at h
  rw [← heq] at h
  have hlog : Real.log (Shared.W P X 0 q x) < Real.log (Shared.W P X 0 q z) :=
    Real.log_lt_log (hpos x hx0) (by linarith)
  have : b * Real.log (Shared.W P X 0 q x) < b * Real.log (Shared.W P X 0 q z) :=
    mul_lt_mul_of_pos_left hlog hb0
  have hab' : a = 1 - b := by linarith
  rw [hab'] at h
  nlinarith

noncomputable def fR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (q x : ℝ) : ℝ :=
  Shared.Z P X 0 q x - q * Shared.W P X 0 q x

lemma f_facts {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) (hκ : 1 < kap P X q) :
    StrictAntiOn (fR P X q) (Ici 0) ∧ Tendsto (fR P X q) atTop atBot ∧
      ContinuousOn (fR P X q) (Ioi 0) ∧ (∀ x ≤ 0, fR P X q x = 1) ∧
      Monotone (Shared.W P X 0 q) ∧ Continuous (Shared.Z P X 0 q) := by
  have hXL := hX.isSNLevy
  have hWeq := W_eq_Wq 𝓕 P X hX hq
  have hsc := isScaleFun_Wq' 𝓕 P X hX hq
  have hW0 : ∀ x ≤ 0, Shared.W P X 0 q x = 0 := by rw [hWeq]; exact hsc.2.1
  have hWi : ∀ b, IntegrableOn (Shared.W P X 0 q) (Ioc 0 b) := by
    rw [hWeq]; exact W_integrableOn_Ioc_of_scale hsc
  have hWc : ContinuousOn (Shared.W P X 0 q) (Ioi 0) := by rw [hWeq]; exact hsc.2.2.1
  have hZc : Continuous (Shared.Z P X 0 q) := by
    rw [Z_eq_Zf]; exact continuous_Zf hW0 hWi q
  have hmono : Monotone (Shared.W P X 0 q) := EX.S_W_mono 𝓕 P X hX hq
  have hpos : ∀ x, 0 < x → 0 < Shared.W P X 0 q x := fun x hx => EX.S_W_pos 𝓕 P X hX hq hx
  have hsm := W_strictMonoOn 𝓕 P X hX hq
  haveI := nuq_finite hq
  set ρ := ((nuq q).prod P).map (Ynr X) with hρ
  set c := q - q / kap P X q with hc
  have hc0 : 0 < c := by
    have : q / kap P X q < q := div_lt_self hq hκ
    linarith
  have hfG : ∀ u, 0 < u → fR P X q u = Gρ ρ q u - c * Shared.W P X 0 q u := by
    intro u hu
    unfold fR
    have := Gρ_eq 𝓕 P X hX hq hu
    rw [← hWeq] at this
    rw [Z_eq_Zf, hc, this]; ring
  have hle1 : ∀ u, Gρ ρ q u ≤ 1 := by
    intro u; unfold Gρ
    have := mul_nonneg hq.le (ENNReal.toReal_nonneg (a := ρ {w | -w ≤ u}))
    linarith
  have hanti : Antitone (Gρ ρ q) := Gρ_antitone hq.le
  have hf0 : ∀ x ≤ 0, fR P X q x = 1 := by
    intro x hx
    unfold fR
    rw [Canadized.AsmCR.Z_nonpos P X q x hq.le hx, hW0 x hx]; ring
  refine ⟨?_, ?_, ?_, hf0, hmono, hZc⟩
  · intro x hx y hy hxy
    have hy0 : 0 < y := lt_of_le_of_lt (show (0:ℝ) ≤ x from hx) hxy
    rw [hfG y hy0]
    rcases (show (0:ℝ) ≤ x from hx).eq_or_lt with h | h
    · rw [← h, hf0 0 le_rfl]
      have := hle1 y
      have := mul_pos hc0 (hpos y hy0)
      linarith
    · rw [hfG x h]
      have h1 := hanti hxy.le
      have h2 := hsm (show x ∈ Ioi (0:ℝ) from h) (show y ∈ Ioi (0:ℝ) from hy0) hxy
      have := mul_lt_mul_of_pos_left h2 hc0
      linarith
  · rw [tendsto_atBot]
    intro B
    obtain ⟨u, hu, hWu⟩ := exists_Wq_ge 𝓕 P X hX hq ((1 - B) / c)
    rw [← hWeq] at hWu
    filter_upwards [eventually_ge_atTop u] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le hu hx
    rw [hfG x hx0]
    have h1 := hle1 x
    have h2 : (1 - B) / c ≤ Shared.W P X 0 q x := le_trans hWu (hmono hx)
    have h3 : 1 - B ≤ c * Shared.W P X 0 q x := by
      rw [div_le_iff₀ hc0] at h2; linarith
    linarith
  · unfold fR
    exact hZc.continuousOn.sub (continuousOn_const.mul hWc)

lemma toShared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) : Exit.IsSNLevy P X :=
  ⟨hX.1, hX.2, hX.3, hX.4, hX.5, hX.6, hX.7, hX.8, hX.9⟩

lemma setup {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X)
    (r q : ℝ) (hψ : Shared.psi P X 1 = r) (hq : r < q) (hr : 0 ≤ r) :
    ∃ 𝓕 : Filtration ℝ≥0 m, Shared.IsSNLevyWrt 𝓕 P X ∧ 1 < kap P X q := by
  obtain ⟨𝓕, h𝓕⟩ := EX.S_exists_filtration P X (toShared hX)
  refine ⟨𝓕, h𝓕, ?_⟩
  exact (psi_lt_iff 𝓕 P X h𝓕 (by linarith) zero_le_one).1 (by rw [hψ]; exact hq)

theorem lemma2_i {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (hS : Shared.Standing P X)
    (r q : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r) (hq : r < q) :
    StrictAntiOn (fun x => Shared.Z P X 0 q x - q * Shared.W P X 0 q x) (Set.Ici 0) ∧
      Tendsto (fun x => Shared.Z P X 0 q x - q * Shared.W P X 0 q x) atTop atBot := by
  obtain ⟨𝓕, h𝓕, hκ⟩ := setup P X hX r q hψ hq hr
  obtain ⟨h1, h2, -⟩ := f_facts 𝓕 P X h𝓕 (by linarith) hκ
  exact ⟨h1, h2⟩

theorem lemma2_ii {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (hS : Shared.Standing P X)
    (r q : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r) (hq : r < q) :
    (q⁻¹ ≤ Function.rightLim (Shared.W P X 0 q) 0 → kappaStar P X q = 0) ∧
      (Function.rightLim (Shared.W P X 0 q) 0 < q⁻¹ →
        0 < kappaStar P X q ∧
          Shared.Z P X 0 q (kappaStar P X q) - q * Shared.W P X 0 q (kappaStar P X q) = 0 ∧
          ∀ x : ℝ, 0 ≤ x → Shared.Z P X 0 q x - q * Shared.W P X 0 q x = 0 → x = kappaStar P X q) := by
  obtain ⟨𝓕, h𝓕, hκ⟩ := setup P X hX r q hψ hq hr
  have hq0 : 0 < q := by linarith
  obtain ⟨hsa, hbot, hfc, hf0, hmono, hZc⟩ := f_facts 𝓕 P X h𝓕 hq0 hκ
  set L := Function.rightLim (Shared.W P X 0 q) 0 with hL
  have hWt : Tendsto (Shared.W P X 0 q) (𝓝[>] 0) (𝓝 L) := hmono.tendsto_rightLim 0
  have hZt : Tendsto (Shared.Z P X 0 q) (𝓝[>] 0) (𝓝 1) := by
    have h := (hZc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Canadized.AsmCR.Z_nonpos P X q 0 hq0.le le_rfl] at h
  have hft : Tendsto (fR P X q) (𝓝[>] 0) (𝓝 (1 - q * L)) := hZt.sub (hWt.const_mul q)

  have hS_eq : {x : ℝ | Shared.Z P X 0 q x ≤ q * Shared.W P X 0 q x} = {x | 0 < x ∧ fR P X q x ≤ 0} := by
    ext x
    simp only [mem_setOf_eq, fR, sub_nonpos]
    constructor
    · intro h
      refine ⟨?_, h⟩
      by_contra hx
      push Not at hx
      have := hf0 x hx
      unfold fR at this
      linarith
    · exact fun h => h.2
  have hks : kappaStar P X q = sInf {x | 0 < x ∧ fR P X q x ≤ 0} := by
    unfold kappaStar; rw [hS_eq]
  have hle_lim : ∀ x, 0 < x → fR P X q x ≤ 1 - q * L := by
    intro x hx
    apply ge_of_tendsto hft
    filter_upwards [Ioo_mem_nhdsGT hx] with y hy
    exact (hsa (show y ∈ Ici (0:ℝ) from le_of_lt hy.1) (show x ∈ Ici (0:ℝ) from hx.le) hy.2).le
  refine ⟨fun hL1 => ?_, fun hL1 => ?_⟩
  · have hset : {x | 0 < x ∧ fR P X q x ≤ 0} = Ioi (0:ℝ) := by
      ext x
      simp only [mem_setOf_eq, mem_Ioi]
      constructor
      · exact fun h => h.1
      · intro hx
        refine ⟨hx, le_trans (hle_lim x hx) ?_⟩
        have : 1 ≤ q * L := by
          have := mul_le_mul_of_nonneg_left hL1 hq0.le
          rwa [mul_inv_cancel₀ hq0.ne'] at this
        linarith
    rw [hks, hset, csInf_Ioi]
  · have hpos : 0 < 1 - q * L := by
      have := mul_lt_mul_of_pos_left hL1 hq0
      rw [mul_inv_cancel₀ hq0.ne'] at this
      linarith
    obtain ⟨a, ha0, hfa⟩ : ∃ a, 0 < a ∧ 0 < fR P X q a := by
      have hev : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < fR P X q y := hft.eventually (lt_mem_nhds hpos)
      obtain ⟨y, hy⟩ := (hev.and self_mem_nhdsWithin).exists
      exact ⟨y, hy.2, hy.1⟩
    obtain ⟨b, hab, hfb⟩ : ∃ b, a < b ∧ fR P X q b < 0 := by
      have := ((tendsto_atBot.1 hbot) (-1)).and (eventually_gt_atTop a)
      obtain ⟨b, hb⟩ := this.exists
      exact ⟨b, hb.2, by linarith [hb.1]⟩
    obtain ⟨ρ, hρ, hfρ⟩ : ∃ ρ ∈ Icc a b, fR P X q ρ = 0 := by
      have hcont : ContinuousOn (fR P X q) (Icc a b) :=
        hfc.mono (fun y hy => lt_of_lt_of_le ha0 hy.1)
      exact intermediate_value_Icc' hab.le hcont ⟨hfb.le, hfa.le⟩
    have hρ0 : 0 < ρ := lt_of_lt_of_le ha0 hρ.1
    have hset : {x | 0 < x ∧ fR P X q x ≤ 0} = Ici ρ := by
      ext x
      simp only [mem_setOf_eq, mem_Ici]
      constructor
      · rintro ⟨hx, hfx⟩
        by_contra hlt
        push Not at hlt
        have := hsa (show x ∈ Ici (0:ℝ) from hx.le) (show ρ ∈ Ici (0:ℝ) from hρ0.le) hlt
        linarith
      · intro hx
        refine ⟨lt_of_lt_of_le hρ0 hx, ?_⟩
        rcases hx.eq_or_lt with h | h
        · rw [← h, hfρ]
        · have := hsa (show ρ ∈ Ici (0:ℝ) from hρ0.le) (show x ∈ Ici (0:ℝ) from (hρ0.trans h).le) h
          linarith
    have hkρ : kappaStar P X q = ρ := by rw [hks, hset, csInf_Ici]
    refine ⟨by rw [hkρ]; exact hρ0, ?_, ?_⟩
    · rw [hkρ]; exact hfρ
    · intro x hx hfx
      rw [hkρ]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hsa (show x ∈ Ici (0:ℝ) from hx) (show ρ ∈ Ici (0:ℝ) from hρ0.le) h
        unfold fR at this hfρ
        linarith
      · have := hsa (show ρ ∈ Ici (0:ℝ) from hρ0.le) (show x ∈ Ici (0:ℝ) from hx) h
        unfold fR at this hfρ
        linarith

end Avram2004.Russian.L2

open MeasureTheory ProbabilityTheory Filter Topology Avram2004 Avram2004.Russian in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (hS : Shared.Standing P X)
    (r q : ℝ) (hr : 0 ≤ r) (hψ : Shared.psi P X 1 = r) (hq : r < q) :
    (q⁻¹ ≤ Function.rightLim (Shared.W P X 0 q) 0 → kappaStar P X q = 0) ∧
      (Function.rightLim (Shared.W P X 0 q) 0 < q⁻¹ →
        0 < kappaStar P X q ∧
          Shared.Z P X 0 q (kappaStar P X q) - q * Shared.W P X 0 q (kappaStar P X q) = 0 ∧
          ∀ x : ℝ, 0 ≤ x → Shared.Z P X 0 q x - q * Shared.W P X 0 q x = 0 → x = kappaStar P X q) :=
  Avram2004.Russian.L2.lemma2_ii P X hX hS r q hr hψ hq
