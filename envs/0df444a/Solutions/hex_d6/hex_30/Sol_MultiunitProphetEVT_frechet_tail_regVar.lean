-- Prove2me | solution 1 for MultiunitProphetEVT.frechet_tail_regVar
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:33:46.185594+00:00
-- url     : https://prove2.me/submissions/1b031042-b699-41fe-b19f-c87a34877c49

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_bf.hex_18.Thm_MultiunitProphetEVT_frechet_quantile_regVar

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

private lemma quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (v : ℝ) : ResAllocGaps.quantile μ p ≤ v ↔ p ≤ cdf μ v := by
  set S := {w : ℝ | p ≤ cdf μ w} with hS
  have hbdd : BddBelow S := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0)).exists
    refine ⟨w, fun s hs => ?_⟩
    by_contra h
    push Not at h
    have := (cdf μ).mono h.le
    simp only [hS, mem_ofPred_eq] at hs
    linarith
  have hne : S.Nonempty := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp1)).exists
    exact ⟨w, hw.le⟩
  have hq : ResAllocGaps.quantile μ p = sInf S := rfl
  constructor
  · intro hqv
    have hup : ∀ w, v < w → p ≤ cdf μ w := by
      intro w hw
      obtain ⟨s, hs, hsw⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt (hq ▸ hqv) hw)
      exact le_trans hs ((cdf μ).mono hsw.le)
    have hrc : Tendsto (cdf μ) (nhdsWithin v (Ioi v)) (nhds (cdf μ v)) :=
      ((cdf μ).right_continuous v).mono Ioi_subset_Ici_self
    exact ge_of_tendsto hrc (eventually_nhdsWithin_of_forall fun w hw => hup w hw)
  · intro h
    rw [hq]
    exact csInf_le hbdd h

private lemma quantile_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {p q : ℝ} (hp0 : 0 < p)
    (hq1 : q < 1) (hpq : p ≤ q) : ResAllocGaps.quantile μ p ≤ ResAllocGaps.quantile μ q := by
  rw [quantile_le_iff μ hp0 (lt_of_le_of_lt hpq hq1)]
  exact le_trans hpq ((quantile_le_iff μ (lt_of_lt_of_le hp0 hpq) hq1 _).mp le_rfl)

private lemma U_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) :
    U μ s ≤ U μ t := by
  unfold U
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  apply quantile_mono μ
  · rw [sub_pos, div_lt_one hs0]; exact hs
  · have : 0 < 1 / t := by positivity
    linarith
  · have : 1 / t ≤ 1 / s := one_div_le_one_div_of_le hs0 hst
    linarith

/-- `U(1/F̄(x)) ≤ x` and `x < U((1+ε)/F̄(x))` when `0 < F(x) < 1`. -/
private lemma U_sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ] {x ε : ℝ} (hε : 0 < ε)
    (hF0 : 0 < cdf μ x) (hF1 : cdf μ x < 1) :
    U μ (1 / tailF μ x) ≤ x ∧ x < U μ ((1 + ε) * (1 / tailF μ x)) := by
  have hT : 0 < tailF μ x := by unfold tailF; linarith
  have hT1 : tailF μ x < 1 := by unfold tailF; linarith
  constructor
  · unfold U
    rw [one_div_one_div, quantile_le_iff μ (by unfold tailF; linarith) (by unfold tailF; linarith)]
    unfold tailF; linarith
  · unfold U
    have hp : 1 - 1 / ((1 + ε) * (1 / tailF μ x)) = 1 - tailF μ x / (1 + ε) := by
      field_simp
    rw [hp]
    have hlt : cdf μ x < 1 - tailF μ x / (1 + ε) := by
      have : tailF μ x / (1 + ε) < tailF μ x := div_lt_self hT (by linarith)
      unfold tailF at this ⊢; linarith
    have hp0 : 0 < 1 - tailF μ x / (1 + ε) := by linarith
    have hp1 : 1 - tailF μ x / (1 + ε) < 1 := by
      have : 0 < tailF μ x / (1 + ε) := by positivity
      linarith
    by_contra hc
    push Not at hc
    have := (quantile_le_iff μ hp0 hp1 x).mp hc
    linarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 < γ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    (∀ x : ℝ, 0 < tailF μ x) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun x : ℝ => tailF μ (c * x) / tailF μ x) atTop
        (nhds (c ^ (-1 / γ))) := by
  obtain ⟨hU, hrv⟩ := frechet_quantile_regVar μ γ hγ hD
  have hpos : ∀ x : ℝ, 0 < tailF μ x := by
    intro x
    by_contra hc
    push Not at hc
    have hF : cdf μ x = 1 := le_antisymm (cdf_le_one μ x) (by unfold tailF at hc; linarith)
    obtain ⟨t, ht⟩ := (hU.eventually (eventually_gt_atTop (max x 0))).and
      (eventually_gt_atTop (2 : ℝ)) |>.exists
    have hp0 : 0 < 1 - 1 / t := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith [ht.2]
    have hp1 : 1 - 1 / t < 1 := by
      have : 0 < 1 / t := one_div_pos.mpr (by linarith [ht.2])
      linarith
    have h1 := (quantile_le_iff μ hp0 hp1 x).mpr (by rw [hF]; linarith)
    have h2 : U μ t ≤ x := h1
    linarith [le_max_left x 0, ht.1]
  refine ⟨hpos, fun c hc => ?_⟩
  have htail0 : Tendsto (tailF μ) atTop (nhds 0) := by
    have := (tendsto_cdf_atTop μ).const_sub (1 : ℝ)
    rw [sub_self] at this; exact this
  have htx : Tendsto (fun x : ℝ => 1 / tailF μ x) atTop atTop := by
    have : Tendsto (tailF μ) atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨htail0, Eventually.of_forall hpos⟩
    have h := this.inv_tendsto_nhdsGT_zero
    refine h.congr (fun x => ?_)
    simp [one_div]
  have hcx : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hF0 : ∀ᶠ x : ℝ in atTop, 0 < cdf μ x :=
    (tendsto_cdf_atTop μ).eventually (lt_mem_nhds one_pos)
  have hF0c : ∀ᶠ x : ℝ in atTop, 0 < cdf μ (c * x) := hcx.eventually hF0
  have hF1 : ∀ x, cdf μ x < 1 := fun x => by have := hpos x; unfold tailF at this; linarith
  set L := c ^ (-1 / γ) with hL
  have hLpos : 0 < L := by positivity
  have hc1 : c ^ (1 / γ) * L = 1 := by
    rw [hL, ← Real.rpow_add hc, show 1 / γ + -1 / γ = 0 by ring, Real.rpow_zero]
  -- core two-sided bound
  have hcore : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      L / (1 + ε) ^ 2 < tailF μ (c * x) / tailF μ x ∧
        tailF μ (c * x) / tailF μ x < L * (1 + ε) ^ 2 := by
    intro ε hε
    set lam := c ^ (1 / γ) / (1 + ε) with hlam
    set mu := c ^ (1 / γ) * (1 + ε) with hmu
    have hlam0 : 0 < lam := by positivity
    have hmu0 : 0 < mu := by positivity
    have hlamγ : lam ^ γ < c := by
      rw [hlam, Real.div_rpow (by positivity) (by linarith), ← Real.rpow_mul hc.le,
        one_div_mul_cancel hγ.ne', Real.rpow_one]
      exact div_lt_self hc (Real.one_lt_rpow (by linarith) hγ)
    have hmuγ : c < mu ^ γ := by
      rw [hmu, Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_mul hc.le,
        one_div_mul_cancel hγ.ne', Real.rpow_one]
      exact lt_mul_of_one_lt_right hc (Real.one_lt_rpow (by linarith) hγ)
    have hA := (hrv lam hlam0).comp htx
    have hB := (hrv mu hmu0).comp (htx.const_mul_atTop (show (0 : ℝ) < 1 + ε by linarith))
    filter_upwards [hA.eventually (gt_mem_nhds hlamγ), hB.eventually (lt_mem_nhds hmuγ),
      htx.eventually (hU.eventually (eventually_gt_atTop 0)),
      (htx.const_mul_atTop (show (0 : ℝ) < 1 + ε by linarith)).eventually
        (hU.eventually (eventually_gt_atTop 0)), hF0, hF0c,
      htx.eventually (eventually_gt_atTop (1 / (mu * (1 + ε))))] with x hAx hBx hUt hUt' hFx hFcx hbig
    simp only [Function.comp] at hAx hBx hUt hUt'
    obtain ⟨hsx1, hsx2⟩ := U_sandwich μ hε hFx (hF1 x)
    obtain ⟨hsc1, hsc2⟩ := U_sandwich μ hε hFcx (hF1 (c * x))
    set t := 1 / tailF μ x with ht
    set s := 1 / tailF μ (c * x) with hs
    have htpos : 0 < t := one_div_pos.mpr (hpos _)
    have hspos : 0 < s := one_div_pos.mpr (hpos _)
    have hs1 : 1 < s := by
      rw [hs, lt_div_iff₀ (hpos _), one_mul]; unfold tailF; linarith
    have hbig' : 1 < mu * ((1 + ε) * t) := by
      have h1 : 0 < mu * (1 + ε) := by positivity
      rw [div_lt_iff₀ h1] at hbig; linarith
    have hratio : tailF μ (c * x) / tailF μ x = t / s := by
      rw [ht, hs]; field_simp
    rw [hratio]
    constructor
    · -- s < mu (1+ε) t
      have hlt : s < mu * ((1 + ε) * t) := by
        by_contra hge
        push Not at hge
        have hmono := U_mono μ hbig' hge
        rw [lt_div_iff₀ hUt'] at hBx
        have : U μ s ≤ c * x := hsc1
        nlinarith
      rw [lt_div_iff₀ hspos]
      calc L / (1 + ε) ^ 2 * s < L / (1 + ε) ^ 2 * (mu * ((1 + ε) * t)) := by
            gcongr
        _ = (c ^ (1 / γ) * L) * t := by
            rw [hmu]
            have h1ε : (0 : ℝ) < 1 + ε := by linarith
            field_simp
        _ = t := by rw [hc1, one_mul]
    · -- lam t < (1+ε) s
      have hlt : lam * t < (1 + ε) * s := by
        by_contra hge
        push Not at hge
        have hmono := U_mono μ (show 1 < (1 + ε) * s by nlinarith) hge
        rw [div_lt_iff₀ hUt] at hAx
        nlinarith
      rw [div_lt_iff₀ hspos]
      have : t = (lam * t) * (1 + ε) * L := by
        have h1ε : (0 : ℝ) < 1 + ε := by linarith
        have : (lam * t) * (1 + ε) * L = (c ^ (1 / γ) * L) * t := by
          rw [hlam]; field_simp
        rw [this, hc1, one_mul]
      rw [this]
      have h1ε : (0 : ℝ) < 1 + ε := by linarith
      calc lam * t * (1 + ε) * L < (1 + ε) * s * (1 + ε) * L := by gcongr
        _ = L * (1 + ε) ^ 2 * s := by ring
  rw [tendsto_order]
  constructor
  · intro l hl
    rcases le_or_gt l 0 with hl0 | hl0
    · exact Eventually.of_forall fun x => lt_of_le_of_lt hl0 (div_pos (hpos _) (hpos _))
    set ε := min 1 ((L / l - 1) / 4) with hε
    have hLl : 1 < L / l := by rw [lt_div_iff₀ hl0]; linarith
    have hεpos : 0 < ε := lt_min one_pos (by linarith)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ (L / l - 1) / 4 := min_le_right _ _
    filter_upwards [hcore ε hεpos] with x hx
    refine lt_trans ?_ hx.1
    rw [lt_div_iff₀ (by positivity)]
    have : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith
    have : l * (1 + 3 * ε) < L := by
      have := (lt_div_iff₀ hl0).mp (show 1 + 3 * ε < L / l by linarith)
      linarith
    nlinarith
  · intro u hu
    set ε := min 1 ((u / L - 1) / 4) with hε
    have huL : 1 < u / L := by rw [lt_div_iff₀ hLpos]; linarith
    have hεpos : 0 < ε := lt_min one_pos (by linarith)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ (u / L - 1) / 4 := min_le_right _ _
    filter_upwards [hcore ε hεpos] with x hx
    refine lt_trans hx.2 ?_
    have : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith
    have : L * (1 + 3 * ε) < u := by
      have := (lt_div_iff₀ hLpos).mp (show 1 + 3 * ε < u / L by linarith)
      linarith
    nlinarith
