-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.fundedPaymentCap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:52:47.890721+00:00
-- url     : https://prove2.me/submissions/6d928d16-6270-45b0-a8f4-3d1958672392

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_a4.hex_be.Thm_LoeffenRenaud2010_Bridges_actual_dividend_stieltjes_cell_mass

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) (ω : Ω)
    (t : ℝ≥0) (B : ℝ) (hB : 0 ≤ B)
    (hcap : ∀ s ≤ t, x + L.X s ω ≤ B) :
    rightLimit D t ω ≤ B := by
  let d (s : ℝ≥0) := D s ω
  let e (s : ℝ≥0) := rightLimit D s ω
  have hd : Monotone d := hD.1.2.1 ω
  have he (s : ℝ≥0) : d s ≤ e s := by
    exact le_csInf (Set.range_nonempty _) (fun y ⟨r, hr⟩ => hr ▸ hd r.2.le)
  have hel (s r : ℝ≥0) (hsr : s < r) : e s ≤ d r := by
    exact csInf_le ⟨d s, fun y ⟨z,hz⟩ => hz ▸ hd z.2.le⟩ ⟨⟨r,hsr⟩,rfl⟩
  change e t ≤ B
  by_contra ht
  have htb : B < e t := lt_of_not_ge ht
  let C : Set ℝ≥0 := {u | B < e u}
  have hCt : t ∈ C := htb
  have hne : C.Nonempty := ⟨t,hCt⟩
  have hbd : BddBelow C := ⟨0,fun _ _ => zero_le⟩
  let a := sInf C
  have hat : a ≤ t := csInf_le hbd hCt
  have hprev (r : ℝ≥0) (hr : r < a) : d r ≤ B := by
    refine (he r).trans (le_of_not_gt (fun he' => ?_))
    exact (not_le_of_gt hr) (csInf_le hbd (show r ∈ C from he'))
  have ha : d a ≤ B := by
    by_cases h0 : a = 0
    · simpa [d, h0, hD.1.1 ω] using hB
    · have hpos : 0 < a := lt_of_le_of_ne zero_le (Ne.symm h0)
      letI : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
      have hlim : Tendsto d (𝓝[<] a) (𝓝 (d a)) :=
        (hD.1.2.2.1 ω a).mono Iio_subset_Iic_self
      apply le_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hprev r hr
  have hea : e a ≤ B := by
    have hh := hD.2.2.1 ω a
    change e a-d a ≤ max 0 (x + L.X a ω - d a) at hh
    rcases max_cases (0 : ℝ) (x + L.X a ω - d a) with h | h
    · rw [h.1] at hh
      linarith
    · rw [h.1] at hh
      linarith [hcap a hat]
  have hafter (r : ℝ≥0) (hr : a < r) : B < d r := by
    obtain ⟨u,hu,hur⟩ := exists_lt_of_csInf_lt hne hr
    exact (show B < e u from hu).trans_le (hel u r hur)
  have hz : (dividendMeasure D ω) (Ioc (a:ℝ) (t:ℝ)) = 0 := by
    apply measure_mono_null _ (hD.2.2.2 ω)
    intro r hr
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg a).trans hr.1.le
    have hre : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr0
    have har : a < r.toNNReal := by
      exact_mod_cast (show (a : ℝ) < (r.toNNReal : ℝ) by rw [hre]; exact hr.1)
    have hrt : r.toNNReal ≤ t := by
      exact_mod_cast (show (r.toNNReal : ℝ) ≤ t by rw [hre]; exact hr.2)
    refine ⟨hr0, ?_⟩
    change x + L.X r.toNNReal ω - d r.toNNReal < 0
    exact sub_neg.mpr ((hcap _ hrt).trans_lt (hafter _ har))
  rw [LoeffenRenaud2010.Bridges.actual_dividend_stieltjes_cell_mass D hD.1 ω a t hat,
    ENNReal.ofReal_eq_zero] at hz
  change e t - e a ≤ 0 at hz
  linarith
