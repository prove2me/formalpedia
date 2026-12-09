-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.classicalRuinOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:54:35.35596+00:00
-- url     : https://prove2.me/submissions/1204f83a-bac6-4c63-80b1-6ce1b0c00991

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hD : Monotone (fun s => D s ω)) (t : ℝ≥0) :
    negativeOccupation (riskProcess L x D) t ω = 0 ↔
      (t : ℝ≥0∞) ≤ ruinTime L x D ω := by
  let U := riskProcess L x D
  let A := {s : ℝ | 0 < s ∧ s ≤ (t : ℝ) ∧ U s.toNNReal ω < 0}
  change volume A = 0 ↔ _
  constructor
  · intro h
    unfold ruinTime
    refine le_iInf (fun s => le_iInf (fun hns => ?_))
    by_contra hn
    have hst : s < t := by exact_mod_cast (lt_of_not_ge hn)
    change x + L.X s ω - D s ω < 0 at hns
    have htend : Tendsto (fun u => x + L.X u ω - D s ω) (𝓝[≥] s)
        (𝓝 (x + L.X s ω - D s ω)) :=
      (tendsto_const_nhds.add (L.rightCont ω s)).sub tendsto_const_nhds
    have hlim := htend.mono_left (nhdsWithin_mono s Ioi_subset_Ici_self)
    have hnear : ∀ᶠ u in 𝓝[>] s, x + L.X u ω - D s ω < 0 :=
      hlim (Iio_mem_nhds hns)
    obtain ⟨v, hvs, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hnear
    let a := min v t
    have ha : s < a := lt_min hvs hst
    have hsub : Ioo (s : ℝ) (a : ℝ) ⊆ A := by
      intro r hr
      have hr0 : 0 < r := (NNReal.coe_nonneg s).trans_lt hr.1
      have hre : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr0.le
      have hrs : s < r.toNNReal := by
        exact_mod_cast (show (s : ℝ) < (r.toNNReal : ℝ) by rw [hre]; exact hr.1)
      have hra : r.toNNReal < a := by
        exact_mod_cast (show (r.toNNReal : ℝ) < (a : ℝ) by rw [hre]; exact hr.2)
      have hrv : r.toNNReal < v := hra.trans_le (min_le_left _ _)
      refine ⟨hr0, ?_, ?_⟩
      · rw [← hre]
        exact_mod_cast (hra.trans_le (min_le_right v t)).le
      · have hk := hv ⟨hrs, hrv⟩
        change x + L.X r.toNNReal ω - D r.toNNReal ω < 0
        exact (sub_le_sub_left (hD hrs.le) _).trans_lt hk
    have hvol : 0 < volume (Ioo (s : ℝ) (a : ℝ)) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      exact sub_pos.mpr (by exact_mod_cast ha)
    exact (not_lt_of_ge (h ▸ measure_mono hsub)) hvol
  · intro h
    have hsub : A ⊆ {(t : ℝ)} := by
      intro r hr
      have hle : (t : ℝ≥0∞) ≤ (r.toNNReal : ℝ≥0∞) :=
        h.trans (iInf_le_of_le r.toNNReal (iInf_le_of_le hr.2.2 le_rfl))
      have ht' : t ≤ r.toNNReal := by exact_mod_cast hle
      have hreal : (t : ℝ) ≤ r := by
        calc
          _ ≤ (r.toNNReal : ℝ) := by exact_mod_cast ht'
          _ = r := Real.coe_toNNReal _ hr.1.le
      exact le_antisymm hr.2.1 hreal
    exact measure_mono_null hsub (measure_singleton _)
