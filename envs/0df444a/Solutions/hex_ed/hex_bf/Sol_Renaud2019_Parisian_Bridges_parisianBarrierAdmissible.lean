-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.parisianBarrierAdmissible
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:04:09.720549+00:00
-- url     : https://prove2.me/submissions/85531f0a-0b8b-4f78-b9e9-23e5c2f9d84c

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_c0.hex_9a.Thm_Renaud2019_Parisian_Bridges_rightIntervalNullCover
import Theorems.hex_50.hex_1a.Thm_AvramDividend_Classical_barrierStrategy_isDividendStrategy_nonnegative_barrier
import Theorems.hex_8d.hex_23.Thm_AvramDividend_Classical_barrierStrategy_right_increment_formula
import Theorems.hex_ec.hex_fe.Thm_AvramDividend_Classical_levy_runningSup_joint_time_path_measurable
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Theorems.hex_a4.hex_be.Thm_LoeffenRenaud2010_Bridges_actual_dividend_stieltjes_cell_mass

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (x b : ℝ) (hb : 0 ≤ b) :
    IsParisianPolicy L x (barrierStrategy L x b) := by
  let D := barrierStrategy L x b
  have hD : IsDividendStrategy 𝓕 D := by
    by_cases hx : 0 ≤ x
    · exact barrierStrategy_isDividendStrategy_nonnegative_barrier L x b hx hb
    · have he : D = barrierStrategy L 0 (b-x) := by
        funext t ω
        by_cases ht : t = 0
        · simp [D, barrierStrategy, ht]
        · simp only [D, barrierStrategy, if_neg ht]
          congr 1
          ring
      rw [he]
      exact barrierStrategy_isDividendStrategy_nonnegative_barrier L 0 (b-x) le_rfl (by linarith)
  have hform (ω : Ω) (t : ℝ≥0) : D t ω =
      if t = 0 then 0 else max 0 (x-b + runningSup L t ω) := by
    unfold D
    simp only [barrierStrategy, (runningSup_eq_rawSup_nonneg L t ω).1]
  refine ⟨hD, ?_, ?_, ?_⟩
  · have hJ : Measurable (fun z : ℝ≥0 × Ω => D z.1 z.2) := by
      simp_rw [hform]
      exact measurable_const.ite (measurableSet_eq_fun measurable_fst measurable_const)
        (measurable_const.max (measurable_const.add (levy_runningSup_joint_time_path_measurable L)))
    exact hJ
  · intro ω t
    rw [show rightLimit D t ω - D t ω =
      if t = 0 then max 0 (x-b) else 0 from barrierStrategy_right_increment_formula L x b ω t]
    by_cases ht : t = 0
    · subst t
      simp only [if_pos rfl]
      change max 0 (x-b) ≤ max 0 (x + L.X 0 ω - D 0 ω)
      rw [L.X_zero, hD.1 ω, add_zero, sub_zero]
      exact max_le_max le_rfl (sub_le_self _ hb)
    · rw [if_neg ht]
      exact le_max_left _ _
  · intro ω
    have hm : Monotone (fun t => D t ω) := hD.2.1 ω
    have hlim0 (t : ℝ≥0) : D t ω ≤ rightLimit D t ω :=
      le_csInf (Set.range_nonempty _) (fun y ⟨r, hr⟩ => hr ▸ hm r.2.le)
    have hlim1 (t r : ℝ≥0) (htr : t < r) : rightLimit D t ω ≤ D r ω :=
      csInf_le ⟨D t ω, fun y ⟨s,hs⟩ => hs ▸ hm s.2.le⟩ ⟨⟨r,htr⟩,rfl⟩
    have hR := runningSup_monotone_and_path_le L ω
    apply Bridges.rightIntervalNullCover
    intro t ht
    let u := t.toNNReal
    have hu : (u : ℝ) = t := Real.coe_toNNReal _ ht.1
    let c := b-x+D u ω
    have hXu : L.X u ω < c := by
      have hh := ht.2
      change x + L.X u ω - D u ω < 0 at hh
      dsimp [c]
      linarith
    have hpast (s : ℝ≥0) (hs : s ≤ u) : L.X s ω ≤ c := by
      by_cases h0 : u = 0
      · have hs0 : s = 0 := le_antisymm (h0 ▸ hs) zero_le
        simpa [hs0, h0] using hXu.le
      · have hcap : runningSup L u ω ≤ c := by
          have hh : x-b + runningSup L u ω ≤ D u ω := by
            rw [hform, if_neg h0]; exact le_max_right _ _
          dsimp [c]; linarith
        exact (hR.2 s).trans ((hR.1 hs).trans hcap)
    have hr : ∀ᶠ s in 𝓝[>] u, L.X s ω < c :=
      ((L.rightCont ω u).mono Ioi_subset_Ici_self) (Iio_mem_nhds hXu)
    obtain ⟨a,hua,ha⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hr
    obtain ⟨v,huv,hva⟩ := exists_between (mem_Ioi.mp hua)
    obtain ⟨w,hvw,hwa⟩ := exists_between hva
    have hflat (s : ℝ≥0) (hs : u ≤ s) (hsa : s < a) : D s ω = D u ω := by
      apply le_antisymm ?_ (hm hs)
      change D s ω ≤ D u ω
      have hnon : 0 ≤ D u ω := by
        have h00 : D 0 ω ≤ D u ω := hm zero_le
        simpa only [hD.1 ω] using h00
      by_cases hs0 : s = 0
      · rw [hs0, hD.1]
        exact hnon
      · rw [hform, if_neg hs0, (runningSup_eq_rawSup_nonneg L s ω).1]
        have hbound : (⨆ r : Icc (0 : ℝ≥0) s, L.X r.1 ω) ≤ c := by
          letI : Nonempty (Icc (0 : ℝ≥0) s) := ⟨⟨0,le_rfl,zero_le⟩⟩
          apply ciSup_le
          intro r
          by_cases hru : r.1 ≤ u
          · exact hpast r.1 hru
          · exact (ha ⟨lt_of_not_ge hru, r.2.2.trans_lt hsa⟩).le
        apply max_le
        · exact hnon
        · dsimp [c] at hbound
          linarith
    have huR : rightLimit D u ω = D u ω :=
      le_antisymm ((hlim1 u v huv).trans (hflat v huv.le hva).le) (hlim0 u)
    have hvR : rightLimit D v ω = D u ω := by
      apply le_antisymm ((hlim1 v w hvw).trans (hflat w (huv.trans hvw).le hwa).le)
      exact (hflat v huv.le hva).symm.le.trans (hlim0 v)
    have hzero : (dividendMeasure D ω) (Icc (u : ℝ) (v : ℝ)) = 0 := by
      have ht₁ := dividendMeasure_singleton_eq_rightLimit_sub D hD ω u
      rw [huR, sub_self, ENNReal.ofReal_zero] at ht₁
      have ht₂ := LoeffenRenaud2010.Bridges.actual_dividend_stieltjes_cell_mass D hD ω u v huv.le
      rw [huR, hvR, sub_self, ENNReal.ofReal_zero] at ht₂
      refine measure_mono_null (show Icc (u : ℝ) (v : ℝ) ⊆ {(u : ℝ)} ∪ Ioc (u : ℝ) (v : ℝ) from ?_)
        (measure_union_null ht₁ ht₂)
      intro s hs
      rcases lt_or_eq_of_le hs.1 with h | h
      · exact Or.inr ⟨h,hs.2⟩
      · exact Or.inl h.symm
    exact ⟨v, by rw [← hu]; exact_mod_cast huv, by simpa [hu] using hzero⟩
