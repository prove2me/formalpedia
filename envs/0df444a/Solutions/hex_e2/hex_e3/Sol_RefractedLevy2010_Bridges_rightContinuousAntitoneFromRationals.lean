-- Prove2me | solution 1 for RefractedLevy2010.Bridges.rightContinuousAntitoneFromRationals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:31:04.293998+00:00
-- url     : https://prove2.me/submissions/4f1dbafd-472d-4afe-ac71-53ff9ddd5438

import Mathlib

open Set Filter
open scoped NNReal Topology
noncomputable section

theorem solution (F : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt F (Ici t) t)
    (hQ : ∀ r s : ℚ, 0 ≤ r → r ≤ s → F (s:ℝ).toNNReal ≤ F (r:ℝ).toNNReal) :
    Antitone F := by
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl|hst
  · exact le_rfl
  obtain ⟨a,ha,ha',hsa⟩ := Real.exists_seq_rat_strictAnti_tendsto (s:ℝ)
  obtain ⟨b,hb,hb',htb⟩ := Real.exists_seq_rat_strictAnti_tendsto (t:ℝ)
  have hA : Tendsto (fun n => F (a n:ℝ).toNNReal) atTop (𝓝 (F s)) := by
    apply (hR s).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,.of_forall fun n => ?_⟩
    · simpa only [Function.comp_def,Real.toNNReal_coe] using continuous_real_toNNReal.continuousAt.tendsto.comp hsa
    · exact_mod_cast (le_trans (ha' n).le (Real.le_coe_toNNReal _))
  have hB : Tendsto (fun n => F (b n:ℝ).toNNReal) atTop (𝓝 (F t)) := by
    apply (hR t).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,.of_forall fun n => ?_⟩
    · simpa only [Function.comp_def,Real.toNNReal_coe] using continuous_real_toNNReal.continuousAt.tendsto.comp htb
    · exact_mod_cast (le_trans (hb' n).le (Real.le_coe_toNNReal _))
  apply le_of_tendsto_of_tendsto hB hA
  have he : ∀ᶠ n in atTop,(a n:ℝ)<(t:ℝ) :=
    (tendsto_order.mp hsa).2 (t:ℝ) (NNReal.coe_lt_coe.mpr hst)
  filter_upwards [he] with n h
  exact hQ (a n) (b n) (by exact_mod_cast s.2.trans (ha' n).le)
    (by exact_mod_cast (h.trans (hb' n)).le)
