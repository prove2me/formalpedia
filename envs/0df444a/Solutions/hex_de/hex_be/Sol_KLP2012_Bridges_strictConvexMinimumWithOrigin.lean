-- Prove2me | solution 1 for KLP2012.Bridges.strictConvexMinimumWithOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:31:59.126862+00:00
-- url     : https://prove2.me/submissions/d838c775-1be1-433f-874d-823f70ef924d

import Mathlib
import Theorems.hex_e3.hex_01.Thm_AvramDividend_Classical_positive_minimum_or_right_liminf_of_tendsto_atTop
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution (D : ℝ → ℝ) (hC : ContinuousOn D (Ioi 0))
    (hS : StrictConvexOn ℝ (Ioi 0) D) (hT : Tendsto D atTop atTop)
    (hPos : ∀ x>0,0<D x) (h0 : D 0≤0) :
    let L := Filter.liminf (fun z=>ENNReal.ofReal (D z)) (𝓝[>] (0:ℝ))
    let G (x : ℝ) := if x=0 then L else ENNReal.ofReal (D x)
    let M : Set ℝ := {a | 0≤a ∧ ∀ x≥0,G a≤G x}
    IsGreatest M (sSup M) ∧
      (∀ x y : ℝ,0<x → x<y → y ≤ sSup M → D y<D x) ∧
      (∀ x y : ℝ,sSup M ≤ x → x<y → D x<D y) := by
  intro L G M
  classical
  have hMap : EReal.toENNReal (Filter.liminf (fun y=>(D y:EReal)) (𝓝[>] (0:ℝ)))=L := by
    simpa only [L,Function.comp_def,EReal.real_coe_toENNReal] using
      (show Monotone EReal.toENNReal from fun _ _ h => EReal.toENNReal_le_toENNReal h).map_liminf_of_continuousAt (F := 𝓝[>] (0:ℝ))
        (fun y=>(D y:EReal)) EReal.continuous_toENNReal.continuousAt
  have hLeft (a : ℝ) (ha : 0<a) (hm : ∀ x>0,D a≤D x) : ENNReal.ofReal (D a)≤L := by
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with y hy
    exact ENNReal.ofReal_le_ofReal (hm y (mem_Ioi.mp hy))
  have hDichotomy :=
    AvramDividend.Classical.positive_minimum_or_right_liminf_of_tendsto_atTop D hC hT
  by_cases hExists : ∃ a : ℝ,0<a ∧ ∀ x>0,D a≤D x
  · obtain ⟨a,ha,hm⟩ := hExists
    have hm' : IsMinOn D (Ioi 0) a := hm
    have haM : a∈M := by
      refine ⟨ha.le,fun x hx=>?_⟩
      rcases eq_or_lt_of_le hx with rfl|hx'
      · simpa only [G,if_neg ha.ne',if_pos rfl] using hLeft a ha hm
      · simp only [G,if_neg ha.ne',if_neg hx'.ne']
        exact ENNReal.ofReal_le_ofReal (hm x hx')
    have hGreat : IsGreatest M a := by
      refine ⟨haM,fun c hc=>?_⟩
      rcases eq_or_lt_of_le hc.1 with rfl|hc'
      · exact ha.le
      · have hj := hc.2 a ha.le
        simp only [G,if_neg hc'.ne',if_neg ha.ne'] at hj
        have hmC : IsMinOn D (Ioi 0) c := fun x hx=>
          ((ENNReal.ofReal_le_ofReal_iff (hPos a ha).le).mp hj).trans (hm x hx)
        exact (hS.eq_of_isMinOn hmC hm' hc' ha).le
    rw [hGreat.csSup_eq]
    refine ⟨hGreat,?_,?_⟩
    · intro x y hx hxy hya
      rcases eq_or_lt_of_le hya with rfl|hya'
      · refine lt_of_le_of_ne (hm x hx) (fun he=>hxy.ne ?_)
        have hxM : IsMinOn D (Ioi 0) x := fun z hz=>he ▸ hm z hz
        exact hS.eq_of_isMinOn hxM hm' hx ha
      · have HS := hS.slope_strict_mono_adjacent (x:=x) (y:=y) (z:=a) hx ha hxy hya'
        have hR := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm y (hx.trans hxy)))
          (sub_nonneg.mpr hya'.le)
        have H := HS.trans_le hR
        exact sub_neg.mp (neg_of_div_neg_left H (sub_nonneg.mpr hxy.le))
    · intro x y hax hxy
      rcases eq_or_lt_of_le hax with rfl|hax'
      · refine lt_of_le_of_ne (hm y (ha.trans hxy)) (fun he=>hxy.ne ?_)
        have hyM : IsMinOn D (Ioi 0) y := fun z hz=>he ▸ hm z hz
        exact hS.eq_of_isMinOn hm' hyM ha (ha.trans hxy)
      · have HS := hS.slope_strict_mono_adjacent (x:=a) (y:=x) (z:=y) ha (ha.trans (hax'.trans hxy)) hax' hxy
        have hL := div_nonneg (sub_nonneg.mpr (hm x (ha.trans hax'))) (sub_nonneg.mpr hax'.le)
        have H := hL.trans_lt HS
        exact sub_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ (sub_pos.mpr hxy)).mp H)
  · have hL (x : ℝ) (hx : 0<x) : L≤ENNReal.ofReal (D x) := by
      rw [← hMap]
      simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal ((hDichotomy.resolve_left hExists) x hx)
    have hM0 : (0:ℝ)∈M := by
      refine ⟨le_rfl,fun x hx=>?_⟩
      rcases eq_or_lt_of_le hx with rfl|hx'
      · rfl
      · simpa only [G,if_pos rfl,if_neg hx'.ne'] using hL x hx'
    have hGreat : IsGreatest M 0 := by
      refine ⟨hM0,fun c hc=>?_⟩
      by_contra hn
      have hp : 0<c := lt_of_not_ge hn
      apply hExists
      refine ⟨c,hp,fun x hx=>?_⟩
      have H := hc.2 x hx.le
      simp only [G,if_neg hp.ne',if_neg hx.ne'] at H
      exact (ENNReal.ofReal_le_ofReal_iff (hPos x hx).le).mp H
    rw [hGreat.csSup_eq]
    refine ⟨hGreat,fun x y hx hxy hy0=>False.elim (hx.not_ge (hxy.le.trans hy0)),?_⟩
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with rfl|hx'
    · exact h0.trans_lt (hPos y hxy)
    · by_contra hn
      have hDyx : D y≤D x := le_of_not_gt hn
      obtain ⟨R,hR⟩ := eventually_atTop.mp (hT.eventually_ge_atTop (D x))
      let T := max R y
      have hxyT : y≤T := le_max_right _ _
      obtain ⟨b,hb,hm⟩ := isCompact_Icc.exists_isMinOn ⟨x,le_rfl,hxy.le.trans hxyT⟩
        (hC.mono fun z hz=>hx'.trans_le hz.1)
      have hbx : D b≤D x := hm ⟨le_rfl,hxy.le.trans hxyT⟩
      apply hExists
      refine ⟨b,hx'.trans_le hb.1,fun z hz=>?_⟩
      by_cases hzX : x≤z
      · by_cases hzT : z≤T
        · exact hm ⟨hzX,hzT⟩
        · exact hbx.trans (hR z ((le_max_left _ _).trans (le_of_not_ge hzT)))
      · have hzX' := lt_of_not_ge hzX
        have HS := hS.slope_strict_mono_adjacent (x:=z) (y:=x) (z:=y) hz (hx'.trans hxy) hzX' hxy
        have hR' := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hDyx) (sub_nonneg.mpr hxy.le)
        exact hbx.trans (sub_neg.mp (neg_of_div_neg_left (HS.trans_le hR') (sub_nonneg.mpr hzX'.le))).le
