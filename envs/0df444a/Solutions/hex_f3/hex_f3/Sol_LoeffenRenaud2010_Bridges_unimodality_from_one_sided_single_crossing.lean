-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.unimodality_from_one_sided_single_crossing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:39:29.848633+00:00
-- url     : https://prove2.me/submissions/fba470d9-363d-43ff-8b1d-2126633f1fcf

import Theorems.hex_b8.hex_e0.Thm_LoeffenRenaud2010_Bridges_one_sided_derivative_positive_interval
import Theorems.hex_a2.hex_a1.Thm_LoeffenRenaud2010_Bridges_one_sided_derivative_nonnegative_interval
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (F d : ℝ → ℝ) (b : ℝ)
    (hC : ContinuousOn F (Ioi 0))
    (hder : ∀ x > 0, HasDerivWithinAt F (d x) (Ioi x) x)
    (hSign : ∀ x y, 0 < x → x ≤ y → d x ≤ 0 → d y ≤ 0)
    (hcluster : ∀ r > 0, ∀ e > 0, ∃ x ∈ Ioo (0 : ℝ) r, F 0 < F x+e)
    (hNo : ¬ MonotoneOn F (Ioi 1))
    (hB : 0 ≤ b) (hmax : ∀ x ≥ 0, F x ≤ F b) :
    (∃ a : ℝ, 0 ≤ a ∧ MonotoneOn F (Ioo 0 a) ∧ AntitoneOn F (Ioi a)) ∧
      AntitoneOn F (Ioi b) := by
  have hN (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y)
      (hd : ∀ z ∈ Ico x y, 0 ≤ d z) : F x ≤ F y :=
    LoeffenRenaud2010.Bridges.one_sided_derivative_nonnegative_interval F x y hxy
      (hC.mono (fun _ hz => hx.trans_le hz.1))
      (fun z hz => ⟨d z,hd z hz,hder z (hx.trans_le hz.1)⟩)
  let T := {x : ℝ | 0 < x ∧ d x ≤ 0}
  have hBdd : BddBelow T := ⟨0,fun _ hz => hz.1.le⟩
  have hT : T.Nonempty := by
    by_contra h
    apply hNo
    intro x hx y _ hxy
    have hx0 : 0 < x := lt_trans (by norm_num) (mem_Ioi.mp hx)
    apply hN x y hx0 hxy
    intro z hz
    have hz0 := hx0.trans_le hz.1
    exact le_of_not_ge (fun h' => h ⟨z,hz0,h'⟩)
  let a := sInf T
  have ha0 : 0 ≤ a := le_csInf hT (fun _ hz => hz.1.le)
  have haLeft (x : ℝ) (hx : 0 < x) (hxa : x < a) : 0 < d x := by
    exact lt_of_not_ge (fun h => hxa.not_ge (csInf_le hBdd ⟨hx,h⟩))
  have haRight (x : ℝ) (hax : a < x) : d x ≤ 0 := by
    obtain ⟨y,hy,hyx⟩ := exists_lt_of_csInf_lt hT hax
    exact hSign y x hy.1 hyx.le hy.2
  have hUp : StrictMonoOn F (Ioo 0 a) := by
    intro x hx y hy hxy
    apply LoeffenRenaud2010.Bridges.one_sided_derivative_positive_interval F x y hxy
      (hC.mono (fun _ hz => hx.1.trans_le hz.1))
    intro z hz
    have hz0 := hx.1.trans_le hz.1
    exact ⟨d z,haLeft z hz0 (hz.2.trans hy.2),hder z hz0⟩
  have hDown : AntitoneOn F (Ioi a) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := ha0.trans_lt hx
    apply neg_le_neg_iff.mp
    apply LoeffenRenaud2010.Bridges.one_sided_derivative_nonnegative_interval
      (fun z => -F z) x y hxy (hC.neg.mono (fun _ hz => hx0.trans_le hz.1))
    intro z hz
    exact ⟨-d z,neg_nonneg.mpr (haRight z (hx.trans_le hz.1)),(hder z (hx0.trans_le hz.1)).neg⟩
  have hab : a ≤ b := by
    by_contra! h
    obtain ⟨y,hby,hya⟩ := exists_between h
    have hy0 := hB.trans_lt hby
    rcases hB.eq_or_lt with hb|hb
    · have hF0 : F 0 ≤ F y := by
        by_contra! hh
        obtain ⟨z,hz,hFz⟩ := hcluster y hy0 (F 0-F y) (sub_pos.mpr hh)
        have hzy := hUp ⟨hz.1,hz.2.trans hya⟩ ⟨hy0,hya⟩ hz.2
        linarith
      obtain ⟨z,hyz,hza⟩ := exists_between hya
      have hFz := hUp ⟨hy0,hya⟩ ⟨hy0.trans hyz,hza⟩ hyz
      have hb0 : b = 0 := hb.symm
      have hFmax := hmax z (hy0.trans hyz).le
      rw [hb0] at hFmax
      exact (hF0.trans_lt hFz).not_ge hFmax
    · exact (hUp ⟨hb,h⟩ ⟨hy0,hya⟩ hby).not_ge (hmax y hy0.le)
  exact ⟨⟨a,ha0,hUp.monotoneOn,hDown⟩,hDown.mono (Ioi_subset_Ioi hab)⟩
