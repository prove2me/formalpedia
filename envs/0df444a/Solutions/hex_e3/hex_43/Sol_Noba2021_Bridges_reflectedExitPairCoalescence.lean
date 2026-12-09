-- Prove2me | solution 1 for Noba2021.Bridges.reflectedExitPairCoalescence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:58:16.242449+00:00
-- url     : https://prove2.me/submissions/185667c7-d71b-45b8-bd9a-d3f2d652f418

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_0e.hex_5a.Thm_Noba2021_Bridges_upperReflectedExitAtFirstContact
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (X : ℝ≥0 → ℝ) (hX : IsCadlag X) (h0 : X 0 = 0)
    (a x y : ℝ) (ha : 0 < a) (hx : x ∈ Icc 0 a) (hxy : x ≤ y) :
    let U := firstAbove (fun t (_ : Unit) => x+X t) a ()
    let D (z : ℝ) := firstBelow (fun t (_ : Unit) => z+X t) 0 ()
    let C (z : ℝ) := firstAbove (fun t (_ : Unit) =>
      max (a-z) (LevyExtrema.SBA.runSup X t)-X t) a ()
    C x ≤ C y ∧ C y ≤ D y ∧ (D x < U → C x = D x) ∧ (¬ D x < U → C x = C y) := by
  dsimp only
  let U := firstAbove (fun t (_ : Unit) => x+X t) a ()
  let D (z : ℝ) := firstBelow (fun t (_ : Unit) => z+X t) 0 ()
  let Z (z : ℝ) (t : ℝ≥0) (_ : Unit) := max (a-z) (LevyExtrema.SBA.runSup X t)-X t
  let C (z : ℝ) := firstAbove (Z z) a ()
  have hc : C x ≤ C y :=
    (Noba2021.Bridges.strictPassageOrder (Z y) (Z x) () a a le_rfl (fun t => by
      unfold Z
      exact sub_le_sub_right (max_le_max (sub_le_sub_left hxy _) le_rfl) _)).1
  have hCD : C y ≤ D y := by
    unfold C D firstAbove firstBelow
    apply sInf_le_sInf
    rintro u ⟨t,ht,hy,rfl⟩
    exact ⟨t,ht,by dsimp [Z]; linarith [le_max_left (a-y) (LevyExtrema.SBA.runSup X t)],rfl⟩
  have hAt := Noba2021.Bridges.upperReflectedExitAtFirstContact X hX h0 a x ha hx
  change (¬ U < D x → C x = D x) ∧ _ at hAt
  refine ⟨hc,hCD,fun h => hAt.1 h.not_gt,?_⟩
  intro hn
  change C x = C y
  obtain ⟨_,hContact,_,hCases⟩ := Noba2021.Bridges.bandExitClassification (fun t => x+X t) a ha
    (by simpa only [h0,add_zero] using hx) (fun t => continuousWithinAt_const.add (hX t).1)
  rcases hCases with ⟨hu,hd⟩ | ⟨s,hs,hud⟩ | ⟨s,hs,hdu⟩
  · change U = ⊤ at hu
    change D x = ⊤ at hd
    have H := hAt.1 (by rw [hu,hd]; exact lt_irrefl _)
    have Hx : C x = ⊤ := H.trans hd
    rw [Hx] at hc ⊢
    exact (top_le_iff.mp hc).symm
  · change U = (s:WithTop ℝ≥0) at hs
    change U < D x at hud
    have hXsu : a-x ≤ X s := by linarith [hContact s hs]
    have hXst (t : ℝ≥0) (hst : s ≤ t) : X s ≤ LevyExtrema.SBA.runSup X t := by
      obtain ⟨B,hB,h⟩ := Noba2021.Bridges.cadlagCompactBound X hX t
      have hb : BddAbove (X '' Icc 0 t) :=
        ⟨B,fun _ ⟨u,hu,he⟩ => he ▸ (le_abs_self _).trans (h u hu.2)⟩
      exact le_csSup hb ⟨s,⟨bot_le,hst⟩,rfl⟩
    have he (t : ℝ≥0) (hst : s ≤ t) : Z x t () = Z y t () := by
      unfold Z
      rw [max_eq_right (hXsu.trans (hXst _ hst)),
        max_eq_right ((sub_le_sub_left hxy a).trans (hXsu.trans (hXst _ hst)))]
    have hCx : (s:WithTop ℝ≥0) ≤ C x := by
      have HH := hAt.2 s hs hud
      let J : ℝ≥0∞ := firstAbove (fun t (_ : Unit) =>
        LevyExtrema.SBA.runSup (fun u => X (s+u)-X s) t - (X (s+t)-X s)) a ()
      change (C x:ℝ≥0∞) = (s:ℝ≥0∞)+J at HH
      have H : (s:ℝ≥0∞) ≤ (C x:ℝ≥0∞) := HH.symm ▸ le_self_add
      exact H
    have hCy := hCx.trans hc
    have H (z : ℝ) (hC : (s:WithTop ℝ≥0) ≤ C z) (t : ℝ≥0) (ht : 0 < t)
        (hz : a < Z z t ()) : s ≤ t := by
      have hCt : C z ≤ (t:WithTop ℝ≥0) := sInf_le ⟨t,ht,hz,rfl⟩
      exact WithTop.coe_le_coe.mp (hC.trans hCt)
    unfold C firstAbove at ⊢
    congr 1
    ext u
    constructor
    · rintro ⟨t,ht,hh,rfl⟩
      exact ⟨t,ht,(he t (H x hCx t ht hh)) ▸ hh,rfl⟩
    · rintro ⟨t,ht,hh,rfl⟩
      exact ⟨t,ht,(he t (H y hCy t ht hh)).symm ▸ hh,rfl⟩
  · exact (hn hdu).elim
