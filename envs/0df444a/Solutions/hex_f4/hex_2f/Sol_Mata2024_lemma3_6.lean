-- Prove2me | solution 1 for Mata2024.lemma3_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:01:18.188552+00:00
-- url     : https://prove2.me/submissions/5e4b9891-1c5c-4cef-9983-64dc1af62d38
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_49.hex_87.Thm_Mata2024_candidate_properties
import Theorems.hex_7d.hex_24.Thm_Mata2024_lemma3_5
import Theorems.hex_3e.hex_91.Thm_Mata2024_Bridges_mixedGUpperCostShape
import Theorems.hex_9e.hex_c0.Thm_Mata2024_Bridges_mixedCostPayoffData
import Theorems.hex_43.hex_a8.Thm_Mata2024_Bridges_mixedGExterior
import Theorems.hex_00.hex_ba.Thm_Mata2024_Bridges_concaveClineFromMixedDerivative
import Theorems.hex_11.hex_58.Thm_Mata2024_Bridges_mixedGUBVRepresentsHres
import Theorems.hex_49.hex_d7.Thm_Mata2024_Bridges_densityOnNegatedOffset
import Theorems.hex_0a.hex_5c.Thm_Mata2024_Bridges_densityExtendConstantAfterBarrier
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q)
    (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M) :
    let f := (fun x => barrierValue M q r β (candidate M (q+r) r β w) x w)
    ConcaveOn ℝ univ f ∧ Slopes f β ∧
    ∃ d e : ℝ→ℝ, Cline1 f d ∧ (¬ BV M → Cline2 f d e) ∧
      ∀ x>0, 1 ≤ d x ∧ d x ≤ β := by
  classical
  dsimp only
  let α := q+r
  let b := candidate M α r β w
  let f (x : ℝ) := barrierValue M q r β b x w
  have hα : 0 < α := add_pos hq hr
  obtain ⟨_,hb,_,_,_,_,hBV⟩ := Mata2024.candidate_properties P F M hM q r β hq hr hβ w hw
  obtain ⟨hF,hC,hNeg,hZ,hP⟩ := Mata2024.lemma3_5 P F M hM q r β hq hr hβ w hw hreg
  rcases hb.eq_or_lt with he|hbp
  · have hb0 : b=0 := he.symm
    let d (x : ℝ) := if x≤0 then β else 1
    have ha : Antitone d := by
      intro x y hxy
      by_cases hx : x≤0
      · by_cases hy : y≤0 <;> simp [d,hx,hy,hβ.le]
      · have hy : ¬ y≤0 := fun hy => hx (hxy.trans hy)
        simp [d,hx,hy]
    have hB (x : ℝ) : 1 ≤ d x ∧ d x ≤ β := by
      by_cases hx : x≤0 <;> simp [d,hx,hβ.le]
    have hD (x : ℝ) (hx : x≠0) : HasDerivAt f (d x) x := by
      rcases lt_or_gt_of_ne hx with h|h
      · simpa only [d,if_pos h.le] using hNeg x h
      · simpa only [d,if_neg h.not_ge] using hZ hb0 x h
    have hC' : ContinuousOn d (Ioi 0) := continuousOn_const.congr
      (fun x hx => if_neg (mem_Ioi.mp hx).not_ge)
    obtain ⟨hS,hConc,h1⟩ :=
      Mata2024.Bridges.concaveClineFromMixedDerivative f d β ha hB hF hD hC'
    exact ⟨hConc,hS,d,fun _ => 0,h1,fun h => (h (hBV hb0).1).elim,fun x _ => hB x⟩
  · obtain ⟨p,hp,hTop,hD⟩ := hP hbp
    let G := mixedG M α r β b p w
    let d (x : ℝ) := if x≤0 then β else G x
    obtain ⟨hA,hB⟩ := Mata2024.Bridges.mixedGUpperCostShape M hM α b r β p hα hr hβ hbp w hw hp hTop
    have hDf (x : ℝ) (hx : x≠0) : HasDerivAt f (d x) x := by
      rcases lt_or_gt_of_ne hx with h|h
      · simpa only [d,if_pos h.le] using hNeg x h
      · simpa only [d,if_neg h.not_ge] using hD x hx
    have hc' : ContinuousOn d (Ioi 0) :=
      hC.congr (fun x hx => (hDf x (mem_Ioi.mp hx).ne').deriv.symm)
    obtain ⟨hS,hConc,h1⟩ :=
      Mata2024.Bridges.concaveClineFromMixedDerivative f d β hA hB hF hDf hc'
    by_cases h : BV M
    · exact ⟨hConc,hS,d,fun _ => 0,h1,fun h' => (h' h).elim,fun x _ => hB x⟩
    let l (y : ℝ) := β*α-r*mixedSlope w p y
    obtain ⟨_,hm,hL⟩ := Mata2024.Bridges.mixedCostPayoffData α r β hr w hw p hp
    have hLoc : LocBound l univ := by
      intro x _
      exact ⟨1,β*α,zero_lt_one,fun y _ => by simpa only [Real.norm_eq_abs] using hL y⟩
    obtain ⟨e,he,hce⟩ := hreg h l hm hLoc α hα b hbp
    have K (x : ℝ) (hx : x∈Ioc 0 b) : d x=β-Hres M α b l x := by
      change d x=_
      rw [show d x=G x from if_neg hx.1.not_ge]
      exact Mata2024.Bridges.mixedGUBVRepresentsHres M hM h α b r β p x hx w
    obtain ⟨hd,hcd⟩ := Mata2024.Bridges.densityOnNegatedOffset (Hres M α b l) e
      (Ioc 0 b) β he hce
    have hd' : DensityOn d (fun x => -e x) (Ioc 0 b) := by
      exact ⟨hd.1,hd.2.1,fun x hx y hy hxy => by rw [K x hx,K y hy]; exact hd.2.2 x hx y hy hxy⟩
    have hconst (x : ℝ) (hx : b≤x) : d x=d b := by
      have J := (Mata2024.Bridges.mixedGExterior M b α r β p hbp.le w).2 x hx
      change (if x≤0 then β else G x) = (if b≤0 then β else G b)
      rw [if_neg (hbp.trans_le hx).not_ge,if_neg hbp.not_ge]
      exact J
    obtain ⟨e',hE,hCE,_⟩ := Mata2024.Bridges.densityExtendConstantAfterBarrier d (fun x => -e x)
      b hbp hd' hcd hconst
    exact ⟨hConc,hS,d,e',h1,fun _ => ⟨h1,h1.2.1,h1.2.2.1,hE,hCE⟩,fun x _ => hB x⟩
