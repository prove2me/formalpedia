-- Prove2me | solution 1 for Noba2021.Bridges.competingStrictExitDiscountSum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:40:56.192548+00:00
-- url     : https://prove2.me/submissions/d6ec2551-b9fe-44cb-a96d-20bc6efaf6d5

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_98.hex_a8.Thm_Noba2021_Bridges_finiteStrictPassageContact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (q a : ℝ) (ha : 0<a)
    (hR : ∀ t, ContinuousWithinAt Y (Ici t) t) :
    let u := firstAbove (fun t (_ : Unit) => Y t) a ()
    let d := firstBelow (fun t (_ : Unit) => Y t) 0 ()
    (if u<d then disc q u else 0)+(if d<u then disc q d else 0)=disc q (min u d) := by
  let u := firstAbove (fun t (_ : Unit) => Y t) a ()
  let d := firstBelow (fun t (_ : Unit) => Y t) 0 ()
  change (if u<d then disc q u else 0)+(if d<u then disc q d else 0)=disc q (min u d)
  rcases lt_trichotomy u d with hud|hud|hdu
  · rw [if_pos hud,if_neg hud.not_gt,add_zero,min_eq_left hud.le]
  · have hTop : u=⊤ := by
      by_contra ht
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp ht
      have hU := Noba2021.Bridges.finiteStrictPassageContact Y a s (hR s) hs.symm
      have hD' : firstAbove (fun t (_ : Unit) => -Y t) 0 ()=d := by
        unfold firstAbove d firstBelow
        simp only [neg_pos]
      have hD := Noba2021.Bridges.finiteStrictPassageContact (fun t => -Y t) 0 s
        (hR s).neg (hD'.trans (hud.symm.trans hs.symm))
      linarith
    have hd : d=⊤ := hud.symm.trans hTop
    rw [hTop,hd,min_self,if_neg (lt_irrefl _)]
    simp [disc]
  · rw [if_neg hdu.not_gt,if_pos hdu,zero_add,min_eq_right hdu.le]
