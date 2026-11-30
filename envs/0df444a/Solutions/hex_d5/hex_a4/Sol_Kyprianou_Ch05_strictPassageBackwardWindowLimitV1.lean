-- Prove2me | solution 1 for Kyprianou.Ch05.strictPassageBackwardWindowLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:11:21.979193+00:00
-- url     : https://prove2.me/submissions/3b73b928-cd0c-4882-adb2-7bfcac82e02b

import Theorems.hex_b0.hex_28.Thm_Kyprianou_Ch05_strictPassageBeforeClockV1
import Theorems.hex_b1.hex_8f.Thm_Kyprianou_Ch05_monotoneStrictPassageBoundaryV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- If every backward window below x is visited before death, the finite passage clock precedes death (excluding ties) and its left limit is exactly x. -/
theorem solution
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0)
    (hr : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t)
    (x : ℝ) (hx : 0 < x) (T e : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < f t}))
    (hfin : T ≠ ⊤) (htie : T ≠ e)
    (h : ∀ r : ℝ, 0 < r → r < x →
      ∃ s : NNReal, (s : ENNReal) < e ∧ r ≤ f s ∧ f s < x) :
    T < e ∧ Function.leftLim f T.toNNReal = x := by
  have hb := monotoneStrictPassageBoundaryV1 f hf.monotone hz hr x hx T hT hfin
  have hslt (s : NNReal) (hs : f s < x) : s < T.toNNReal := by
    by_contra! hh
    exact (not_lt_of_ge (hb.2.1.trans (hf.monotone hh))) hs
  have hleft : x ≤ Function.leftLim f T.toNNReal := by
    by_contra! hh
    let r := (max 0 (Function.leftLim f T.toNNReal) + x)/2
    have hmax : max 0 (Function.leftLim f T.toNNReal) < x := max_lt_iff.mpr ⟨hx,hh⟩
    have hr0 : 0 < r := by dsimp [r]; linarith [le_max_left (0 : ℝ) (Function.leftLim f T.toNNReal)]
    have hrx : r < x := by dsimp [r]; linarith
    obtain ⟨s,_,hsr,hsx⟩ := h r hr0 hrx
    have hl := hf.monotone.le_leftLim (hslt s hsx)
    have hm := le_max_right (0 : ℝ) (Function.leftLim f T.toNNReal)
    dsimp [r] at hsr
    linarith
  refine ⟨?_,le_antisymm hb.2.2.2 hleft⟩
  by_contra! hbad
  have heT : e < T := lt_of_le_of_ne hbad htie.symm
  have hefin : e ≠ ⊤ := ne_of_lt (heT.trans_le le_top)
  have he' : (e.toNNReal : ENNReal) < T := by simpa only [ENNReal.coe_toNNReal hefin]
  have hv := strictPassageBeforeClockV1 f hf hz x hx T hT e.toNNReal he'
  let r := (max 0 (f e.toNNReal)+x)/2
  have hmax : max 0 (f e.toNNReal) < x := max_lt_iff.mpr ⟨hx,hv⟩
  have hr0 : 0 < r := by dsimp [r]; linarith [le_max_left (0 : ℝ) (f e.toNNReal)]
  have hrx : r < x := by dsimp [r]; linarith
  obtain ⟨s,hse,hsr,_⟩ := h r hr0 hrx
  have hs : s ≤ e.toNNReal := by
    rw [← ENNReal.coe_le_coe,ENNReal.coe_toNNReal hefin]
    exact hse.le
  have hl := hf.monotone hs
  have hm := le_max_right (0 : ℝ) (f e.toNNReal)
  dsimp [r] at hsr
  linarith
