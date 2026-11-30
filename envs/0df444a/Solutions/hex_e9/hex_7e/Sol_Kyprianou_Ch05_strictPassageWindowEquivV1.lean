-- Prove2me | solution 1 for Kyprianou.Ch05.strictPassageWindowEquivV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:09:32.13238+00:00
-- url     : https://prove2.me/submissions/a89dccfe-7282-4622-98f5-37be9fd879b4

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
/-- The path visits the half-open spatial window before death exactly when the lower passage clock survives and its post-passage position lies below the upper endpoint. -/
theorem solution
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0)
    (hr : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t)
    (r x : ℝ) (hrpos : 0 < r) (T e : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ r < f t})) :
    (∃ s : NNReal, (s : ENNReal) < e ∧ r ≤ f s ∧ f s < x) ↔
      T < e ∧ f T.toNNReal < x := by
  constructor
  · rintro ⟨s,hs,hsr,hsx⟩
    have hle : T ≤ (s : ENNReal) := by
      by_contra! hh
      exact (not_lt_of_ge hsr) (strictPassageBeforeClockV1 f hf hz r hrpos T hT s hh)
    have hdeath := hle.trans_lt hs
    have hfin : T ≠ ⊤ := ne_of_lt (hdeath.trans_le le_top)
    have hts : T.toNNReal ≤ s := by
      rw [← ENNReal.coe_le_coe,ENNReal.coe_toNNReal hfin]
      exact hle
    exact ⟨hdeath,(hf.monotone hts).trans_lt hsx⟩
  · intro h
    have hfin : T ≠ ⊤ := ne_of_lt (h.1.trans_le le_top)
    have hb := monotoneStrictPassageBoundaryV1 f hf.monotone hz hr r hrpos T hT hfin
    exact ⟨T.toNNReal,by simpa only [ENNReal.coe_toNNReal hfin] using h.1,hb.2.1,h.2⟩
