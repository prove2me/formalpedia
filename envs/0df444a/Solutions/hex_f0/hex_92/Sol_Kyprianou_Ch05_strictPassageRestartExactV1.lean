-- Prove2me | solution 1 for Kyprianou.Ch05.strictPassageRestartExactV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:51:46.652729+00:00
-- url     : https://prove2.me/submissions/6c540f02-bf40-4106-bdc7-f812c2c6abea

import Theorems.hex_10.hex_ef.Thm_Kyprianou_Ch05_strictMonoHitClockV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- A strictly increasing path hits an upper level after a stopped position precisely when its shifted increment path hits the remaining positive gap; the two hit times add. -/
theorem solution
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0)
    (r : NNReal) (x : ℝ) (hx : 0 < x) (hr : f r < x)
    (T : ℝ × (NNReal → ℝ) → ENNReal)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t})) :
    let g : NNReal → ℝ := fun u => f (r+u)-f r
    let z := x-f r
    (T (x,f) ≠ ⊤ ∧ f (T (x,f)).toNNReal = x) ↔
      (T (z,g) ≠ ⊤ ∧ g (T (z,g)).toNNReal = z ∧
        (T (x,f)).toNNReal = r+(T (z,g)).toNNReal) := by
  dsimp only
  let g : NNReal → ℝ := fun u => f (r+u)-f r
  let z := x-f r
  have hg : StrictMono g := by
    intro a b hab
    change f (r+a)-f r < f (r+b)-f r
    have hab' : r+a < r+b := by gcongr
    exact sub_lt_sub_right (hf hab') _
  have hg0 : g 0 = 0 := by simp [g]
  have hzpos : 0 < z := sub_pos.mpr hr
  have hTx := hT x f hx hf.monotone hz
  have hTz := hT z g hzpos hg.monotone hg0
  constructor
  · rintro ⟨hfin,he⟩
    let t := (T (x,f)).toNNReal
    have ht : r ≤ t := by
      by_contra! hn
      exact (not_lt_of_ge (hf.monotone hn.le)) (he ▸ hr)
    let u := t-r
    have hsum : r+u = t := add_tsub_cancel_of_le ht
    have hu : g u = z := by
      dsimp [g,z]
      rw [hsum,he]
    have hclock : T (z,g) = (u : ENNReal) :=
      hTz.trans (strictMonoHitClockV1 g hg u z hu)
    rw [hclock,ENNReal.toNNReal_coe]
    exact ⟨ENNReal.coe_ne_top,hu,hsum.symm⟩
  · rintro ⟨hfin,he,hsum⟩
    have hhit : f (r+(T (z,g)).toNNReal) = x := by
      change f (r+(T (z,g)).toNNReal)-f r = x-f r at he
      linarith
    have hclock : T (x,f) = ((r+(T (z,g)).toNNReal : NNReal) : ENNReal) :=
      hTx.trans (strictMonoHitClockV1 f hf _ x hhit)
    exact ⟨by rw [hclock]; exact ENNReal.coe_ne_top,by rw [hsum]; exact hhit⟩
