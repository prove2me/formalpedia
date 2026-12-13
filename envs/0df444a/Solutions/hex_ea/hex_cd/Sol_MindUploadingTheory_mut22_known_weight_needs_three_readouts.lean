-- Prove2me | solution 1 for MindUploadingTheory.mut22_known_weight_needs_three_readouts
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T02:09:59.935131+00:00
-- url     : https://prove2.me/submissions/6f72aaa4-9507-4f31-90e4-88dd645d83cd

import Definitions.hex_5d.hex_e6.Def_MUT_ShortTermSynapse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MindUploadingTheory

theorem solution (p q : MUT_STPParameter) (hp : MUT_STPValid p) (hq : MUT_STPValid q)
    (hw : 0 < p.weight) (hU : 0 < p.release) (hUq : 0 < q.release)
    (hweight : p.weight = q.weight) (d : ℝ) (hd : 0 < d) :
    MUT_STPKnownWeightReadout p d = MUT_STPKnownWeightReadout q d ↔ p = q := by
  constructor
  · intro h
    have h0 := congrFun h (0 : Fin 3)
    have h1 := congrFun h (1 : Fin 3)
    have h2 := congrFun h (2 : Fin 3)
    simp [MUT_STPKnownWeightReadout, MUT_STPAmplitude, ← hweight] at h1
    have hrelease : p.release = q.release := h1.resolve_right hw.ne'
    simp only [MUT_STPKnownWeightReadout] at h0 h2
    have hpq : p.weight * p.release ≠ 0 := (mul_pos hw hU).ne'
    have hi0 : p.weight * p.release * p.initial = q.weight * q.release * q.initial := by
      simpa [MUT_STPAmplitude] using h0
    rw [← hweight, ← hrelease] at hi0
    have hinitial := mul_left_cancel₀ hpq hi0
    have hi2 : p.weight * p.release * MUT_STPNext p 1 d =
        q.weight * q.release * MUT_STPNext q 1 d := by
      simpa [MUT_STPAmplitude] using h2
    rw [← hweight, ← hrelease] at hi2
    have hnext := mul_left_cancel₀ hpq hi2
    simp only [MUT_STPNext, mul_one, sub_sub_cancel, ← hrelease] at hnext
    have heq : p.release * Real.exp (-d/p.recovery) =
        p.release * Real.exp (-d/q.recovery) := by linarith only [hnext]
    have harg := Real.exp_injective (mul_left_cancel₀ hU.ne' heq)
    have hpτ : 0 < p.recovery := hp.2.2.2.1
    have hqτ : 0 < q.recovery := hq.2.2.2.1
    have hcross := (div_eq_div_iff hpτ.ne' hqτ.ne').mp harg
    have hrec : p.recovery = q.recovery :=
      (mul_left_cancel₀ (neg_ne_zero.mpr hd.ne') hcross).symm
    cases p
    cases q
    simp_all
  · rintro rfl
    rfl
