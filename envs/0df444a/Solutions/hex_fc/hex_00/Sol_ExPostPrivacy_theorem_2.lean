-- Prove2me | solution 1 for ExPostPrivacy.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:32:25.205915+00:00
-- url     : https://prove2.me/submissions/9ecc0a0e-0b43-45cf-90ce-4cb9a2ebe07d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_9d.hex_42.Thm_ExPostPrivacy_predictable_concentration
import Theorems.hex_58.hex_21.Thm_ExPostPrivacy_conversion
import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal
open ExPostPrivacy MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal



theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (r d : Rate R Y)
    (ε δ β : ℝ) (he : 0 < ε) (hd : 0 ≤ δ) (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ x x', adj x x' → ∃ H : Process X R Y, ∀ n w,
      allowed (zGate r d ε δ β) n w →
        let h := context n w
        let M := (P.rule n h).law
        let L := (H.rule n h).law
        Good (M x) (M x') (L x) (L x') (r.val n h) (d.val n h)) :
    ContinualCounting.IsApproxDP adj (output P A (zGate r d ε δ β)) ε (δ + β) := by
  by_cases hd' : δ ≤ 1
  · let L := Real.log (1/β)
    have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hb).mpr (by linarith))
    let a := Real.sqrt (ε+L) - Real.sqrt L
    have ha : 0 ≤ a := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    let ρ := a^2
    have hr : 0 ≤ ρ := sq_nonneg _
    have heq : convert ρ β = ε := by
      change a^2 + 2 * Real.sqrt (a^2 * L) = ε
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
      unfold a
      nlinarith [Real.sq_sqrt hL, Real.sq_sqrt (show 0 ≤ ε+L by linarith)]
    have hmono : StrictMono (fun x => convert x β) := by
      intro x y h
      exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h.le hL)) (by norm_num))
    let g : Gate R Y := fun n w => quote r n w ≤ ρ ∧ quote d n w ≤ δ
    have hg : zGate r d ε δ β = g := by
      funext n w
      apply propext
      unfold zGate g
      rw [← heq]
      exact and_congr (hmono.le_iff_le) Iff.rfl
    rw [hg] at hs ⊢
    obtain ⟨hp,hz⟩ := predictable_concentration adj P A r d ρ δ hr hd hd' hs
    have hc := conversion adj (output P A g) hp ρ δ β hr hd hb hb' hz
    rw [heq] at hc
    exact hc
  · intro x y _ S hS
    have : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
    have hmass : output P A (zGate r d ε δ β) x S ≤ 1 := by
      unfold output
      by_cases hm : AEMeasurable (mask (zGate r d ε δ β)) (interLaw P A x)
      · rw [Measure.map_apply_of_aemeasurable hm hS]
        exact prob_le_one
      · rw [Measure.map_of_not_aemeasurable hm]
        simp
    refine hmass.trans (le_add_left ?_)
    exact ENNReal.one_le_ofReal.mpr (by linarith)
