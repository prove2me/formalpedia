-- Prove2me | solution 1 for Mata2024.Bridges.regulatorSpliceAtPositiveTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:32.64836+00:00
-- url     : https://prove2.me/submissions/be6181a1-b701-4949-817d-6f84cddd1548

import Theorems.hex_e1.hex_6d.Thm_Mata2024_Bridges_stieltjesCoordinateLeftLimit
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (T : ℝ≥0) (hT : 0 < T) (A B : ℝ≥0→ℝ)
    (hA : Monotone A) (ha : 0 ≤ A 0) (hAc : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hB : Monotone B) (hb : 0 ≤ B 0) (hBc : ∀ t, ContinuousWithinAt B (Ici t) t) :
    let l := leftLim (fun a : ℝ => A a.toNNReal) (T:ℝ)
    let C (t : ℝ≥0) := if t<T then A t else l+B (t-T)
    Monotone C ∧ 0 ≤ C 0 ∧ (∀ t, ContinuousWithinAt C (Ici t) t) ∧
      leftLim (fun a : ℝ => C a.toNNReal) (T:ℝ) = l ∧
      ∀ t, C (T+t)-l = B t := by
  dsimp only
  let l := leftLim (fun a : ℝ => A a.toNNReal) (T:ℝ)
  let C (t : ℝ≥0) := if t<T then A t else l+B (t-T)
  obtain ⟨U,_,hU,_⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hA ha hAc
  have he : l = leftLim U (T:ℝ) := Mata2024.Bridges.stieltjesCoordinateLeftLimit U A hU _
    (by exact_mod_cast hT)
  have hM : Monotone C := by
    intro a b hab
    by_cases h : b<T
    · simpa only [C,if_pos (hab.trans_lt h),if_pos h] using hA hab
    · by_cases h' : a<T
      · rw [show C a = A a by simp [C,h'],show C b = l+B (b-T) by simp [C,h],he,← hU a]
        have e := U.mono.le_leftLim (show (a:ℝ) < (T:ℝ) by exact_mod_cast h')
        exact e.trans (le_add_of_nonneg_right (hb.trans (hB bot_le)))
      · simpa only [C,if_neg h',if_neg h] using add_le_add (le_refl l) (hB (tsub_le_tsub_right hab _))
  have hZ : 0 ≤ C 0 := by simpa [C,hT] using ha
  have hC (t : ℝ≥0) : ContinuousWithinAt C (Ici t) t := by
    by_cases ht : t<T
    · have hEq : C =ᶠ[𝓝[Ici t] t] A :=
        (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds |>.mono (fun u hu => if_pos hu)
      exact (hAc t).congr_of_eventuallyEq hEq (if_pos ht)
    · have hs : T ≤ t := le_of_not_gt ht
      have hc : Continuous (fun u : ℝ≥0 => u-T) := by fun_prop
      have hR : ContinuousWithinAt (fun u : ℝ≥0 => l+B (u-T)) (Ici t) t :=
        continuousWithinAt_const.add ((hBc (t-T)).comp (f := fun u : ℝ≥0 => u-T) hc.continuousWithinAt
          (fun a hu => by change t-T ≤ a-T; exact tsub_le_tsub_right (show t ≤ a from hu) T))
      have hE : EqOn C (fun u : ℝ≥0 => l+B (u-T)) (Ici t) :=
        fun u hu => if_neg (not_lt_of_ge (hs.trans hu))
      exact hR.congr (fun _ hu => hE hu) (hE (by simp : t ∈ Ici t))
  have hL : leftLim (fun a : ℝ => C a.toNNReal) (T:ℝ) = l := by
    have H : (fun a : ℝ => C a.toNNReal) =ᶠ[𝓝[Iio (T:ℝ)] (T:ℝ)] (fun a : ℝ => A a.toNNReal) := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      apply if_pos
      by_cases ha' : 0 ≤ a
      · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ha']
        exact ha
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge ha')]
        exact hT
    have hMA : Monotone (fun a : ℝ => A a.toNNReal) := hA.comp Real.toNNReal_monotone
    apply leftLim_eq_of_tendsto
    exact (hMA.tendsto_leftLim (T:ℝ)).congr' H.symm
  refine ⟨hM,hZ,hC,hL,fun t => ?_⟩
  change C (T+t)-l = B t
  rw [show C (T+t) = l+B (T+t-T) from if_neg (not_lt_of_ge le_self_add),add_comm T t,add_tsub_cancel_right]
  ring
