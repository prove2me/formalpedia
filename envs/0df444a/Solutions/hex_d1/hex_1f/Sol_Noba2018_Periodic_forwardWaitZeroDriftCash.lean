-- Prove2me | solution 1 for Noba2018.Periodic.forwardWaitZeroDriftCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:44:29.413252+00:00
-- url     : https://prove2.me/submissions/8236edda-c75b-4db9-a088-243d439307ce

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_60.hex_a5.Thm_Noba2018_Periodic_randomGapCashTonelli
import Theorems.hex_40.hex_0e.Thm_Noba2018_Periodic_orderedClockGapPartition
import Theorems.hex_21.hex_26.Thm_Noba2018_Periodic_nextObservationWaitLaw
import Theorems.hex_ba.hex_6f.Thm_Noba2018_Periodic_expDiscountMoment
import Theorems.hex_a7.hex_b5.Thm_Noba2018_Periodic_forwardWaitDiscountIntegral

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (r q : ℝ) (hq : 0 < q)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω) :
    (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal
      (Real.exp (-q*(T n ω : ℝ))*((T n ω : ℝ) -
        (match n with | 0 => 0 | j+1 => (T j ω : ℝ)))) ∂P) =
      ENNReal.ofReal (r/(q+r)/q) := by
  letI : IsProbabilityMeasure P := L.isProbability
  let C := fun n ω => (T n ω : ℝ)
  let B := fun n ω => match n with | 0 => 0 | j+1 => C j ω
  let w := fun n ω => Real.exp (-q*C n ω)
  let F := fun t : ℝ => fun ω => C (count T t.toNNReal ω) ω
  have hc (n : ℕ) : Measurable (C n) := measurable_subtype_coe.comp (hT.2.1 n)
  have hb (n : ℕ) : Measurable (B n) := by
    cases n with
    | zero => exact measurable_const
    | succ j => exact hc j
  have hw (n : ℕ) : Measurable (w n) := (measurable_const.mul (hc n)).exp
  have hw0 (n : ℕ) (ω : Ω) : 0 ≤ w n ω := (Real.exp_pos _).le
  have hB (n : ℕ) (ω : Ω) : B n ω = (match n with | 0 => 0 | j+1 => C j ω) := by
    cases n <;> rfl
  have hSum (ω : Ω) (t : ℝ) :
      (∑' n : ℕ, if B n ω ≤ t ∧ t < C n ω then ENNReal.ofReal (w n ω) else 0) =
        if 0 ≤ t then ENNReal.ofReal (Real.exp (-q*F t ω)) else 0 := by
    have hPart := orderedClockGapPartition (fun n => C n ω) (T 0 ω).2
      ((hT.2.2.1 ω).2.1 : StrictMono (fun n => C n ω))
      (NNReal.tendsto_coe_atTop.2 (hT.2.2.1 ω).2.2) (fun n => ENNReal.ofReal (w n ω)) t
    calc
      _ = if 0 ≤ t then ENNReal.ofReal (w (Nat.card {n : ℕ // C n ω ≤ t}) ω) else 0 := by
        rw [← hPart]
        apply tsum_congr
        intro n
        cases n <;> rfl
      _ = _ := by
        by_cases ht : 0 ≤ t
        · have hset : {n : ℕ | C n ω ≤ t} = {n : ℕ | T n ω ≤ t.toNNReal} := by
            ext n
            change C n ω ≤ t ↔ T n ω ≤ t.toNNReal
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht]
          have hcard : Nat.card {n : ℕ // C n ω ≤ t} = count T t.toNNReal ω :=
            Nat.card_congr (Equiv.setCongr hset)
          simp [ht,hcard,F,w]
        · simp [ht]
  have hLaw (t : ℝ) (ht : 0 ≤ t) :
      HasLaw (fun ω => F t ω-t) (expMeasure r) P := by
    simpa [F,C,Real.coe_toNNReal _ ht] using nextObservationWaitLaw L r T hT hCount t.toNNReal
  calc
    _ = (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (w n ω*(C n ω-B n ω)) ∂P) := by
      simp_rw [hB,w,C]
    _ = ∫⁻ t : ℝ, ∫⁻ ω, ∑' n : ℕ,
          if B n ω ≤ t ∧ t < C n ω then ENNReal.ofReal (w n ω) else 0 ∂P :=
      randomGapCashTonelli P B C w hb hc hw hw0
    _ = _ := by
      simp_rw [hSum]
      exact forwardWaitDiscountIntegral P F q r hq hT.1 hLaw (expDiscountMoment q r hq hT.1)
