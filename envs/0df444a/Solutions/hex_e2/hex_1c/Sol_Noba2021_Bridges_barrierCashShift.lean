-- Prove2me | solution 1 for Noba2021.Bridges.barrierCashShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:16:40.467158+00:00
-- url     : https://prove2.me/submissions/a7dcc687-0290-4c2c-bd9f-e5cae8e0b34c

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_bb.hex_f8.Thm_Noba2021_Bridges_shiftedBarrierPolicy
import Theorems.hex_4d.hex_2c.Thm_Noba2021_Bridges_initialAtomDiscountShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x z l r q : ℝ) (ha : Eligible M a)
    (hz : z ∈ Icc 0 a) (hl : 0 ≤ l) (hr : 0 ≤ r) (hx : x-z=l-r)
    (hU : 0 < l → z=a) (hD : 0 < r → z=0) (h0 : l=0 ∨ r=0) :
    dividendNPV P q (barrier M a x) = dividendNPV P q (barrier M a z) + ENNReal.ofReal l ∧
      injectionNPV P q (barrier M a x) = injectionNPV P q (barrier M a z) + ENNReal.ofReal r := by
  let π := barrier M a z
  let ρ : Policy Ω := ⟨fun t ω => π.L t ω+l, fun t ω => π.R t ω+r⟩
  have hp : IsBarrier M a z π := (Noba2021.reflection_exists P F M a z ha).1
  have hρ : IsBarrier M a x ρ :=
    Noba2021.Bridges.shiftedBarrierPolicy M a x z l r hz hl hr hx hU hD h0 π hp
  have hsame := (Noba2021.reflection_exists P F M a x ha).2 ρ hρ
  have hV : dividendNPV P q ρ = dividendNPV P q π + ENNReal.ofReal l := by
    unfold dividendNPV
    calc
      _ = ∫⁻ ω, discountedIntegral q (fun t => π.L t ω) + ENNReal.ofReal l ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hp.1.2.2] with ω ho
        exact Noba2021.Bridges.initialAtomDiscountShift _ ho.1 ho.2.2.1 ho.2.2.2.2.1 q l hl
      _ = _ := by
        rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  have hI : injectionNPV P q ρ = injectionNPV P q π + ENNReal.ofReal r := by
    unfold injectionNPV
    calc
      _ = ∫⁻ ω, discountedIntegral q (fun t => π.R t ω) + ENNReal.ofReal r ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hp.1.2.2] with ω ho
        exact Noba2021.Bridges.initialAtomDiscountShift _ ho.2.1 ho.2.2.2.1 ho.2.2.2.2.2 q r hr
      _ = _ := by
        rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  have hsV : dividendNPV P q (barrier M a x) = dividendNPV P q ρ := by
    apply lintegral_congr_ae
    filter_upwards [hsame] with ω ho
    exact congrArg (discountedIntegral q) (funext fun t => (ho t).1.symm)
  have hsI : injectionNPV P q (barrier M a x) = injectionNPV P q ρ := by
    apply lintegral_congr_ae
    filter_upwards [hsame] with ω ho
    exact congrArg (discountedIntegral q) (funext fun t => (ho t).2.symm)
  exact ⟨hsV.trans hV,hsI.trans hI⟩
