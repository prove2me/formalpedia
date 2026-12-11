-- Prove2me | solution 1 for Mata2024.Bridges.barrierValueInitialReserveClipping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:15.818948+00:00
-- url     : https://prove2.me/submissions/ccf501c2-0724-4961-bbe8-eabb276f603d

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_cd.hex_2e.Thm_Mata2024_Bridges_barrierInitialReserveClipping
import Theorems.hex_62.hex_8d.Thm_Mata2024_Bridges_constantCashDiscountAtZero
import Theorems.hex_36.hex_fc.Thm_Noba2021_Bridges_cashPathAdd
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q r β b x : ℝ) (hb : Eligible M b) (w : ℝ→ℝ) :
    let y := max 0 (min b x)
    dividendNPV P (q+r) (barrier M b y)<⊤ →
    injectionNPV P (q+r) (barrier M b y)<⊤ →
    barrierValue M q r β b x w =
      barrierValue M q r β b y w+max 0 (x-b)-β*max 0 (-x) := by
  dsimp only
  intro hLF hRF
  let y := max 0 (min b x)
  let π := barrier M b x
  let ρ := barrier M b y
  let c := max 0 (x-b)
  let d := max 0 (-x)
  let α := q+r
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  have H := (Noba2021.reflection_exists P F N b y hb).1.1.2.2
  have hc := Mata2024.Bridges.barrierInitialReserveClipping M b x hb
  have hL : ∀ᵐ ω ∂P, discountedIntegral α (fun t => π.L t ω) =
      discountedIntegral α (fun t => ρ.L t ω)+ENNReal.ofReal c := by
    filter_upwards [H,hc] with ω ho h
    rw [show (fun t => π.L t ω)=(fun t => ρ.L t ω+c) from funext (fun t => (h t).1)]
    have H := Noba2021.Bridges.cashPathAdd (fun t => ρ.L t ω) (fun _ => c)
      ho.1 ho.2.2.1 ho.2.2.2.2.1 (fun _ _ _ => le_rfl) (show 0≤c from le_max_left 0 _)
      (fun _ => continuousWithinAt_const) α
    exact H.trans (congrArg (fun z => Noba2021.discountedIntegral α (fun t => ρ.L t ω)+z)
      (Mata2024.Bridges.constantCashDiscountAtZero α c (le_max_left 0 _)))
  have hR : ∀ᵐ ω ∂P, discountedIntegral α (fun t => π.R t ω) =
      discountedIntegral α (fun t => ρ.R t ω)+ENNReal.ofReal d := by
    filter_upwards [H,hc] with ω ho h
    rw [show (fun t => π.R t ω)=(fun t => ρ.R t ω+d) from funext (fun t => (h t).2.1)]
    have H := Noba2021.Bridges.cashPathAdd (fun t => ρ.R t ω) (fun _ => d)
      ho.2.1 ho.2.2.2.1 ho.2.2.2.2.2 (fun _ _ _ => le_rfl) (show 0≤d from le_max_left 0 _)
      (fun _ => continuousWithinAt_const) α
    exact H.trans (congrArg (fun z => Noba2021.discountedIntegral α (fun t => ρ.R t ω)+z)
      (Mata2024.Bridges.constantCashDiscountAtZero α d (le_max_left 0 _)))
  have hEqL : dividendNPV P α π = dividendNPV P α ρ+ENNReal.ofReal c := by
    unfold dividendNPV
    rw [lintegral_congr_ae hL,lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  have hEqR : injectionNPV P α π = injectionNPV P α ρ+ENNReal.ofReal d := by
    unfold injectionNPV
    rw [lintegral_congr_ae hR,lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  have hL' : VL M α x b=VL M α y b+c := by
    unfold VL
    rw [hEqL,ENNReal.toReal_add hLF.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (le_max_left 0 _)]
  have hR' : VR M α x b=VR M α y b+d := by
    unfold VR
    rw [hEqR,ENNReal.toReal_add hRF.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (le_max_left 0 _)]
  have hW : fullOccupation M α x π w=fullOccupation M α y ρ w := by
    unfold fullOccupation occupation
    apply integral_congr_ae
    filter_upwards [hc] with ω ho
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    dsimp only
    rw [(ho t.toNNReal).2.2]
  change v M α β b x+r*fullOccupation M α x π w=v M α β b y+r*fullOccupation M α y ρ w+c-β*d
  rw [hW]
  unfold v
  rw [hL',hR']
  ring
