-- Prove2me | Theorems.hex_1e.hex_13.Thm_Noba2021_Bridges_barrierPairDiscountPath
-- name    : Noba2021.Bridges.barrierPairDiscountPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:20:58.580083+00:00
-- url     : https://prove2.me/theorems/1e137267-9dad-515c-8e8d-21d197def625
-- title:
--   Pathwise double-barrier cash sandwich
-- statement:
--   Apply first-exit localization to the exact reserve pair and incremental cash.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_da.hex_f0.Thm_Noba2021_reserve_perturbation
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_2a.hex_f5.Thm_Noba2021_Bridges_pairExitCashImplications
import Theorems.hex_05.hex_35.Thm_Noba2021_Bridges_discountedExitCashSandwich
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.barrierPairDiscountPath {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x e : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hx : 0 ≤ x) (he : 0 ≤ e)
    (hxe : x+e ≤ a) :
    let π := barrier M a x
    let ρ := barrier M a (x+e)
    let W (b : ℝ) (t : ℝ≥0) (ω : Ω) := b+M.X t ω
    let U (b : ℝ) (ω : Ω) :=
      if firstAbove (W b) a ω < firstBelow (W b) 0 ω then disc q (firstAbove (W b) a ω) else 0
    let D (b : ℝ) (ω : Ω) :=
      if firstBelow (W b) 0 ω < firstAbove (W b) a ω then disc q (firstBelow (W b) 0 ω) else 0
    ∀ᵐ ω ∂P,
      let L := discountedIntegral q (fun t => ρ.L t ω-π.L t ω)
      let R := discountedIntegral q (fun t => π.R t ω-ρ.R t ω)
      (ENNReal.ofReal (e*U x ω) ≤ L ∧ L ≤ ENNReal.ofReal (e*U (x+e) ω)) ∧
      (ENNReal.ofReal (e*D (x+e) ω) ≤ R ∧ R ≤ ENNReal.ofReal (e*D x ω)) := by sorry
