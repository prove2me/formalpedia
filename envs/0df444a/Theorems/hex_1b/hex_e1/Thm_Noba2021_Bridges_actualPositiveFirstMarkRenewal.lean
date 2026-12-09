-- Prove2me | Theorems.hex_1b.hex_e1.Thm_Noba2021_Bridges_actualPositiveFirstMarkRenewal
-- name    : Noba2021.Bridges.actualPositiveFirstMarkRenewal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:55:52.908423+00:00
-- url     : https://prove2.me/theorems/1be1c684-42c0-501e-a8ce-d8c17bd25ad0
-- title:
--   Actual finite positive jump renewal formula
-- statement:
--   Identify both original process exit payoffs with the negative core head plus the killed marked renewal term.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.actualPositiveFirstMarkRenewal {Ω Λ Ξ : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (Q : Measure Λ) [IsProbabilityMeasure Q] (R : Measure Ξ) [IsProbabilityMeasure R]
    (Y : ℝ≥0 → Λ → ℝ) (J : ℝ≥0 → Ξ → ℝ)
    (hY : IsLevyProcess Y Q) (hJ : IsLevyProcess J R)
    (hYm : ∀ t,Measurable (Y t)) (hJm : ∀ t,Measurable (J t))
    (hLaw : P.map (fun ω t => M.X t ω)=(Q.prod R).map (fun p : Λ×Ξ => fun t => Y t p.1+J t p.2))
    (T L : Ξ → ℝ) (hTm : AEMeasurable T R) (hLm : AEMeasurable L R)
    (q a r x : ℝ) (hq : 0 < q) (hr : 0 < r)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hMarks : R.map (fun w => (T w,L w))=(expMeasure r).prod μ)
    (hM : ∀ᵐ w ∂ R, let s := (T w).toNNReal
      0 < T w ∧ L w=J s w ∧ 0 < L w ∧ (∀ t < s,J t w=0))
    (FQ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Λ Q)))
    (N : SpectrallyNegativeLevy Q.completion FQ) [IsProbabilityMeasure Q.completion]
    (hN : ∀ᵐ w ∂Q.completion, ∀ t,N.X t w=Y t w)
    (W : ℝ → ℝ) (hW : Continuous W) (κ : Measure ℝ)
    (hRes : IsIntervalKilledResolvent Q.completion (shifted N.X x) (q+r) a κ)
    (hDen : κ=(volume.restrict (Icc 0 a)).withDensity
      (fun y => ENNReal.ofReal (killedIntervalDensity W a x y)))
    (hK : ∀ y∈Ioo 0 a,0 ≤ killedIntervalDensity W a x y)
    (i : Bool) (p : ℝ → ℝ) (hp : Measurable p) (hpb : ∀ z,p z∈Icc (0:ℝ) 1)
    (he : p = if i then phiUp M q a else phiDown M q a) :
    let U := firstAbove (shifted N.X x) a
    let D := firstBelow (shifted N.X x) 0
    p x = (∫ w, if i then (if U w < D w then disc (q+r) (U w) else 0)
          else (if D w < U w then disc (q+r) (D w) else 0) ∂Q.completion)+
      r*(∫ y in Ioo (0:ℝ) a,killedIntervalDensity W a x y*(∫ z,p (y+z) ∂μ) ∂volume) := by sorry
