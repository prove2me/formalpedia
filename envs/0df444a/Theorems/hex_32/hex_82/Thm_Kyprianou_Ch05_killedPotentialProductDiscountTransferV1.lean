-- Prove2me | Theorems.hex_32.hex_82.Thm_Kyprianou_Ch05_killedPotentialProductDiscountTransferV1
-- name    : Kyprianou.Ch05.killedPotentialProductDiscountTransferV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:36:30.430053+00:00
-- url     : https://prove2.me/theorems/3282b026-0afe-4965-9b2d-6c75d32b8e03
-- title:
--   killedPotentialProductDiscountTransferV1
-- statement:
--   The independent lifetime multiplies every occupation marginal by its strict exponential survival probability. The undiscounted product-space potential therefore equals the discounted original potential.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), independent killing

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.killedPotentialProductDiscountTransferV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal) (hKilled : IsKilledSubordinator P Y death 0)
    (Q : Measure (WithTop NNReal)) [IsProbabilityMeasure Q]
    (alpha : ℝ) (ha : 0 ≤ alpha)
    (hQ : ∀ t : NNReal, Q (Ioi (t : WithTop NNReal)) =
      ENNReal.ofReal (Real.exp (-alpha*(t : ℝ))))
    (U : ℝ → Measure ℝ) (hU : IsKilledPotentialFamily P Y death U)
    (V : ℝ → Measure ℝ)
    (hV : IsKilledPotentialFamily (P.prod Q)
      (fun t (p : Omega × WithTop NNReal) => Y t p.1) Prod.snd V) :
    V 0 = U alpha := by sorry
