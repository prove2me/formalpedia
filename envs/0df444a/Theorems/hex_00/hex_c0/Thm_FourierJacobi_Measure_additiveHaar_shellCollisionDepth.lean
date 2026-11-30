-- Prove2me | Theorems.hex_00.hex_c0.Thm_FourierJacobi_Measure_additiveHaar_shellCollisionDepth
-- name    : FourierJacobi.Measure.additiveHaar_shellCollisionDepth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:37:53.020653+00:00
-- url     : https://prove2.me/theorems/00c03b3e-df4f-5615-9d84-7bcfd28a3169
-- title:
--   Measure: additive Haar shell Collision Depth
-- statement:
--   The Measure construction uses the additive Haar shell Collision Depth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Measure/JointCollision.lean#L164-L171
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Measure/JointCollision.lean#L164-L171

import Definitions.hex_f6.hex_ad.Def_FourierJacobi_Measure_ShellCollision
import Definitions.hex_47.hex_dc.Def_FourierJacobi_Valuations_KernelIndices
import Definitions.hex_7e.hex_33.Def_FourierJacobi_Measure_JointCollision
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel FourierJacobi.Valuations
open FourierJacobi FourierJacobi.Measure
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
attribute [local instance] FourierJacobi.Measure.jointCollision_t2Space
variable [MeasurableSpace K] [BorelSpace K]
attribute [local instance] FourierJacobi.Measure.jointCollision_secondCountable
attribute [local instance] FourierJacobi.Measure.jointCollision_additiveHaar_sigmaFinite

theorem FourierJacobi.Measure.additiveHaar_shellCollisionDepth (a : K) (n : ℤ) (c : ℕ)
    (ha : localFieldValuation K a = (n : WithTop ℤ)) :
    additiveHaar K (shellCollisionDepth K a n c) =
      ENNReal.ofReal (shellCollisionProbability K c *
        (additiveHaar K).real (integerShell K n)) := by sorry
