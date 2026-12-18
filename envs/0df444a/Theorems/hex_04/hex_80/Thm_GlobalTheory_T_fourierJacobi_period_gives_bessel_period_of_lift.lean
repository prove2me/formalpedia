-- Prove2me | Theorems.hex_04.hex_80.Thm_GlobalTheory_T_fourierJacobi_period_gives_bessel_period_of_lift
-- name    : GlobalTheory.T.fourierJacobi_period_gives_bessel_period_of_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:13:26.347526+00:00
-- url     : https://prove2.me/theorems/04804764-99d3-52a9-9655-14ca6d3d684e
-- title:
--   T: fourier Jacobi period gives bessel period of lift
-- statement:
--   The T construction uses the fourier Jacobi period gives bessel period of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiPeriodGivesBesselPeriodOfLiftStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FourierJacobiPeriodGivesBesselPeriodOfLiftStatement.lean#L11-L12

import Mathlib
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPeriodGivesBesselPeriodOfLift
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_36.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiPeriodGivesBesselPeriodOfLiftStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fourierJacobi_period_gives_bessel_period_of_lift : ∀ D : D7, UpBF D := by sorry
