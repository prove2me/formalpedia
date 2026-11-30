-- Prove2me | Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
-- name    : GlobalTheory.DualPairCheck.star_purely_imaginary_eq_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:26:09.932398+00:00
-- url     : https://prove2.me/theorems/2ceb8699-6461-52e0-8194-953a74e38cb2
-- title:
--   Dual Pair Check: star purely imaginary eq neg
-- statement:
--   The Dual Pair Check construction uses the star purely imaginary eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/StarPurelyImaginaryEqNeg.lean#L125-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/StarPurelyImaginaryEqNeg.lean#L125-L135

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualPairCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.DualPairCheck.star_purely_imaginary_eq_neg (D : D7) : star D.host.xi0 = -D.host.xi0 := by sorry
