-- Prove2me | Theorems.hex_11.hex_b3.Thm_GlobalTheory_DSProj_ofType_of_isHW
-- name    : GlobalTheory.DSProj.ofType_of_isHW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:17:12.823676+00:00
-- url     : https://prove2.me/theorems/11b3bf9a-d7a3-5d52-aed9-117d3ab5ea2b
-- title:
--   DSProj: of Type of is HW
-- statement:
--   The DSProj construction uses the of Type of is HW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesIntegrableCoefficientProjector.lean#L80-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesIntegrableCoefficientProjector.lean#L80-L118

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
import Definitions.hex_6c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorOfIntegrableDiscreteSeriesCoefficientStatement
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarJacLeExpStatement
import Definitions.hex_66.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix MeasureTheory
open GlobalTheory GlobalTheory.DSProj
variable {p q : ℕ}
variable {T : GrpData p q}
open GlobalTheory.RealPar.HwGen

theorem GlobalTheory.DSProj.ofType_of_isHW (D : DSRep T) {μ : Ix p q → ℚ} {v : D.HK.V} (hv : IsHW D.HK.act μ v) :
    OfType D.HK.act μ v := by sorry
