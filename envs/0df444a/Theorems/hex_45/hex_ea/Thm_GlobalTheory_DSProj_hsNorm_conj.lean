-- Prove2me | Theorems.hex_45.hex_ea.Thm_GlobalTheory_DSProj_hsNorm_conj
-- name    : GlobalTheory.DSProj.hsNorm_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:42:10.229526+00:00
-- url     : https://prove2.me/theorems/45eaba11-a58d-5e5e-946b-a57eb18e58a6
-- title:
--   DSProj: hs Norm conj
-- statement:
--   The DSProj construction uses the hs Norm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesIntegrableCoefficientProjector.lean#L138-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesIntegrableCoefficientProjector.lean#L138-L148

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

theorem GlobalTheory.DSProj.hsNorm_conj {Y H : Mat p q} (hY : Yᴴ = Y) (hH : Hᴴ = H) (u : GL (Ix p q) ℂ)
    (h : Y = (u : Mat p q) * H * ((u⁻¹ : GL (Ix p q) ℂ) : Mat p q)) : hsNorm Y = hsNorm H := by sorry
