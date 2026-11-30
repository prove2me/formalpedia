-- Prove2me | Theorems.hex_1e.hex_ba.Thm_GlobalTheory_DSProj_exponent_le
-- name    : GlobalTheory.DSProj.exponent_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:42:08.832927+00:00
-- url     : https://prove2.me/theorems/1eba05d3-db59-50d8-ae46-5f607d496984
-- title:
--   DSProj: exponent le
-- statement:
--   The DSProj construction uses the exponent le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesIntegrableCoefficientProjector.lean#L184-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesIntegrableCoefficientProjector.lean#L184-L216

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

theorem GlobalTheory.DSProj.exponent_le {h : ℝ} (hh : rangeOfSeventhSum p q ≤ h) : ∃ C a : ℝ, 0 < a ∧ ∀ B : Matrix (Fin p) (Fin q) ℂ,
    -(h / 8) * min (hsNorm (pOf B) ^ 2) (hsNorm (pOf B) / Real.sqrt (2 * (min p q : ℕ))) +
      ((p + q : ℕ) : ℝ) * Real.sqrt (2 * (min p q : ℕ)) * hsNorm (pOf B) ≤ C - a * hsNorm (pOf B) := by sorry
