-- Prove2me | Theorems.hex_0e.hex_18.Thm_Formalism_L2_S_Pv_SecW_measurable_Mv
-- name    : Formalism.L2.S.Pv.SecW.measurable_Mv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:12:09.594824+00:00
-- url     : https://prove2.me/theorems/0e18e2dd-6478-5adc-b3a4-619aefa9888e
-- title:
--   Sec W: measurable Mv
-- statement:
--   The Sec W construction uses the measurable Mv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/SecWSec.lean#L69-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/SecWSec.lean#L69-L97

import Mathlib
import Definitions.hex_40.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SecWLoc
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_7e.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SecWSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.SecW
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
variable {n r k : ℕ} {ε : Fin n → Bool} {e f : Fin r → Fin n → ℂ} {z z' : Fin n → ℂ}
  {w w' : Fin k → Fin n → ℂ} {sc T T' : ℝ}

theorem Formalism.L2.S.Pv.SecW.measurable_Mv (i0 : Fin k) :
    Measurable (fun c : Fin (r + 1) → ℂ => Mv ε e f z z' w w' sc T T' i0 c) := by sorry
