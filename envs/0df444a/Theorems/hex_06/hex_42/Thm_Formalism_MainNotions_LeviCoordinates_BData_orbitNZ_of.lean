-- Prove2me | Theorems.hex_06.hex_42.Thm_Formalism_MainNotions_LeviCoordinates_BData_orbitNZ_of
-- name    : Formalism.MainNotions.LeviCoordinates.BData.orbitNZ_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:01:25.893575+00:00
-- url     : https://prove2.me/theorems/06429f57-2382-563a-9e4c-b47781bbf57b
-- title:
--   BData: orbit NZ of
-- statement:
--   The BData construction uses the orbit NZ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/SmoothVectorsTranslateUnitary.lean#L72-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/SmoothVectorsTranslateUnitary.lean#L72-L122

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_2d.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SmoothVectorsTranslateUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}

theorem Formalism.MainNotions.LeviCoordinates.BData.orbitNZ_of (hX : X.Hyp) {B : X.H → X.Vp} (hB : X.IsFun B) (hw : X.LowSmooth) (hc : X.SmoothCyc) :
    X.OrbitNZ B := by sorry
