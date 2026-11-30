-- Prove2me | Theorems.hex_43.hex_56.Thm_Formalism_MainNotions_LeviCoordinates_rrk_steps_of_abs
-- name    : Formalism.MainNotions.LeviCoordinates.rrk_steps_of_abs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:23:37.883551+00:00
-- url     : https://prove2.me/theorems/4356c733-6e1d-5f64-88ba-f66f88eb01f4
-- title:
--   Levi Coordinates: rrk steps of abs
-- statement:
--   The Levi Coordinates construction uses the rrk steps of abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfAbsoluteConvergence.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfAbsoluteConvergence.lean#L20-L41

import Definitions.hex_bf.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfL2UnfoldIdempotent
import Definitions.hex_3e.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkaMeasKabRight
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkbLeOneAddSq
import Definitions.hex_18.hex_ad.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkpCoefCont
import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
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
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.rrk_steps_of_abs (X : CData) (hd : RegData X) (hu : UnimodA X) (hφ : PhiIdem X) (hK : AbsKernelSquareIntegrable X) :
    KernelL2RowsColumns X ∧ KerUnfold X ∧ KerIdem X := by sorry
