-- Prove2me | Theorems.hex_2b.hex_11.Thm_Formalism_MainNotions_LeviCoordinates_cu_cstInv_of
-- name    : Formalism.MainNotions.LeviCoordinates.cu_cstInv_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:20:00.721938+00:00
-- url     : https://prove2.me/theorems/2b113f17-e9ec-5677-9d36-4e71778ae593
-- title:
--   Levi Coordinates: cu cst Inv of
-- statement:
--   The Levi Coordinates construction uses the cu cst Inv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L586-L612
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L586-L612

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf

theorem Formalism.MainNotions.LeviCoordinates.cu_cstInv_of (X : CData) (hmul : cu.MeasMul X) (hL : (cu_mu X).IsMulLeftInvariant)
    {W : Submodule X.I.E (Fin X.I.n → X.I.E)} {ν : Measure X.I.GA} (hν : X.I.IsNQuotMeas W ν) (O : cu_NObj X)
    (hOn : O.IsOn W) (hN : O.IsWeilNull) {f f' : X.I.GA → ℂ} (hinv : ∀ γ ∈ X.I.GFset, ∀ y, f' (γ * y) = f' y)
    (hff : f =ᵐ[cu_mu X] f') : O.CstInv ν f := by sorry
