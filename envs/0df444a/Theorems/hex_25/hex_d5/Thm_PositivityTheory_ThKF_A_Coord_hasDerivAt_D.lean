-- Prove2me | Theorems.hex_25.hex_d5.Thm_PositivityTheory_ThKF_A_Coord_hasDerivAt_D
-- name    : PositivityTheory.ThKF.A.Coord.hasDerivAt_D
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:35:56.11284+00:00
-- url     : https://prove2.me/theorems/25d5fad4-69f6-5877-b67f-53bf25124eaa
-- title:
--   Coord: has Deriv At D
-- statement:
--   The Coord construction uses the has Deriv At D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/NonemptyCoord.lean#L173-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/NonemptyCoord.lean#L173-L182

import Mathlib
import Definitions.hex_48.hex_c0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsCharNe
import Definitions.hex_7b.hex_85.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_NonemptyCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.A
open scoped TensorProduct NNReal ENNReal Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Real RealInnerProductSpace Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThKF.W GlobalTheory.HeisSchA GlobalTheory.RealWeil
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open PositivityTheory.ThKF.A.Coord
variable (C : Coord F κ)

theorem PositivityTheory.ThKF.A.Coord.hasDerivAt_D {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (v) (f : SInf F κ) (y) :
    HasDerivAt (fun t : ℝ => schrInf F ψ (t • v) f y) (C.D v f y) 0 := by sorry
