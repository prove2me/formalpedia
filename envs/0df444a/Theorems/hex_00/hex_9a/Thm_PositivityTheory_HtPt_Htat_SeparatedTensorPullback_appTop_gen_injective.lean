-- Prove2me | Theorems.hex_00.hex_9a.Thm_PositivityTheory_HtPt_Htat_SeparatedTensorPullback_appTop_gen_injective
-- name    : PositivityTheory.HtPt.Htat.SeparatedTensorPullback.appTop_gen_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:47:34.757381+00:00
-- url     : https://prove2.me/theorems/009a92ed-8f48-574e-a00f-3377cffea162
-- title:
--   Separated Tensor Pullback: app Top gen injective
-- statement:
--   The Separated Tensor Pullback construction uses the app Top gen injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfMul.lean#L246-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfMul.lean#L246-L256

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
import Definitions.hex_fb.hex_79.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.SeparatedTensorPullback
variable {R : Type} [CommRing R] [IsDomain R]
variable {T : Type} [CommGroup T]

theorem PositivityTheory.HtPt.Htat.SeparatedTensorPullback.appTop_gen_injective :
    Function.Injective (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))).appTop := by sorry
