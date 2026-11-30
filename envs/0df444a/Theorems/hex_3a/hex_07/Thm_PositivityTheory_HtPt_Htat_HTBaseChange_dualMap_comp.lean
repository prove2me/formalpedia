-- Prove2me | Theorems.hex_3a.hex_07.Thm_PositivityTheory_HtPt_Htat_HTBaseChange_dualMap_comp
-- name    : PositivityTheory.HtPt.Htat.HTBaseChange.dualMap_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:30:50.082184+00:00
-- url     : https://prove2.me/theorems/3a078852-1b2c-54bf-9c9a-02fdd7ef8027
-- title:
--   HTBase Change: dual Map comp
-- statement:
--   The HTBase Change construction uses the dual Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHtBc.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHtBc.lean#L36-L38

import Mathlib
import Definitions.hex_65.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfLin
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_15.hex_82.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHtBc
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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.HTBaseChange

theorem PositivityTheory.HtPt.Htat.HTBaseChange.dualMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    (dualMap g).comp (dualMap f) = dualMap (g.comp f) := by sorry
