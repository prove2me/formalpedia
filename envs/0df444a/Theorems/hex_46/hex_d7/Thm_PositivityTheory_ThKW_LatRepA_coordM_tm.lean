-- Prove2me | Theorems.hex_46.hex_d7.Thm_PositivityTheory_ThKW_LatRepA_coordM_tm
-- name    : PositivityTheory.ThKW.LatRepA.coordM_tm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:57:22.272515+00:00
-- url     : https://prove2.me/theorems/46d755da-5730-53f7-933e-82c19889014a
-- title:
--   Lat Rep A: coord M tm
-- statement:
--   The Lat Rep A construction uses the coord M tm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LatRepA.lean#L156-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LatRepA.lean#L156-L166

import Definitions.hex_dc.hex_d9.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_GoodLat
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_a9.hex_3d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW
open PositivityTheory.ThKW.LatRepA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ}
set_option linter.unusedSectionVars false
variable (R : Type) [CommRing R] [Algebra F R]
variable {R}

theorem PositivityTheory.ThKW.LatRepA.coordM_tm (l : Matrix (Fin nT) (Fin nS) E →ₗ[F] F) (a : R) (γ : Matrix (Fin nT) (Fin nS) E) :
    coordM R l (tm F a γ) = l γ • a := by sorry
