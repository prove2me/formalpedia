-- Prove2me | Theorems.hex_19.hex_70.Thm_GlobalTheory_ThK_Dbl_locUnr_of
-- name    : GlobalTheory.ThK.Dbl.locUnr_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:19:25.450438+00:00
-- url     : https://prove2.me/theorems/197071d7-0a9e-5185-b677-10a172dbf971
-- title:
--   Dbl: loc Unr of
-- statement:
--   The Dbl construction uses the loc Unr of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocUnr.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocUnr.lean#L31-L33

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_78.hex_77.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)

theorem GlobalTheory.ThK.Dbl.locUnr_of (h₁ : LocUnrSplit) (h₂ : LocUnrInert) : LocUnr := by sorry
