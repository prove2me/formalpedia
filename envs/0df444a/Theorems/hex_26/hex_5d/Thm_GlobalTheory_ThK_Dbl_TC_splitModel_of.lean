-- Prove2me | Theorems.hex_26.hex_5d.Thm_GlobalTheory_ThK_Dbl_TC_splitModel_of
-- name    : GlobalTheory.ThK.Dbl.TC.splitModel_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:27:51.674102+00:00
-- url     : https://prove2.me/theorems/265d7730-4009-50d3-b430-dd29ff57d236
-- title:
--   TC: split Model of
-- statement:
--   The TC construction uses the split Model of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThConstSplit.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ThConstSplit.lean#L12-L15

import Definitions.hex_23.hex_63.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstInv
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_ae.hex_7f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels

theorem GlobalTheory.ThK.Dbl.TC.splitModel_of (h : PositivityTheory.KCo.DictX) : SplitModel := by sorry
