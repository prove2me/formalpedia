-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.transfer_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:51:49.536495+00:00
-- url     : https://prove2.me/submissions/d725c571-b280-4482-bf59-678d465f5b07

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_20.hex_21.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_sizeData__5edfd0ddcc3b
import Theorems.hex_91.hex_84.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_errWindows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution : Transfer := by
  intro U0 _ W _ _ Top Top' _ _ m f f' A B eT eF h C Xpp eK K
  exact ⟨h.sizeData₂ C Xpp, h.errWindows C Xpp eK K⟩
end Formalism.L2.GlobalTheoryTheory.FamRec
