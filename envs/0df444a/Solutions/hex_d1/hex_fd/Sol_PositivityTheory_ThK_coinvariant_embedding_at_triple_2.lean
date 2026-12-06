-- Prove2me | solution 2 for PositivityTheory.ThK.coinvariant_embedding_at_triple
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:42:42.923415+00:00
-- url     : https://prove2.me/submissions/86a8469a-14e6-4938-9725-842f12e4cdd0

import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
import Definitions.hex_81.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTriple
import Theorems.hex_b4.hex_81.Thm_PositivityTheory_ThK_PT_coinvEmbeds_of
import Theorems.hex_d3.hex_2a.Thm_PositivityTheory_ThK_PT_compAtTriple_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
theorem solution : HypothesesAtTriple := by
  exact fun p1 p2 h1 h2 h3 hB hC =>
  ⟨PT.coinvEmbeds_of p1 h1 h2 h3, PT.compAtTriple_of p1 p2 h1 h2 h3 hB hC⟩
