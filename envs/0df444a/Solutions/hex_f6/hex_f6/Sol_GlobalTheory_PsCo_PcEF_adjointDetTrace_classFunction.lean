-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.adjointDetTrace_classFunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:13:46.650084+00:00
-- url     : https://prove2.me/submissions/c3ef6f17-d4ae-42c7-b0cf-aadd15de5215

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetTraceClassFunction
import Theorems.hex_9f.hex_90.Thm_GlobalTheory_PsCo_PcEF_PhysicalMatrixDeterminant_physDet_conj
import Theorems.hex_c7.hex_11.Thm_GlobalTheory_PsCo_PcEF_PhysicalMatrixDeterminant_trK_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap Matrix
open Formalism.REAL (KG toMK)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
namespace GlobalTheory.PsCo.PcEF
theorem _root_.solution : ClassFn := by
  intro n ε k k'
  refine ⟨PhysicalMatrixDeterminant.physDet_conj k k', ?_⟩
  intro W _ _ _ T hT
  exact PhysicalMatrixDeterminant.trK_conj T hT k k'
end GlobalTheory.PsCo.PcEF
