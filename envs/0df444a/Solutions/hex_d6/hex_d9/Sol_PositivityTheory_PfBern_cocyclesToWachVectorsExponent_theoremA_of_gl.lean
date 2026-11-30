-- Prove2me | solution 1 for PositivityTheory.PfBern.cocyclesToWachVectorsExponent.theoremA_of_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:50:42.156787+00:00
-- url     : https://prove2.me/submissions/ac1db3a7-fc9e-4fd3-b0f4-861ac56863d1

import Mathlib
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
import Theorems.hex_93.hex_fb.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_leviTransposeInv_of_gl
import Theorems.hex_41.hex_b3.Thm_PositivityTheory_PfBern_ThmA_theoremA_of_levi_transpose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter ValuativeRel GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan PositivityTheory.PfBern.ThmA
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.cocyclesToWachVectorsExponent
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.PfBern.cocyclesToWachVectorsExponent
theorem _root_.solution (h : NoSignDistGl k) : TheoremA k :=
  theoremA_of_levi_transpose (leviTransposeInv_of_gl h)
end PositivityTheory.PfBern.cocyclesToWachVectorsExponent
