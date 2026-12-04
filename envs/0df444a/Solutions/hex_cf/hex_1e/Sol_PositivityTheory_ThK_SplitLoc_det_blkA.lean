-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.det_blkA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:06:36.163534+00:00
-- url     : https://prove2.me/submissions/41f92b5c-f788-470f-b0bc-14773ee43781

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_07.hex_6f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InducedVanishOfVanishOnIntegral
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix Topology
open scoped TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a a' : ℕ}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.ThK.SplitLoc
theorem _root_.solution (p : parab k (two (stdE a a'))) :
    ((GeneralLinearGroup.det (leviProj k (two (stdE a a')) p false) : kˣ) : k) = (blkA (p : GL (Fin (a + a')) k)).det := by
  rw [GeneralLinearGroup.val_det_apply]
  congr 1
end PositivityTheory.ThK.SplitLoc
