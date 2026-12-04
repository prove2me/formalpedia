-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.law_parab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:35.137288+00:00
-- url     : https://prove2.me/submissions/cfbdc5ab-1e81-4e03-a338-f24e25783ad0

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_07.hex_6f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InducedVanishOfVanishOnIntegral
import Theorems.hex_cf.hex_05.Thm_PositivityTheory_ThK_SplitLoc_isBlockUpper_iff
import Theorems.hex_cf.hex_1e.Thm_PositivityTheory_ThK_SplitLoc_det_blkA
import Theorems.hex_52.hex_bf.Thm_PositivityTheory_ThK_SplitLoc_det_blkD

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
namespace PositivityTheory.ThK.SplitLoc
theorem _root_.solution {α β : kˣ →* ℂˣ} {F : GL (Fin (a + a')) k → ℂ} (hF : F ∈ indSp a a' α β)
    (p : parab k (two (stdE a a'))) (h : GL (Fin (a + a')) k) :
    F (p * h) = indFac a a' α β (GeneralLinearGroup.det (leviProj k (two (stdE a a')) p false))
      (GeneralLinearGroup.det (leviProj k (two (stdE a a')) p true)) * F h :=
  hF.2 _ h ((isBlockUpper_iff _).2 p.2) _ _ (det_blkA p) (det_blkD p)
end PositivityTheory.ThK.SplitLoc
