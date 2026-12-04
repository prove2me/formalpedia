-- Prove2me | solution 1 for GlobalTheory.GoodLatCompare.isKappa_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:36:01.5643+00:00
-- url     : https://prove2.me/submissions/0f028107-a56e-46f8-bb35-83ceed8aa982

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Theorems.hex_a6.hex_0e.Thm_GlobalTheory_GoodLatCompare_isKappa_unique
import Theorems.hex_cb.hex_48.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodBasisCentralIdempotents_isKappa_kaWt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLatCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLatticeMembership
namespace GlobalTheory.GoodLatCompare
theorem _root_.solution {D : D7} (hK : DV.KapDef D) (hn : Even D.R.nV) {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j) :
    IsKappa D j w ↔ w = DIV.Cons.kaWt D hK hn j :=
  ⟨fun h => isKappa_unique h (isKappa_kaWt hK hn hj), fun h => h ▸ isKappa_kaWt hK hn hj⟩
end GlobalTheory.GoodLatCompare
