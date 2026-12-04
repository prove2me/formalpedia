-- Prove2me | solution 1 for GlobalTheory.GoodLatCompare.narrowA_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:00:18.891649+00:00
-- url     : https://prove2.me/submissions/e36f7f28-721b-4112-baa1-374ac929dfa8

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Theorems.hex_e4.hex_1b.Thm_GlobalTheory_GoodLatCompare_isKappa_iff
import Theorems.hex_81.hex_49.Thm_GlobalTheory_GoodLatCompare_sideA_iff_sideB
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
theorem _root_.solution (D : D7) : NarrowA D ↔ MjLatticeRec D := by
  constructor
  · intro h T hT hK hn j hj LL _ _ _ σ₀ hσ
    exact (sideA_iff_sideB T.toCore j _ LL hT.half.1 _).1
      (h T hT hK hn j hj _ (isKappa_kaWt hK hn hj) LL σ₀ hσ)
  · intro h T hT hK hn j hj w hw LL _ _ _ σ₀ hσ
    obtain rfl := (isKappa_iff hK hn hj w).1 hw
    exact (sideA_iff_sideB T.toCore j _ LL hT.half.1 _).2 (h T hT hK hn j hj LL σ₀ hσ)
end GlobalTheory.GoodLatCompare
