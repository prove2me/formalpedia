-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.IsIndicator.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:44:23.760932+00:00
-- url     : https://prove2.me/submissions/686efa11-bd9a-4f39-a096-f4da61fb71a3

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryHeckeBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.UnitaryHeckeBaseChange
namespace IsIndicator
theorem _root_.solution {S : Set (HeightOneSpectrum (𝓞 E))} {a b : AdeleRing (𝓞 E) E}
    (ha : IsIndicator S a) (hb : IsIndicator S b) : a = b := by
  refine Prod.ext (ha.1.trans hb.1.symm) (FiniteAdeleRing.ext _ fun Q => ?_)
  by_cases hQ : Q ∈ S
  · rw [ha.2.1 Q hQ, hb.2.1 Q hQ]
  · rw [ha.2.2 Q hQ, hb.2.2 Q hQ]
end IsIndicator
end GlobalTheory.UnitaryHeckeBaseChange
