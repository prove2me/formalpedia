-- Prove2me | solution 1 for GlobalTheory.SelfDualIdDecomp.star_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:59.992903+00:00
-- url     : https://prove2.me/submissions/9c6bd86d-9532-45b5-82a8-b9aebf866edc

import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCommonDenominator
import Definitions.hex_29.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeResolutionOfIdentity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SelfDualIdDecomp
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.SelfDualIdDecomp
theorem _root_.solution (a : 𝓞 E) : star (a : E) ∈ (algebraMap (𝓞 E) E).range := by
  have h : IsIntegral ℤ (star (a : E)) := by
    exact (RingOfIntegers.isIntegral_coe a).map (starRingEnd E).toIntAlgHom
  exact ⟨⟨star (a : E), h⟩, rfl⟩
end GlobalTheory.SelfDualIdDecomp
