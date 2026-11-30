-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.totReal_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:06:36.926771+00:00
-- url     : https://prove2.me/submissions/abcf4590-0c55-4792-a1ea-43dd3d31656b

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_bc.hex_4c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ExistsOpenNormalOrderOf
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_30.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UnitaryKronecker
import Definitions.hex_ca.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneSevenOfFiniteOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution {F : Type} [Field F] [IsTotallyReal F] (φ : F →+* ℂ) :
    ∃ r : F →+* ℝ, ∀ x, φ x = (r x : ℂ) := by
  have h : NumberField.ComplexEmbedding.IsReal φ := by
    exact NumberField.IsTotallyReal.complexEmbedding_isReal φ
  exact ⟨h.embedding, fun x => (h.coe_embedding_apply x).symm⟩
end Formalism.MainNotions.UnusedSlot33
