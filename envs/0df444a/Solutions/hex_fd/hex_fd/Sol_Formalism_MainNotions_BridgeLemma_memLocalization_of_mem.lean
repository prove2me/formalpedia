-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.memLocalization_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:36.5385+00:00
-- url     : https://prove2.me/submissions/758a8a44-844e-4565-8c35-e9da0ce443d0

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Theorems.hex_93.hex_22.Thm_Formalism_MainNotions_BridgeLemma_one_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {p : HeightOneSpectrum (𝓞 F)}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {I : FractionalIdeal (𝓞 E)⁰ E} {t : E} (h : t ∈ I) : atP p I t := by
  refine ⟨1, one_notMem p, ?_⟩
  rw [show ((1 : 𝓞 F) : F) = 1 from rfl, map_one, one_mul]
  exact h
end Formalism.MainNotions.BridgeLemma
