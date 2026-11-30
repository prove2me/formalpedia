-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.twist_row_mem_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:55:20.686415+00:00
-- url     : https://prove2.me/submissions/7a6d2cb1-470a-47f3-b1d6-1c45a2872bac

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_82.hex_f4.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_C_mem
import Theorems.hex_cd.hex_ab.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_L_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N))
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (e : ℤ) (jj b : Fin n) : twistRowVector N jj b ∈ (laurentDegreeFiltration N n e).F 0 :=
  flt_C_mem (flt_L_C e _)
end Formalism.MainNotions.LemmaBAlt
