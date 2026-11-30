-- Prove2me | solution 1 for Formalism.L2.G.HLoc_le_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:25:32.751745+00:00
-- url     : https://prove2.me/submissions/b114db6e-5487-4991-b401-f834fe089468

import Definitions.hex_24.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_PsiZeroNontrivialCharacter
import Definitions.hex_1c.hex_67.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LamHLocPrinc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {N : ℕ}
namespace Formalism.L2.G
theorem _root_.solution (H : Subgroup (GL (Fin N) (resV F v))) :
    HLoc F v H ≤ (bc (n := Fin N) (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F))).range := by
  rintro _ ⟨g, _, rfl⟩
  exact ⟨g, rfl⟩
end Formalism.L2.G
