-- Prove2me | solution 1 for Formalism.L2.G.princ_le_HLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:38:47.972276+00:00
-- url     : https://prove2.me/submissions/d41e1ddc-4587-44c4-88de-559c2338a866

import Definitions.hex_24.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_PsiZeroNontrivialCharacter
import Definitions.hex_1c.hex_67.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LamHLocPrinc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_db.hex_0a.Thm_Formalism_L2_G_princ_le_congPre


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
    princ (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F))
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) ≤ HLoc F v H :=
  princ_le_congPre _ _ _
end Formalism.L2.G
