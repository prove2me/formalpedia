-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.tns_isTopologicalAddGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:45:09.03297+00:00
-- url     : https://prove2.me/submissions/700840a0-b28e-4939-b080-2089271d77b0

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_1f.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] tns_isModuleTopology
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution : IsTopologicalAddGroup (AF F ⊗[F] E) := by
  first
    | exact IsModuleTopology.topologicalAddGroup (AF F) (AF F ⊗[F] E)
    | exact IsModuleTopology.topologicalAddGroup (R := AF F)
    | exact IsModuleTopology.topologicalAddGroup (AF F)
    | infer_instance
end Formalism.IndefR.Eqv.G5
