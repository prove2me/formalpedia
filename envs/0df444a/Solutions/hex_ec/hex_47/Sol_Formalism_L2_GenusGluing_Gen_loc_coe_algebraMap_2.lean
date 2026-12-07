-- Prove2me | solution 2 for Formalism.L2.GenusGluing.Gen.loc_coe_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:00:21.260179+00:00
-- url     : https://prove2.me/submissions/32509621-0fdc-4ff6-bb1d-48b57ee9c989

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_78.hex_37.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_CommensurableHolds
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
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.L2.DIV
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
theorem solution (r : 𝓞 F) :
    ((algebraMap (𝓞 F) (𝓞 E) r : 𝓞 E) : E) = algebraMap F E (r : F) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
