-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.iA_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:15:21.740233+00:00
-- url     : https://prove2.me/submissions/531f5153-786b-4a59-9cd9-bb8f569d5700

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_80.hex_e5.Thm_Formalism_UG_P_csGlob_tmul_int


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
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution (r : 𝓞 F) :
    iA F E (algebraMap (𝓞 F) E r) = (1 : E) ⊗ₜ[F] algebraMap (𝓞 F) (Formalism.L2.Herm.Af F) r := by
  have := Formalism.UG.P.csGlob_tmul_int (F := F) (E := E) (1 : E) r
  rw [mul_one] at this
  exact this.symm
end Formalism.L2.GenusGluing.Gen
