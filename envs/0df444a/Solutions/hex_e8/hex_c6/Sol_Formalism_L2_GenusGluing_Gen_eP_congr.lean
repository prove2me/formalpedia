-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.eP_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:10:55.649848+00:00
-- url     : https://prove2.me/submissions/e8312475-f931-4c98-8854-58eccbce97f6

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame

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
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution {P Q : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ v, P v ↔ Q v) : eP E P = eP E Q := by
  have hPQ : P = Q := funext fun v => propext (h v)
  subst hPQ
  rfl
end Formalism.L2.GenusGluing.Gen
