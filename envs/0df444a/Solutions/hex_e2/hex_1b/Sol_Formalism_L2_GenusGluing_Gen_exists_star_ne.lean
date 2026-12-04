-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.exists_star_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:28.950532+00:00
-- url     : https://prove2.me/submissions/d213512f-1850-4dd1-9394-83b50760546b

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_df.hex_5b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_EvaluationNeZeroHolds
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
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) : ∃ θ : E, star θ ≠ θ := by
  by_contra h
  push Not at h
  have hb : Function.Bijective (algebraMap F E) :=
    ⟨(algebraMap F E).injective, fun x => by
      obtain ⟨y, hy⟩ := RingHom.mem_range.1 ((hc.fixed x).1 (h x))
      exact ⟨y, hy⟩⟩
  have h1 := Module.finrank_of_bijective_algebraMap hb
  rw [hc.deg2] at h1
  exact absurd h1 (by norm_num)
end Formalism.L2.GenusGluing.Gen
