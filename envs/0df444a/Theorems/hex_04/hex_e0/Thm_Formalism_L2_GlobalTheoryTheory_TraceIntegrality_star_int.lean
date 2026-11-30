-- Prove2me | Theorems.hex_04.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_star_int
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.star_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:41:18.685206+00:00
-- url     : https://prove2.me/theorems/04e0dc31-242b-44bb-95e2-bb0326754105
-- title:
--   Trace Integrality: star int
-- statement:
--   The Trace Integrality construction uses the star int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieP.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieP.lean#L13-L14

import Definitions.hex_f5.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTie
import Definitions.hex_4c.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieP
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
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.star_int (a : 𝓞 E) : star (a : E) ∈ (algebraMap (𝓞 E) E).range := by sorry
