-- Prove2me | Theorems.hex_0e.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_int_of_adele
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mem_int_of_adele
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:09:37.664928+00:00
-- url     : https://prove2.me/theorems/0e7e5432-28ed-5547-964f-cb7f6575ab8a
-- title:
--   Trace Integrality: mem int of adele
-- statement:
--   The Trace Integrality construction uses the mem int of adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieLoc.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieLoc.lean#L52-L59

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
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
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mem_int_of_adele (F : Type) [Field F] [NumberField F] (y : F)
    (h : algebraMap F (FiniteAdeleRing (𝓞 F) F) y ∈ intAd F) : y ∈ (algebraMap (𝓞 F) F).range := by sorry
