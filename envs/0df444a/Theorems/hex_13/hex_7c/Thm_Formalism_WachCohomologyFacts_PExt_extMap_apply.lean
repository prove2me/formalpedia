-- Prove2me | Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- name    : Formalism.WachCohomologyFacts.PExt.extMap_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:54:38.706899+00:00
-- url     : https://prove2.me/theorems/137ccba2-77c3-49e7-82fa-9ee4b0517609
-- title:
--   PExt: ext Map apply
-- statement:
--   The PExt construction uses the ext Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/CocycleComponentRelation.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusContraction/FrobeniusContractionProofs/CocycleComponentRelation.lean#L22-L23

import Definitions.hex_22.hex_df.Def_Formalism_FrobeniusContraction_Statement
import Definitions.hex_42.hex_2c.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_CocycleComponentRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.PExt
open Formalism.WachCohomologyFacts
variable {O A AA : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing AA] [Algebra O AA]
  [Algebra A AA] [IsScalarTower O A AA]
variable {V : Type} [AddCommGroup V] [Module AA V] [Module A V] [IsScalarTower A AA V]
  [Module O V] [IsScalarTower O AA V]

theorem Formalism.WachCohomologyFacts.PExt.extMap_apply (f : V →ₗ[O] V) (g : AA →ₐ[O] AA) (w : V) (p : V × AA) :
    extMap f g w p = (f p.1 + g p.2 • w, g p.2) := by sorry

attribute [defeq] Formalism.WachCohomologyFacts.PExt.extMap_apply
