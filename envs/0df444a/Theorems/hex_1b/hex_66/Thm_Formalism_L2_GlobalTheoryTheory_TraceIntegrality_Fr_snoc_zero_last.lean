-- Prove2me | Theorems.hex_1b.hex_66.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_snoc_zero_last
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.snoc_zero_last
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:25:04.388614+00:00
-- url     : https://prove2.me/theorems/1b66e1f2-e66b-4d96-b3d0-63406c25d6ea
-- title:
--   Fr: snoc zero last
-- statement:
--   The Fr construction uses the snoc zero last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrGen.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrGen.lean#L106-L107

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.snoc_zero_last (r : ℕ) (y : Fin r → E) : snoc0 r y (Fin.last r) = 0 := by sorry
