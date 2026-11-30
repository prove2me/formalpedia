-- Prove2me | Theorems.hex_32.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_snoc_zero_injective
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.snoc_zero_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:16:47.848582+00:00
-- url     : https://prove2.me/theorems/3205a685-e932-5a3f-afaa-a32cf6721b93
-- title:
--   Fr: snoc zero injective
-- statement:
--   The Fr construction uses the snoc zero injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrGen.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrGen.lean#L109-L113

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.snoc_zero_injective (r : ℕ) : Function.Injective (snoc0 (E := E) r) := by sorry
