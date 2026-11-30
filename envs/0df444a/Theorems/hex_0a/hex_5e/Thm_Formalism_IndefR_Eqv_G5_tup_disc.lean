-- Prove2me | Theorems.hex_0a.hex_5e.Thm_Formalism_IndefR_Eqv_G5_tup_disc
-- name    : Formalism.IndefR.Eqv.G5.tup_disc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:32:24.686028+00:00
-- url     : https://prove2.me/theorems/0a5eb925-2006-519a-82f0-bc4b6c583703
-- title:
--   G5: tup disc
-- statement:
--   The G5 construction uses the tup disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/TnsIsTopologicalAddGroup.lean#L186-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/TnsIsTopologicalAddGroup.lean#L186-L221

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

theorem Formalism.IndefR.Eqv.G5.tup_disc (M n : ℕ) :
    DiscreteTopology (Set.range (ratTup (F := F) (AF F) : (Fin n → Fin M → E) → _)) := by sorry
