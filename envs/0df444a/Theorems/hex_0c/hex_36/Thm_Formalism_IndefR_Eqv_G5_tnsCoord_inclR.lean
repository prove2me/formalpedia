-- Prove2me | Theorems.hex_0c.hex_36.Thm_Formalism_IndefR_Eqv_G5_tnsCoord_inclR
-- name    : Formalism.IndefR.Eqv.G5.tnsCoord_inclR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:41:48.580964+00:00
-- url     : https://prove2.me/theorems/0c3699b5-592f-5d35-8224-ee3c4e88bd77
-- title:
--   G5: tns Coord incl R
-- statement:
--   The G5 construction uses the tns Coord incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/TnsIsTopologicalAddGroup.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/TnsIsTopologicalAddGroup.lean#L50-L56

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_1f.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_TnsIsTopologicalAddGroup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {d : ℕ} (b : Module.Basis (Fin d) F E)

theorem Formalism.IndefR.Eqv.G5.tnsCoord_inclR (e : E) (k : Fin d) :
    tnsCoord b (inclR (AF F) e) k = algebraMap F (AF F) (b.repr e k) := by sorry
