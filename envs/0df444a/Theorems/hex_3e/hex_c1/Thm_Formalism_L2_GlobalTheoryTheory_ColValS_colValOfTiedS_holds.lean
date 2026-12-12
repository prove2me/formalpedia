-- Prove2me | Theorems.hex_3e.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_colValOfTiedS_holds
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.colValOfTiedS_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:37:57.24756+00:00
-- url     : https://prove2.me/theorems/3ec12cb5-4977-5e92-afea-52f521e303dd
-- title:
--   Col Val S: col Val Of Tied S holds
-- statement:
--   The Col Val S construction uses the col Val Of Tied S holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/TransposeBaseMatrixInfinity.lean#L176-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/TransposeBaseMatrixInfinity.lean#L176-L177

import Definitions.hex_a9.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_NatInvMemIntW
import Definitions.hex_3b.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ExistsPrimeToLe
import Definitions.hex_17.hex_fa.Def_Formalism_LocalToGlobal_GlobalTheory_TransposeBaseMatrixInfinity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {u : D.what₂.Word} (B : ColBase D u)

theorem Formalism.L2.GlobalTheoryTheory.ColValS.colValOfTiedS_holds : Formalism.MainNotions.RT.ColumnValuationFromTwistCompatibility := by sorry
