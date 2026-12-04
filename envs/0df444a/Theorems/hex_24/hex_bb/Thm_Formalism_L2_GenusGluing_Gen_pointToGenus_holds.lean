-- Prove2me | Theorems.hex_24.hex_bb.Thm_Formalism_L2_GenusGluing_Gen_pointToGenus_holds
-- name    : Formalism.L2.GenusGluing.Gen.pointToGenus_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:04:44.220476+00:00
-- url     : https://prove2.me/theorems/24bbd101-1525-5170-8549-6c27b7ff9919
-- title:
--   Gen: point To Genus holds
-- statement:
--   The Gen construction uses the point To Genus holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/LocalAdelicEquivHolds.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/LocalAdelicEquivHolds.lean#L19-L20

import Definitions.hex_78.hex_37.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_CommensurableHolds
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_17.hex_f2.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_AsmOfMemComplF
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_28.hex_39.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_LocalAdelicEquivHolds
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

theorem Formalism.L2.GenusGluing.Gen.pointToGenus_holds : PointToGenus := by sorry
