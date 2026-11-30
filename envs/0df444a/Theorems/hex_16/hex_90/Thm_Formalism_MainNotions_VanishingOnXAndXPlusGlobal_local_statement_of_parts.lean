-- Prove2me | Theorems.hex_16.hex_90.Thm_Formalism_MainNotions_VanishingOnXAndXPlusGlobal_local_statement_of_parts
-- name    : Formalism.MainNotions.VanishingOnXAndXPlusGlobal.local_statement_of_parts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:09:43.658115+00:00
-- url     : https://prove2.me/theorems/169013ed-3c34-53d3-90d6-3d18c315ab70
-- title:
--   Vanishing On XAnd XPlus Global: local statement of parts
-- statement:
--   The Vanishing On XAnd XPlus Global construction uses the local statement of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GlobalAssemblyOfStatements.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GlobalAssemblyOfStatements.lean#L76-L82

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.VanishingOnXAndXPlusGlobal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.VanishingOnXAndXPlusGlobal.local_statement_of_parts (D : D7) (h0 : HarishChandraFormulaStatement D) (h1 : IntegralityFromMetric D) (h2 : HodgeTateFromSandwich D) (h3 : TowerRallisLemma D) (h4 : ThetaChernBoundOfLastLine D)
    (h5 : GGFromIrreducibility D) : Stmt D := by sorry
