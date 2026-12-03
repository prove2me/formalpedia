-- Prove2me | Theorems.hex_12.hex_79.Thm_Formalism_L2_Host_LevelTied_prime
-- name    : Formalism.L2.Host.LevelTied.prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:55:10.975273+00:00
-- url     : https://prove2.me/theorems/12790838-6d4d-5d31-bdc1-5d7542b9b3a4
-- title:
--   Level Tied: prime
-- statement:
--   The Level Tied construction uses the prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/LeastSplitAuxiliaryPrimeThetaChainSpec.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/LeastSplitAuxiliaryPrimeThetaChainSpec.lean#L107-L114

import Definitions.hex_df.hex_b1.Def_Formalism_LocalToGlobal_UnitaryNorms_ArtGCut
import Definitions.hex_f8.hex_f1.Def_Formalism_LocalToGlobal_UnitaryNorms_JointCut
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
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
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions
variable (D : D7)
variable {D}

theorem Formalism.L2.Host.LevelTied.prime (h : LevelTied D) : ∀ p ∈ D.host.levelPrimes, p.Prime := by sorry
