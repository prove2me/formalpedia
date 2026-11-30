-- Prove2me | Theorems.hex_1e.hex_18.Thm_Formalism_L2_Th1_F_ThreeTermRelation_threeTermNum_meromorphicAt
-- name    : Formalism.L2.Th1.F.ThreeTermRelation.threeTermNum_meromorphicAt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:27:16.40681+00:00
-- url     : https://prove2.me/theorems/1e18e641-6586-4574-864f-dbdf38f77125
-- title:
--   Three Term Relation: three Term Num meromorphic At
-- statement:
--   The Three Term Relation construction uses the three Term Num meromorphic At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/ThreeTermNumEqTwistedGammaOfSigmaZero.lean#L137-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/ThreeTermNumEqTwistedGammaOfSigmaZero.lean#L137-L142

import Definitions.hex_0c.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_ThetaLine
import Definitions.hex_07.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_ThreeTermNumEqTwistedGammaOfSigmaZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.ThreeTermRelation
variable (L : PeriodPair) (b c : ℂ)

theorem Formalism.L2.Th1.F.ThreeTermRelation.threeTermNum_meromorphicAt (he : SigmaEntire) (z : ℂ) : MeromorphicAt (nAux L b c) z := by sorry
