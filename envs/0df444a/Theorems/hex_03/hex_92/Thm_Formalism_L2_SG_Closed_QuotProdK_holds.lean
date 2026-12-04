-- Prove2me | Theorems.hex_03.hex_92.Thm_Formalism_L2_SG_Closed_QuotProdK_holds
-- name    : Formalism.L2.SG.Closed.QuotProdK_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:05:06.11901+00:00
-- url     : https://prove2.me/theorems/039267b3-e62b-59e5-a4a0-f0711ff1f277
-- title:
--   Closed: Quot Prod K holds
-- statement:
--   The Closed construction uses the Quot Prod K holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/SettingExistsOfGap.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/SettingExistsOfGap.lean#L19-L19

import Definitions.hex_06.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_CoefWeightedLocHolds
import Definitions.hex_0e.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFromLoc
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Definitions.hex_46.hex_5d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NUnimodLoc
import Definitions.hex_a6.hex_5d.Def_Formalism_PeriodIntegrals_NUnimodLoc
import Definitions.hex_be.hex_72.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotProdK
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_aa.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_SettingExistsOfGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.SplitPrimeNormLemmas
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed

theorem Formalism.L2.SG.Closed.QuotProdK_holds : Formalism.L2.SG.Pf.WFL.QuotProdK := by sorry
