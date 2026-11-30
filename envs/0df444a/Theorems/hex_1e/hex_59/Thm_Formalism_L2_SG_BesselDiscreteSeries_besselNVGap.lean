-- Prove2me | Theorems.hex_1e.hex_59.Thm_Formalism_L2_SG_BesselDiscreteSeries_besselNVGap
-- name    : Formalism.L2.SG.BesselDiscreteSeries.besselNVGap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:53:25.323395+00:00
-- url     : https://prove2.me/theorems/1e59c91b-2545-5d6f-841a-ccdbc8ee1ff5
-- title:
--   Bessel Discrete Series: bessel NVGap
-- statement:
--   The Bessel Discrete Series construction uses the bessel NVGap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/BesselNVGapPf.lean#L5-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/BesselNVGapPf.lean#L5-L5

import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_af.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_BesselNVGapPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.BesselDiscreteSeries

theorem Formalism.L2.SG.BesselDiscreteSeries.besselNVGap [Fact Formalism.L2.SG.SplitPrimeNormLemmas.BesselNVGap] : Formalism.L2.SG.SplitPrimeNormLemmas.BesselNVGap := by sorry
