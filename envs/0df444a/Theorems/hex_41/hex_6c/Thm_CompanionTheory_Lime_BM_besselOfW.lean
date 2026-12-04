-- Prove2me | Theorems.hex_41.hex_6c.Thm_CompanionTheory_Lime_BM_besselOfW
-- name    : CompanionTheory.Lime.BM.besselOfW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:16:25.435685+00:00
-- url     : https://prove2.me/theorems/416cc5bc-a021-5595-bf77-10c1497212a5
-- title:
--   BM: bessel Of W
-- statement:
--   The BM construction uses the bessel Of W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/UniqGapOfBmu.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/UniqGapOfBmu.lean#L15-L16

import Definitions.hex_f6.hex_21.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_WuFinal
import Definitions.hex_22.hex_d1.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AmplitudeOrbitalIntegral
import Definitions.hex_43.hex_86.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSchurOfDec
import Definitions.hex_51.hex_1d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfUniqGap
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_b8.hex_cd.Def_CompanionTheory_AutomorphicTheory_RankOneTori_KDense
import Definitions.hex_6f.hex_12.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_UniqGapOfBmu
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM

theorem CompanionTheory.Lime.BM.besselOfW (h : CompanionTheory.Bmu.BesselMapUniqGap) : Formalism.L2.SG.LocWSOf.BesselOfW := by sorry
