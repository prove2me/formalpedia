-- Prove2me | Theorems.hex_39.hex_b1.Thm_Formalism_L2_SG_Closed_ScPi_ChkScPi_zz_eq
-- name    : Formalism.L2.SG.Closed.ScPi.ChkScPi.zz_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:29.19396+00:00
-- url     : https://prove2.me/theorems/39b158c9-6ce0-5802-b9d5-677a2fc265c0
-- title:
--   Chk Sc Pi: zz eq
-- statement:
--   The Chk Sc Pi construction uses the zz eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/CoefWeightedLocHolds.lean#L324-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedVolumeStatements/CoefWeightedLocHolds.lean#L324-L326

import Definitions.hex_40.hex_94.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScPsiExists
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_d1.hex_f0.Def_Formalism_PeriodIntegrals_ScPsiExists
import Definitions.hex_0f.hex_7a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScGapBig
import Definitions.hex_13.hex_01.Def_Formalism_PeriodIntegrals_ScGapBig
import Definitions.hex_81.hex_d9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScMuExists
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_49.hex_a4.Def_Formalism_PeriodIntegrals_ScMuExists
import Definitions.hex_97.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScRefExists
import Definitions.hex_08.hex_b7.Def_Formalism_PeriodIntegrals_ScRefExists
import Definitions.hex_a1.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScXuExists
import Definitions.hex_09.hex_93.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScPiFrame
import Definitions.hex_1e.hex_c6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScPiBuild
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_8b.hex_fd.Def_Formalism_PeriodIntegrals_ScPiExists
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_64.hex_2f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeHW
import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_53.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExists
import Definitions.hex_35.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MultiplicityGExists
import Definitions.hex_94.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MExistsCut
import Definitions.hex_ef.hex_72.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MeasWCore
import Definitions.hex_15.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MeasInfXfer
import Definitions.hex_af.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_BesselNVGapPf
import Definitions.hex_63.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ScWlocExists
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Definitions.hex_36.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresSplit
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_06.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_CoefWeightedLocHolds
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed Formalism.L2.SG.Closed.ScPi
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace TensorProduct Classical ENNReal
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Closed.ScPi.ChkScPi

theorem Formalism.L2.SG.Closed.ScPi.ChkScPi.zz_eq {D : D7} (A : UnitaryGroupInstance D) (L : UnitaryLatticeData D) (u : D.what₂.Word) :
    Formalism.UG.hform (starRingEnd A.I.E) A.I.J (zC A L u) (zC A L u) = -(((D.mem u).A.T : ℕ) : A.I.E) := by sorry
