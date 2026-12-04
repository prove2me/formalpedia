-- Prove2me | Theorems.hex_20.hex_31.Thm_Formalism_L2_SG_Pf_WuDec_LS_NHloc_eq
-- name    : Formalism.L2.SG.Pf.WuDec.LS.NHloc_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:39:04.299274+00:00
-- url     : https://prove2.me/theorems/2031d696-7977-550e-9d73-fbf135dfd2cd
-- title:
--   LS: NHloc eq
-- statement:
--   The LS construction uses the NHloc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/LocScalar.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/LocScalar.lean#L31-L32

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Mathlib
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_dc.hex_7d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_CoefWeightedLocHolds
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_be.hex_72.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotProdK
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_ce.hex_0e.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec Formalism.L2.SG.Pf.WuDec.LS
open Formalism.L2.SG.Pf.WuDec
open Classical Formalism.L2.SG.Pf.WFL
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.Pf.WuDec.LS.NHloc_eq (v : InfinitePlace X.B.I.F) : NHloc X u v = QPK.prodSet (Nloc X u v) (Hfix X u v) := by sorry
