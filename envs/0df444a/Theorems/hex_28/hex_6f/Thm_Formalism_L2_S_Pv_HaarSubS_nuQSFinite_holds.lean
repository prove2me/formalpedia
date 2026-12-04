-- Prove2me | Theorems.hex_28.hex_6f.Thm_Formalism_L2_S_Pv_HaarSubS_nuQSFinite_holds
-- name    : Formalism.L2.S.Pv.HaarSubS.nuQSFinite_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:28:19.759614+00:00
-- url     : https://prove2.me/theorems/286facef-06c4-5c36-b1b0-b3bae31fc3fa
-- title:
--   Haar Sub S: nu QSFinite holds
-- statement:
--   The Haar Sub S construction uses the nu QSFinite holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSWire.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSWire.lean#L58-L63

import Mathlib
import Definitions.hex_08.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSF
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_fa.hex_95.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NMeasInv
import Definitions.hex_ad.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotNuSigma
import Definitions.hex_21.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSWire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.HaarSubS

theorem Formalism.L2.S.Pv.HaarSubS.nuQSFinite_holds : NuQSFinite := by sorry
