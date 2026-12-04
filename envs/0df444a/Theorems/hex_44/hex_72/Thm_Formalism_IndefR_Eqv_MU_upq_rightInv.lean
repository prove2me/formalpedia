-- Prove2me | Theorems.hex_44.hex_72.Thm_Formalism_IndefR_Eqv_MU_upq_rightInv
-- name    : Formalism.IndefR.Eqv.MU.upq_rightInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:17:28.114182+00:00
-- url     : https://prove2.me/theorems/4472499e-aeec-5209-8269-dbcd5e7f3ccc
-- title:
--   MU: upq right Inv
-- statement:
--   The MU construction uses the upq right Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasUpq.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasUpq.lean#L29-L31

import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_e4.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarScaling_MapEqSelfOfIterate
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MinfLev
import Definitions.hex_6a.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_MinfUniqueP
import Definitions.hex_01.hex_cf.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasUpq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Formalism.BasicNotions
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.MU

theorem Formalism.IndefR.Eqv.MU.upq_rightInv (p q : ℕ) (μ : Measure (UpqT p q)) (hμ : μ.IsHaarMeasure) : μ.IsMulRightInvariant := by sorry
