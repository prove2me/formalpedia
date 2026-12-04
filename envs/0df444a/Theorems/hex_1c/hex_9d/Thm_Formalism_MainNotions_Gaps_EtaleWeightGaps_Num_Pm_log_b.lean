-- Prove2me | Theorems.hex_1c.hex_9d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Pm_log_b
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm.log_b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:20:46.402148+00:00
-- url     : https://prove2.me/theorems/1c9dd004-8b78-5600-9542-82525673f493
-- title:
--   Pm: log b
-- statement:
--   The Pm construction uses the log b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/PolyConstantLeZBasePowFour.lean#L82-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/PolyConstantLeZBasePowFour.lean#L82-L83

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_3c.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_TwoFmLeRdE
import Definitions.hex_ca.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_CondLam
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm.log_b (L : SizeData₂ D) : Real.log L.sc.b = L.sc.L := by sorry
