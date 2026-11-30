-- Prove2me | Theorems.hex_27.hex_9d.Thm_Formalism_MainNotions_BridgeLemma_stPTsum_of_stPT
-- name    : Formalism.MainNotions.BridgeLemma.stPTsum_of_stPT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:00:55.910262+00:00
-- url     : https://prove2.me/theorems/279d714f-0021-5c14-89e4-89a246bfe2ad
-- title:
--   Bridge Lemma: st PTsum of st PT
-- statement:
--   The Bridge Lemma construction uses the st PTsum of st PT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ParabolicSumAdmissibleOfParabolic.lean#L92-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ParabolicSumAdmissibleOfParabolic.lean#L92-L112

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.S.UnitaryVolumeMass MeasureTheory Formalism.QuantumDeterminants
open scoped ENNReal InnerProductSpace
variable (D : D7) (large₂ : SizeData₂ D)

theorem Formalism.MainNotions.BridgeLemma.stPTsum_of_stPT (C' Cl Cg cb Cu cT CT C0 Cn C1 C : ℝ)
    (h : stPT D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 C) : stPTsum D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 C := by sorry
