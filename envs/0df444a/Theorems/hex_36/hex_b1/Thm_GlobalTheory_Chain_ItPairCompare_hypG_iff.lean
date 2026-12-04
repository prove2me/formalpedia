-- Prove2me | Theorems.hex_36.hex_b1.Thm_GlobalTheory_Chain_ItPairCompare_hypG_iff
-- name    : GlobalTheory.Chain.ItPairCompare.hypG_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:09:39.679202+00:00
-- url     : https://prove2.me/theorems/36b16d51-e5e3-5221-aa6d-658ecc5cdcd3
-- title:
--   It Pair Compare: hyp G iff
-- statement:
--   The It Pair Compare construction uses the hyp G iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean#L96-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParIffStepGap.lean#L96-L116

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0d.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilSignShift
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig shiftPar alV alW lamS lamT StepGap StepWeil VacVec fockOf)
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.ItPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Chain.ItPairCompare.hypG_iff {t n : ℕ} {al be ga de : List ℚ} (hnd : (al ++ be ++ ga ++ de).Nodup)
    (hn : (signed (al ++ be) (ga ++ de) 0).card = n) :
    HypG t al be ga de ↔
      NcGapGt (signed (al ++ be) (ga ++ de) 0) (((n + t : ℕ) : ℝ) ^ 3) ∧
      NcGapGt (signed (al ++ block t ++ de) (ga ++ be) 0) (((n + t : ℕ) : ℝ) ^ 3) ∧
      NcGapGe (signed (al ++ be) (ga ++ de) 0)
        (120 * (n : ℝ) * (minSig (signed (al ++ be) (ga ++ de) 0) : ℝ) ^ ((3 : ℝ) / 2)) := by sorry
