-- Prove2me | Theorems.hex_2f.hex_36.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_linearIndependent_of_det_gram
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.linearIndependent_of_det_gram
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:28:17.728532+00:00
-- url     : https://prove2.me/theorems/2f3628f9-4a4c-5da1-a1fb-5a61d8edefa5
-- title:
--   R6: linear Independent of det gram
-- statement:
--   The R6 construction uses the linear Independent of det gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LinearIndependentOfDetGram.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LinearIndependentOfDetGram.lean#L22-L36

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_39.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LinearIndependentOfDetGram
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.linearIndependent_of_det_gram {K V ι : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] (h : V →ₗ⋆[K] V →ₗ[K] K) (x : ι → V) (hd : (gram h x).det ≠ 0) :
    LinearIndependent K x := by sorry
