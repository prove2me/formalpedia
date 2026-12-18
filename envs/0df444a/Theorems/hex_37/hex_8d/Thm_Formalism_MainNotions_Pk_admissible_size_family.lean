-- Prove2me | Theorems.hex_37.hex_8d.Thm_Formalism_MainNotions_Pk_admissible_size_family
-- name    : Formalism.MainNotions.Pk.admissible_size_family
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:06:13.643548+00:00
-- url     : https://prove2.me/theorems/378d8450-3505-5aad-9d38-488fd008b069
-- title:
--   Pk: admissible size family
-- statement:
--   The Pk construction uses the admissible size family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/SumOverPrimesHypotheses.lean#L57-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/SumOverPrimesHypotheses.lean#L57-L79

import Definitions.hex_d0.hex_35.Def_Formalism_SharpRestriction_SmoothDesignExistence_ProvedFamilyStatementClosed
import Definitions.hex_f4.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers
import Definitions.hex_f6.hex_f0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSab
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_56.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_JointsTw
import Definitions.hex_12.hex_42.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GenericFramesLetters
import Definitions.hex_13.hex_b7.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_UniformBoundAllData
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
import Definitions.hex_9e.hex_0b.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LocalBoundElevenComparison
import Definitions.hex_92.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_OrbitEntryBounds
import Definitions.hex_44.hex_d3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SzConstantTerm
import Definitions.hex_01.hex_89.Def_Formalism_PeriodIntegrals_SzCt
import Definitions.hex_45.hex_f2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SzEatI
import Definitions.hex_8a.hex_47.Def_Formalism_PeriodIntegrals_SzEatI
import Definitions.hex_5a.hex_e9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PrimeLogOverP
import Definitions.hex_21.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_SixteenLeMulOfStdOfHypOfHyp0
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_e1.hex_0d.Def_Formalism_SharpRestriction_SmoothDesignExistence_SumOverPrimesHypotheses
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions
open Formalism.MainNotions.G

theorem Formalism.MainNotions.Pk.admissible_size_family {eps : ℝ} (Fm : FamP eps) (hD : DGamSize Fm) : ∃ C : ℝ, 0 ≤ C ∧ ∃ x0 : ℝ, ∀ x ≥ x0,
    ∀ (_ : Fm.x1 < x) (i : Fm.Ix x), WeilJacquetShalikaLaw.TypePrimeSizeConds (Fm.D x i) (Fm.L x i) Fm.GK Fm.cX.err C := by sorry
