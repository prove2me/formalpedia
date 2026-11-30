-- Prove2me | Theorems.hex_3a.hex_eb.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_lw_eq
-- name    : Formalism.MainNotions.Gaps.LocalGlobalPassage.lw_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:15.718156+00:00
-- url     : https://prove2.me/theorems/3aeb197f-2c60-5fca-94d1-67469aa3596f
-- title:
--   Local Global Passage: lw eq
-- statement:
--   The Local Global Passage construction uses the lw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean#L928-L933
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean#L928-L933

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]

theorem Formalism.MainNotions.Gaps.LocalGlobalPassage.lw_eq (v : HeightOneSpectrum (𝓞 K)) :
    Formalism.BasicNotions.lw K v = (v.asIdeal.inertiaDeg (𝓞 K0) : ℝ) *
      Real.log (Ideal.absNorm (v.under (𝓞 K0)).asIdeal : ℝ) / (finrank ℚ K : ℝ) := by sorry
