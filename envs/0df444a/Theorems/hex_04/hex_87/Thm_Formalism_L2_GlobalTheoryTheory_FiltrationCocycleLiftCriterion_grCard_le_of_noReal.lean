-- Prove2me | Theorems.hex_04.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_grCard_le_of_noReal
-- name    : Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.grCard_le_of_noReal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:02.359638+00:00
-- url     : https://prove2.me/theorems/04878d20-20e7-548f-abcf-18545c6b402d
-- title:
--   Filtration Cocycle Lift Criterion: gr Card le of no Real
-- statement:
--   The Filtration Cocycle Lift Criterion construction uses the gr Card le of no Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL2/TotallyComplexOfNoReal.lean#L88-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL2/TotallyComplexOfNoReal.lean#L88-L150

import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_bc.hex_b5.Def_Formalism_UnipotentAdelicQuotients_ClassNumberQuad
import Definitions.hex_37.hex_c4.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_TotallyComplexOfNoReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes NumberField
variable {K0 : Type} [Field K0] [NumberField K0]

theorem Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.grCard_le_of_noReal (hE : IsEmpty (K0 →+* ℝ)) (qq : Ideal (𝓞 K0)) (hqq : qq ≠ ⊥) :
    Nat.card (RayCls K0 qq) ≤ classNumber K0 * Ideal.absNorm qq ∧ 0 < Nat.card (RayCls K0 qq) := by sorry
