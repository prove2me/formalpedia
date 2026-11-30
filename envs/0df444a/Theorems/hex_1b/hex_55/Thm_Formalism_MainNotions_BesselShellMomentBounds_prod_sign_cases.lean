-- Prove2me | Theorems.hex_1b.hex_55.Thm_Formalism_MainNotions_BesselShellMomentBounds_prod_sign_cases
-- name    : Formalism.MainNotions.BesselShellMomentBounds.prod_sign_cases
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:55:55.990718+00:00
-- url     : https://prove2.me/theorems/1b557682-6e5f-5bec-9044-a6996857b0a4
-- title:
--   Bessel Shell Moment Bounds: prod sign cases
-- statement:
--   The Bessel Shell Moment Bounds construction uses the prod sign cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L410-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L410-L416

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.prod_sign_cases {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∏ j ∈ s, (if p j then (1 : ℝ) else -1)) = 1 ∨ (∏ j ∈ s, (if p j then (1 : ℝ) else -1)) = -1 := by sorry
