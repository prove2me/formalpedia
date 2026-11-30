-- Prove2me | Theorems.hex_16.hex_f4.Thm_Formalism_MainNotions_BesselShellMomentBounds_R_le
-- name    : Formalism.MainNotions.BesselShellMomentBounds.R_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:14.45079+00:00
-- url     : https://prove2.me/theorems/16f46d02-e0b3-5b24-b8e2-261e1b92e076
-- title:
--   Bessel Shell Moment Bounds: R le
-- statement:
--   The Bessel Shell Moment Bounds construction uses the R le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2021-L2051
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2021-L2051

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
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.R_le (b C1 Ch ka n t : ℝ) (hb : 2 ≤ b) (hC1 : 1 ≤ C1) (hn1 : 1 ≤ n) (hn : n ≤ b) (hka : 0 < ka)
    (hkinv : ka⁻¹ ≤ b ^ Ch) (ht0 : 0 ≤ t) (ht : t ≤ b) :
    C1 * n ^ 2 * (b + t) / ka ≤ b ^ (Real.logb 2 C1 + 4 + |Ch|) := by sorry
