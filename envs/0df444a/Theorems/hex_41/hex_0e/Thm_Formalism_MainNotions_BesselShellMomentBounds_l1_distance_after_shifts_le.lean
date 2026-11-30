-- Prove2me | Theorems.hex_41.hex_0e.Thm_Formalism_MainNotions_BesselShellMomentBounds_l1_distance_after_shifts_le
-- name    : Formalism.MainNotions.BesselShellMomentBounds.l1_distance_after_shifts_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:05:58.643648+00:00
-- url     : https://prove2.me/theorems/410ea588-df43-4b25-9666-132a8b2be5af
-- title:
--   Bessel Shell Moment Bounds: l1 distance after shifts le
-- statement:
--   The Bessel Shell Moment Bounds construction uses the l1 distance after shifts le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2513-L2533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L2513-L2533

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

theorem Formalism.MainNotions.BesselShellMomentBounds.l1_distance_after_shifts_le {n : ℕ} (μ lam0 : Fin n → ℝ) (l : List (Fin n)) :
    l1 (parAfter μ l) lam0 ≤ l1 μ lam0 + l.length := by sorry
