-- Prove2me | Theorems.hex_27.hex_a0.Thm_Formalism_MainNotions_BesselShellMomentBounds_theorem_B_first_bound_one_place
-- name    : Formalism.MainNotions.BesselShellMomentBounds.theorem_B_first_bound_one_place
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:18:20.622694+00:00
-- url     : https://prove2.me/theorems/27a0cd2c-29f2-4c85-9116-7b2e95f94f52
-- title:
--   Bessel Shell Moment Bounds: theorem B first bound one place
-- statement:
--   The Bessel Shell Moment Bounds construction uses the theorem B first bound one place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L985-L990
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L985-L990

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
variable (D : D7)
variable {D}

theorem Formalism.MainNotions.BesselShellMomentBounds.theorem_B_first_bound_one_place {Ch Cg CK : ℝ} {A : ℕ} (hCg : 2 ≤ Cg)
    (hO : OnePlace D Ch Cg 0 (fun _ _ _ _ => True) A CK 4 0) : Formalism.MainNotions.OnePlaceEstimates.RotatedSumBound D Ch Cg (CK + 6) := by sorry
