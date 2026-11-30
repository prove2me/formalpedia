-- Prove2me | Theorems.hex_29.hex_23.Thm_Formalism_MainNotions_RotatedPoints_weighted_bound_rotated_of_expansion
-- name    : Formalism.MainNotions.RotatedPoints.weighted_bound_rotated_of_expansion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:36:45.296142+00:00
-- url     : https://prove2.me/theorems/2923296c-692e-5f8c-bb49-6bd5e377093b
-- title:
--   Rotated Points: weighted bound rotated of expansion
-- statement:
--   The Rotated Points construction uses the weighted bound rotated of expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedUniformRotatedOfExpansion.lean#L147-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedUniformRotatedOfExpansion.lean#L147-L152

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.RotatedPoints
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
variable (D)
variable {D}

theorem Formalism.MainNotions.RotatedPoints.weighted_bound_rotated_of_expansion {Aw Ch Cg dist' C1 C2 : ℝ} {A : ℕ} (hCg : 2 ≤ Cg) (_hAw : 0 ≤ Aw)
    (hQ : QExpAtR D Ch Cg 0 (fun _ _ _ X => ∀ v, AllGaps (X.L v).lam (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4)) dist' A C1 5
      (Aw * ((D.R.rS : ℝ) + 1) ^ 2))
    (hB : BpRealR D Ch Cg dist' A C2 5) :
    theoremBRotated D Aw Ch Cg (2 * C1 + C2 + 6) := by sorry
