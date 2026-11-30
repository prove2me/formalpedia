-- Prove2me | solution 1 for Formalism.MainNotions.RotatedPoints.weighted_uniform_rotated_of_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:19:40.205604+00:00
-- url     : https://prove2.me/submissions/18862258-1409-4d4e-a1ea-cc4cfb56c490

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Theorems.hex_29.hex_23.Thm_Formalism_MainNotions_RotatedPoints_weighted_bound_rotated_of_expansion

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
namespace Formalism.MainNotions.RotatedPoints
theorem _root_.solution (h : WeightedExpansionRotated) : WeightedBoundRotatedUniform := by
  intro Aw Ch hAw
  obtain ⟨C1, C2, dist', A, Cg₀, hCg₀, hall⟩ := h Aw Ch hAw
  refine ⟨2 * C1 + C2 + 6, Cg₀, fun Cg hCg D => ?_⟩
  obtain ⟨hQ, hB⟩ := hall Cg hCg D
  exact weighted_bound_rotated_of_expansion (le_trans hCg₀ hCg) hAw hQ hB
end Formalism.MainNotions.RotatedPoints
