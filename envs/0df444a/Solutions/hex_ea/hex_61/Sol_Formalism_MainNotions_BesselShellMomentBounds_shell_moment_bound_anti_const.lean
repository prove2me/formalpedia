-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.shell_moment_bound_anti_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:48:28.88316+00:00
-- url     : https://prove2.me/submissions/6e82164a-1d5a-49aa-a491-16d1c0619a77

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_b8.hex_f4.Thm_Formalism_MainNotions_BesselShellMomentBounds_sizes
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Cg Cq C1 C1' C2 : ℝ) (hCg : 1 ≤ Cg) (h0 : 0 < C1) (h : C1 ≤ C1')
    (ha : ShellMomentBound D Ch Cg Cq C1 C2) : ShellMomentBound D Ch Cg Cq C1' C2 := by
  intro L lam0 ka b bv Bf μG μS νq P w j hH q hq hj
  apply ha L lam0 ka b bv Bf μG μS νq P w j hH q hq
  obtain ⟨hn2, hnb, hbvb, hka, -, -⟩ := sizes D Ch Cg hCg L lam0 ka b bv hH.1 hH.2.1 hH.2.2.1
  refine le_trans hj ?_
  have hn : (0:ℝ) < ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 := by positivity
  apply div_le_div_of_nonneg_left (by linarith) (mul_pos h0 hn)
  exact mul_le_mul_of_nonneg_right h hn.le
end Formalism.MainNotions.BesselShellMomentBounds
