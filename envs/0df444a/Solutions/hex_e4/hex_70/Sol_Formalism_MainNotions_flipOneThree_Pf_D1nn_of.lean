-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.D1nn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:10:42.015734+00:00
-- url     : https://prove2.me/submissions/3dde76b9-37f5-4f4e-b802-58383cb03063

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Theorems.hex_14.hex_e3.Thm_Formalism_MainNotions_flipOneThree_Pf_logs_of
import Theorems.hex_e9.hex_bf.Thm_Formalism_MainNotions_flipOneThree_Pf_D0_eq_numSeg_mul_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Cst} (hK : K.Pos) {CH : ℝ} {X : Dat} (B : Base K CH X) : 0 ≤ X.D1 K := by
  obtain ⟨h1, -, h3, -⟩ := logs_of B
  unfold Dat.D1
  rw [D0_eq_numSeg_mul_add]
  have hCA : 0 < K.CA := hK.2.2.1
  have hk : 0 ≤ X.k := by linarith [B.hk5]
  have hY : 0 ≤ X.Y := by linarith [B.hY]
  have hlg : 0 ≤ lgA X.p X.a X.m := by linarith
  positivity
end Formalism.MainNotions.flipOneThree.Pf
