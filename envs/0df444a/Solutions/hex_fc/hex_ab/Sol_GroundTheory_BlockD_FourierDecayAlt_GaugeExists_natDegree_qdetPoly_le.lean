-- Prove2me | solution 1 for GroundTheory.BlockD.FourierDecayAlt.GaugeExists.natDegree_qdetPoly_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:42:28.34411+00:00
-- url     : https://prove2.me/submissions/c75b8dee-6b61-43ed-9186-4e6cb135505c

import Mathlib
import Definitions.hex_c6.hex_99.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_RotationOfDiagonalGenerator
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Theorems.hex_01.hex_dc.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_natDegree_prod_le
import Theorems.hex_0f.hex_a0.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_fixed_add_support
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Polynomial Formalism.REAL
open GroundTheory GroundTheory.BlockD GroundTheory.BlockD.FourierDecayAlt GroundTheory.BlockD.FourierDecayAlt.GaugeExists
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace GroundTheory.BlockD.FourierDecayAlt.GaugeExists
theorem _root_.solution {n : ℕ} (E : Fin n → Fin n → A) : (qdetPoly E).natDegree ≤ n := by
  unfold qdetPoly
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le E σ).trans ?_
  have := fixed_add_support σ
  omega
end GroundTheory.BlockD.FourierDecayAlt.GaugeExists
