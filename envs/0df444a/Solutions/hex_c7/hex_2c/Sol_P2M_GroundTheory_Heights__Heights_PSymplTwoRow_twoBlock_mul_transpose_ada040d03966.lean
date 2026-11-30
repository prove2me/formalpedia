-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PSymplTwoRow_twoBlock_mul_transpose_ada040d03966
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T04:46:26.893801+00:00
-- url     : https://prove2.me/submissions/831221eb-eb92-46bc-813a-bae08e5ed1cb

import Mathlib
import Definitions.hex_61.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsSympl
import Definitions.hex_65.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSymplTwoRow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix
open GroundTheory.Heights₂.Heights.PSymplTwoRow
namespace GroundTheory.Heights₂.Heights.PSymplTwoRow
theorem _root_.solution {n : ℕ} {c d x y : ℤ} (h : x * c + y * d = 1) :
    twoBlock n c d x y * (twoBlock n x y c d)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
  simp [twoBlock, Fin.sum_univ_succ, Matrix.one_apply, Pi.single_apply] <;>
  first | linarith | (split_ifs <;> simp_all [Fin.ext_iff]) | simp [Fin.ext_iff]
end GroundTheory.Heights₂.Heights.PSymplTwoRow
