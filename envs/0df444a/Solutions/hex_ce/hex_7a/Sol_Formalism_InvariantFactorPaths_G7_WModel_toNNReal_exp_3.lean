-- Prove2me | solution 3 for Formalism.InvariantFactorPaths.G7.WModel.toNNReal_exp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:01:35.710032+00:00
-- url     : https://prove2.me/submissions/08359264-e3e4-4a37-8e17-0dc69b64766f

import Mathlib
import Definitions.hex_90.hex_4a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementW
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.InvariantFactorPaths.G7.WModel
variable (p : ℕ) [hp : Fact p.Prime]
theorem solution {e : ℝ≥0} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold WithZeroMulInt.toNNReal; try unfold WithZero.exp; first | rfl | omega | ring | norm_num | simp_all | grind)
