-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_HermNorm_continuous_pointOf_0847939ca07e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:45.981997+00:00
-- url     : https://prove2.me/submissions/acdf802c-eeee-47a4-a3f3-e10e782f1320

import Mathlib
import Definitions.hex_0a.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsMahler
import Definitions.hex_e5.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralLine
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
open MvPolynomial MeasureTheory Matrix
noncomputable section
variable {n : ℕ}
theorem solution (h : HermNorm n) : Continuous h.pointOf := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold h.pointOf; first | fun_prop | continuity | measurability | simp_all | aesop)
