-- Prove2me | solution 3 for PI.EntAtD.W.ExponentialCoefficients.eK_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:38.360574+00:00
-- url     : https://prove2.me/submissions/c0698fb7-be5e-450a-b27f-24f194fe07c1

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_0f.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_ExpCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
open PI.EntAtD.W.ExponentialCoefficients
variable {H : Type} [Fintype H] [DecidableEq H] {N0 N1 : ℕ}
theorem solution (k : JI H N0 N1 → ℕ) (s : Bool) (t : H) (a : Fin N0) (b : Fin N1) :
    eK k ((s, t), a, b) = k (t, a, b) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
