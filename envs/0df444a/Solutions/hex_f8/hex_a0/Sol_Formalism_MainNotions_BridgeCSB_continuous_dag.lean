-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.continuous_dag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:23:02.563332+00:00
-- url     : https://prove2.me/submissions/38e7061a-0f66-48fc-9db8-f8d0c41fa957

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_3c.hex_c3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_mul_apply
import Theorems.hex_00.hex_77.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_row
import Theorems.hex_62.hex_6b.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_sgn_tau
import Theorems.hex_d7.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_tau_tau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution : Continuous (dag (k := k) (r := r)) := by
  have h : (dag (k := k) (r := r)) = fun x => fun i j => sgn k r i * (star (x (tau k r j) (tau k r i)) * sgn k r j) := by
    funext x i j
    unfold dag
    rw [Matrix.mul_assoc, hpk_mul_apply, Matrix.mul_apply, Finset.sum_eq_single (tau k r j)]
    · rw [hpk_row, tau_tau, if_pos rfl, sgn_tau]; rfl
    · intro m _ hm
      rw [hpk_row, if_neg, mul_zero]
      intro e; apply hm; rw [e, tau_tau]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [h]
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fun_prop
end Formalism.MainNotions.BridgeCSB
