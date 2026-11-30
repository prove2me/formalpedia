-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.ranks_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:32:43.323561+00:00
-- url     : https://prove2.me/submissions/4ed7a4ad-bb7c-4a56-bd0f-10dc3fa4c03b

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_00.hex_8a.Thm_Formalism_MainNotions_flipTwoThree_b_one_le_f
import Theorems.hex_9a.hex_c3.Thm_P2M_Formalism_MainNotions_flipTwoThree_N_pos__2095adf4831e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (i : ℕ) (hi : i < D.R.m) :
    1 ≤ D.R.N i ∧ 1 ≤ D.R.N (i + 1) ∧ D.R.N i ≤ D.R.N (i + 1) ∧ D.R.N (i + 1) ≤ D.R.N D.R.m ∧ 1 ≤ D.R.m ∧
      1 ≤ D.R.f ∧ D.R.f ≤ D.R.N D.R.m ∧ D.R.N D.R.m ≤ D.R.m * D.R.N (i + 1) := by
  have hm1 : 1 ≤ D.R.m := by have := D.R.two_le_m; omega
  refine ⟨N_pos' D i, N_pos' D (i + 1), ?_, ?_, hm1, ?_, ?_, ?_⟩
  · unfold Ranks.N; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) _
  · unfold Ranks.N; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
  · exact b_one_le_f D
  · have := D.R.f_le_k
    unfold Ranks.f Ranks.n Ranks.N
    omega
  · unfold Ranks.N
    have a1 : D.R.k ≤ D.R.m * D.R.k := Nat.le_mul_of_pos_left _ hm1
    have a2 : D.R.m * (D.R.t + 1) ≤ D.R.m * ((i + 1) * (D.R.t + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos i))
    calc D.R.k + D.R.m * (D.R.t + 1) ≤ D.R.m * D.R.k + D.R.m * ((i + 1) * (D.R.t + 1)) := Nat.add_le_add a1 a2
      _ = D.R.m * (D.R.k + (i + 1) * (D.R.t + 1)) := (Nat.mul_add _ _ _).symm
end Formalism.MainNotions.flipTwoThree
