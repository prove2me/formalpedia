-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_PBG_AAop_zero__b3e62ca9de34
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:08:58.768853+00:00
-- url     : https://prove2.me/submissions/8f595043-6947-4701-8f67-f05dba447583

import Definitions.hex_24.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstDerivativeAtNormalSet
import Definitions.hex_f3.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VLetZeroNear
import Theorems.hex_10.hex_03.Thm_Formalism_FourierDecayAlt_P_PBG_qminorOp_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem solution (m : ℕ) (hm : m ≤ r) (u : ℂ) (g : Q.Mx k r) :
    C3.AAop k r m hm u (fun _ : Q.Mx k r => (0 : E)) g = 0 := by
  unfold C3.AAop
  apply Finset.sum_eq_zero
  intro c _
  split_ifs
  · rw [qminorOp_zero]; simp
  · rfl
