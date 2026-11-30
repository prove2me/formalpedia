-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.level_generators_gl_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:45:06.041439+00:00
-- url     : https://prove2.me/submissions/6c62dfa4-dd4a-49d2-b8fb-cf6cecce835f

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_e6.hex_55.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_congr
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_0e.hex_7b.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_good
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_21.hex_a0.Thm_Formalism_FourierDecayAlt_P_Qx2_good_zero
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_c6.hex_e2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_good_zero
import Theorems.hex_59.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_comp
import Theorems.hex_f4.hex_d1.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_sub
import Theorems.hex_81.hex_93.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_zero
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hGl : EabGlLev) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (i : Fin (r + 1))
    {D : Set (Mx k r)} (hD : IsOpen D) : GlRel (E0 E i hD) := by
  intro a b c d
  have g := fun a b => level_generator_good (E := E) (i := i) hD a b
  have e1 : (if b = c then E0 E i hD a d else 0) =
      (levData E i hD).hat (fun f => if b = c then EH k r (posL k r i a) (posL k r i d) f else 0) := by
    split_ifs
    · rfl
    · exact HatData.hat_zero.symm
  have e2 : (if d = a then E0 E i hD c b else 0) =
      (levData E i hD).hat (fun f => if d = a then EH k r (posL k r i c) (posL k r i b) f else 0) := by
    split_ifs
    · rfl
    · exact HatData.hat_zero.symm
  have g1 : (levData E i hD).Good (fun f => if b = c then EH k r (posL k r i a) (posL k r i d) f else 0) := by
    split_ifs
    · exact g a d
    · exact HatData.good_zero
  have g2 : (levData E i hD).Good (fun f => if d = a then EH k r (posL k r i c) (posL k r i b) f else 0) := by
    split_ifs
    · exact g c b
    · exact HatData.good_zero
  rw [e1, e2]
  unfold E0
  rw [← HatData.hat_comp (g a b) (g c d), ← HatData.hat_comp (g c d) (g a b),
    ← HatData.hat_sub ((g a b).comp (g c d)) ((g c d).comp (g a b)), ← HatData.hat_sub g1 g2]
  refine HatData.hat_congr (((g a b).comp (g c d)).sub ((g c d).comp (g a b))) (g1.sub g2) ?_
  intro f hf
  refine (level_restriction_eq_iff _ _).2 (fun x hx => ?_)
  have := hGl E k r i D a b c d f hD hf x hx
  simp only [Pi.sub_apply]
  rw [this]
  split_ifs <;> simp
end Formalism.FourierDecayAlt.P.Qx6
