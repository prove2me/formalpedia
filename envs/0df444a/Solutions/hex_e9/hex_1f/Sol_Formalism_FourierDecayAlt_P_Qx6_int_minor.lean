-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.int_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:06:48.252323+00:00
-- url     : https://prove2.me/submissions/56041ed4-d80d-44a7-8a24-9a08858849b8

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_c6.hex_30.Thm_Formalism_FourierDecayAlt_P_Qx6_quantum_minor_level_apply
import Theorems.hex_66.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_hat_apply
import Theorems.hex_dd.hex_eb.Thm_Formalism_FourierDecayAlt_P_Qx6_open_slice
import Theorems.hex_8c.hex_0e.Thm_Formalism_FourierDecayAlt_P_Qx6_level_position_comp_inclusion
import Theorems.hex_d5.hex_95.Thm_Formalism_FourierDecayAlt_P_Qx6_rho_apply
import Theorems.hex_f6.hex_f2.Thm_Formalism_FourierDecayAlt_P_Qx6_pt_mem
import Theorems.hex_75.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_keep_qminor
import Theorems.hex_b0.hex_f2.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generator_preserves_left_space
import Theorems.hex_32.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_good_mB
import Theorems.hex_f4.hex_99.Thm_Formalism_FourierDecayAlt_P_Qx6_int_of
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_a4.hex_0b.Thm_Formalism_FourierDecayAlt_P_Qx2_good_qminor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hW : WeylLevelElementFacts) (hEP : EabPres) (hQ : QMinorLeftH) (hD : IsDom k r z z' l.castSucc D) {t : ℕ}
    (a b : Fin t → Fin (mdim k r l.succ)) (u : ℂ) :
    IntQ (rho E hW l hD.1) (VLeft z l.castSucc hD.1) (qminor (E0 E l.castSucc hD.1) (v0 k l ∘ a) (v0 k l ∘ b) u)
      (mB E l.succ (ho1 l hD.1) a b u) := by
  refine int_of hW hD (keep_qminor _ _ (level_generator_preserves_left_space hEP hD) _ _ _) (fun F _ c hc x hx hxD => ?_)
  rw [quantum_minor_level_apply hD.1 _ _ _ F (pt_mem hW l hc hx hxD), ← Function.comp_assoc, ← Function.comp_assoc,
    level_position_comp_inclusion]
  unfold mB
  rw [sf_hat_apply _ (good_mB _ a b u) _ hc hx hxD]
  have h1 := congrFun (hQ E (2 * r + k + 1) t (Hpk k r) F (posL k r l.succ ∘ a) (posL k r l.succ ∘ b) u
    (w1 k r l (c l))) x
  rw [← h1]
  exact ((Qx2.good_qminor (open_slice (ho1 l hD.1) hc) a b u).loc _ _
    (fun y hy => (rho_apply hW l hD.1 F hc hy.1 hy.2).symm) x ⟨hx, hxD⟩)
end Formalism.FourierDecayAlt.P.Qx6
