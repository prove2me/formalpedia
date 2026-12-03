-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.quantum_minor_level_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:50:33.186279+00:00
-- url     : https://prove2.me/submissions/5ad45501-a1f3-4149-ab49-339d1f3ff9f5

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_25.hex_f7.Thm_Formalism_FourierDecayAlt_P_Qx6_good_qm
import Theorems.hex_da.hex_19.Thm_Formalism_FourierDecayAlt_P_Qx6_quantum_minor_level_eq_hat
import Theorems.hex_c7.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_apply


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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hD : IsOpen D) {t : ℕ} (a b : Fin t → Fin (mdim k r i)) (u : ℂ)
    (F : (levData E i hD).V) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) :
    ((qminor (E0 E i hD) a b u F : (levData E i hD).V) : Mx k r → E) g =
      qminorOp (EH k r) (posL k r i ∘ a) (posL k r i ∘ b) u F g := by
  rw [quantum_minor_level_eq_hat, HatData.hat_apply (good_qm hD a b u)]
  exact level_restriction_apply_on _ hg
end Formalism.FourierDecayAlt.P.Qx6
