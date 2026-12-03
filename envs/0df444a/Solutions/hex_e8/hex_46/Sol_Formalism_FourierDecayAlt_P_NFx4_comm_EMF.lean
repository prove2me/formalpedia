-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.comm_EMF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:05.713537+00:00
-- url     : https://prove2.me/submissions/ce6d2cd4-638a-4ccd-9f9b-89ad4176130e

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_a3.hex_ea.Thm_Formalism_FourierDecayAlt_P_NFx4_contDiffOn_dZ
import Theorems.hex_a0.hex_8e.Thm_Formalism_FourierDecayAlt_P_NFx4_contDiffOn_dZb
import Theorems.hex_64.hex_db.Thm_Formalism_FourierDecayAlt_P_NFx4_smooth_comp
import Theorems.hex_e4.hex_e8.Thm_Formalism_FourierDecayAlt_P_NFx4_MF_eq
import Theorems.hex_ef.hex_8b.Thm_Formalism_FourierDecayAlt_P_NFx4_eh_comp
import Theorems.hex_c7.hex_9b.Thm_Formalism_FourierDecayAlt_P_Qx5_comm_EM
import Theorems.hex_81.hex_62.Thm_Formalism_FourierDecayAlt_P_Qx5_end_ext
import Theorems.hex_e7.hex_8d.Thm_Formalism_FourierDecayAlt_P_Qx5_ev_M


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
  {U : Set ℂ} (z z' : Fin (2 * r + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (hD : IsOpen D) (hU : IsOpen U) (hDU : ∀ g ∈ D, zetaL k r z z' i g ∈ U) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (a b : Fin (mdim k r i)) :
    Eh (E := E) hD a b * MF z z' hD f - MF z z' hD f * Eh hD a b =
      MF z z' hD (dZ f) * (Eh hD a b * Mh hD _ (sm_zeta z z') - Mh hD _ (sm_zeta z z') * Eh hD a b) +
        MF z z' hD (dZb f) * (Eh hD a b * Mh hD _ (sm_zb z z') - Mh hD _ (sm_zb z z') * Eh hD a b) := by
  have h0 := smooth_comp z z' hD hDU hf
  have h1 := smooth_comp z z' hD hDU (contDiffOn_dZ hU hf)
  have h2 := smooth_comp z z' hD hDU (contDiffOn_dZb hU hf)
  rw [MF_eq z z' hD h0, MF_eq z z' hD h1, MF_eq z z' hD h2]
  refine end_ext fun v g hg => ?_
  rw [comm_EM hD a b h0 v hg, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, Module.End.mul_apply,
    Module.End.mul_apply, ev_M hD h1 _ hg, ev_M hD h2 _ hg, comm_EM hD a b (sm_zeta z z') v hg,
    comm_EM hD a b (sm_zb z z') v hg, eh_comp z z' hD hU hDU hf hg a b]
  simp only [add_smul, mul_smul]
end Formalism.FourierDecayAlt.P.NFx4
