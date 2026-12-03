-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.signed_double_expansion_block11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:24.658652+00:00
-- url     : https://prove2.me/submissions/96c05641-178f-4be6-850a-c98f46d4ac39

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_de.hex_13.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aY
import Theorems.hex_3a.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aYb
import Theorems.hex_8d.hex_64.Thm_Formalism_FourierDecayAlt_P_Qx6_double_sign_sum_reindex_ordered
import Theorems.hex_ef.hex_fa.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_tB_apply
import Theorems.hex_70.hex_bb.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_mB_apply
import Theorems.hex_ad.hex_1f.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_end_ext
import Theorems.hex_2d.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_ev_mul
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (ho : IsOpen (UU Dc)) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ) :
    (∑ w : Fin (mdim k r L), ∑ w' : Fin (mdim k r L), ∑ x : Fin (mdim k r L), ∑ x' : Fin (mdim k r L),
      if w ≠ w' ∧ x ≠ x' then (((sg2 w w' * sg2 x x' : ℤ) : ℂ) * (xv k r z' L x' * xbv k r z' L w')) •
        (mulB E L ho (aYb z L w) * (mulB E L ho (aY z L x) *
          mB E L ho (skip2 (min w w') (max w w')) (skip2 (min x x') (max x x')) (uC k r L Y - 1))) else 0) =
      -tB E L ho z z' Y 1 1 := by
  refine stp_end_ext ho (fun Ψ c hc g hg hgD => ?_)
  have key := double_sign_sum_reindex_ordered (R := ℂ) (M := E) (ybv k r z L g) (xbv k r z' L) (yv k r z L g) (xv k r z' L)
    (fun i i' j j' => (LinearMap.toSpanSingleton ℂ E (qminorOp (EH k r) (posL k r L ∘ skip2 i i')
      (posL k r L ∘ skip2 j j') (uC k r L Y - 1) ((Ψ : Fn k r E) c) g)).toAddMonoidHom)
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply] at key
  simp only [map_sum, map_neg, apply_ite (evP ho Ψ c g), map_zero, map_smul, stp_ev_mul ho (sf_aYb z _) Ψ hc hg hgD,
    stp_ev_mul ho (sf_aY z _) Ψ hc hg hgD]
  show _ = -(((tB E L ho z z' Y 1 1 Ψ : (sfData E L ho).V) : Fn k r E) c g)
  rw [stp_tB_apply ho z z' Y 1 1 Ψ hc hg hgD]
  show _ = -(-(chat2L (EH k r) (posL k r L) (uC k r L Y - 1) (yv k r z L) (fun _ => xv k r z' L) (ybv k r z L)
    (fun _ => xbv k r z' L) ((Ψ : Fn k r E) c) g))
  rw [neg_neg]
  unfold chat2L
  rw [← key]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun x' _ => ?_
  split_ifs
  · rw [smul_smul, smul_smul, ← stp_mB_apply ho _ _ _ Ψ hc hg hgD]
    congr 1
    simp only [aY, aYb]
    ring
  · rfl
end Formalism.FourierDecayAlt.P.Qx6
