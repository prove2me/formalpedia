-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrD.frame_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:42:59.110477+00:00
-- url     : https://prove2.me/submissions/8e508832-cede-4355-ae72-c5a45f76d4f4

import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_80.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction
import Theorems.hex_ca.hex_41.Thm_Formalism_FourierDecayAlt_P_QrD_unitB_conj_mulVec
import Theorems.hex_93.hex_62.Thm_Formalism_FourierDecayAlt_P_Qx2_herm_star
import Theorems.hex_10.hex_ad.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_lie
import Theorems.hex_cb.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_mulVec
import Theorems.hex_91.hex_f7.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrD
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.QrD
theorem _root_.solution {m : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {Bs : Fin m → Fin (2 * r + k + 1) → ℂ}
    (hB : IsFrameOf k r [z] Bs) (a b : Fin m) :
    InLieW k r z (hpart1 (Hpk k r) (unitB (Hpk k r) Bs a b)) ∧
      InLieW k r z (hpart2 (Hpk k r) (unitB (Hpk k r) Bs a b)) := by
  have hl := Qx8.unitB_lie Bs hB.1 (Fin.last r) a b
  have h0 : ∀ c, herm (Hpk k r) z (Bs c) = 0 := by
    intro c
    rw [← Qx2.herm_star, hB.2.2 c z (by simp), star_zero]
  have z1 : unitB (Hpk k r) Bs a b *ᵥ z = 0 := by
    rw [Qx8.unitB_mulVec, h0, zero_smul]
  have z2 : ((Hpk k r)⁻¹ * (unitB (Hpk k r) Bs a b)ᴴ * Hpk k r) *ᵥ z = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, unitB_conj_mulVec _ _ _ _ _ (h0 a), Matrix.mulVec_zero]
  refine ⟨⟨hl.1, ?_⟩, ⟨hl.2, ?_⟩⟩
  · unfold hpart1; rw [Matrix.smul_mulVec, Matrix.sub_mulVec, z1, z2]; simp
  · unfold hpart2; rw [Matrix.smul_mulVec, Matrix.add_mulVec, z1, z2]; simp
end Formalism.FourierDecayAlt.P.QrD
