-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.quantum_minor_level_eq_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:31.513655+00:00
-- url     : https://prove2.me/submissions/77affa80-e3f5-4a0f-bedd-19447846ee3f

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_01.hex_ac.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_sum
import Theorems.hex_a6.hex_97.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_good_foldr
import Theorems.hex_be.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_foldr
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_dc.hex_e7.Thm_Formalism_FourierDecayAlt_P_Qx6_good_Top
import Theorems.hex_68.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx6_quantum_tensor_level_generator
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_43.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_good_foldr
import Theorems.hex_68.hex_de.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_smul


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
theorem _root_.solution (hD : IsOpen D) {t : ℕ} (a b : Fin t → Fin (mdim k r i)) (u : ℂ) :
    qminor (E0 E i hD) a b u = (levData E i hD).hat (qminorOp (EH k r) (posL k r i ∘ a) (posL k r i ∘ b) u) := by
  have gL : ∀ σ : Equiv.Perm (Fin t), ∀ T ∈ (List.ofFn fun j : Fin t =>
      QuantumDeterminants.Top (E := E) (EH k r) (u - ((j : ℕ) : ℂ)) ((posL k r i ∘ a) (σ j)) ((posL k r i ∘ b) j)),
      (levData E i hD).Good T := by
    intro σ T hT
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hT
    exact good_Top hD _ _ _
  have e : (qminorOp (E := E) (EH k r) (posL k r i ∘ a) (posL k r i ∘ b) u) =
      fun f => ∑ σ : Equiv.Perm (Fin t), (((Equiv.Perm.sign σ : ℤ) : ℂ) •
        (List.ofFn fun j : Fin t => QuantumDeterminants.Top (E := E) (EH k r) (u - ((j : ℕ) : ℂ)) ((posL k r i ∘ a) (σ j))
          ((posL k r i ∘ b) j)).foldr (fun T h => T h) f) := rfl
  rw [e, HatData.hat_sum _ (fun σ _ => (HatData.good_foldr _ (gL σ)).smul _)]
  unfold qminor
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [HatData.hat_smul (HatData.good_foldr _ (gL σ)), HatData.hat_foldr _ (gL σ), List.map_ofFn,
    Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  congr 3
  funext j
  exact quantum_tensor_level_generator hD _ _ _
end Formalism.FourierDecayAlt.P.Qx6
