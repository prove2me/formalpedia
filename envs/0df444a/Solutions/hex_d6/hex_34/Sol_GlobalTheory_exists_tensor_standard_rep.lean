-- Prove2me | solution 1 for GlobalTheory.exists_tensor_standard_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:04:22.662456+00:00
-- url     : https://prove2.me/submissions/bbd4bbda-d4ac-4be1-a796-ba22655942bd

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_1a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExpansionUwGroup
import Definitions.hex_e0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTensorStandardRep
import Theorems.hex_23.hex_20.Thm_GlobalTheory_TensorStd_tenOp_apply
import Theorems.hex_53.hex_66.Thm_GlobalTheory_TensorStd_tenOp_norm
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_e4.hex_45.Thm_GlobalTheory_FrameExpansion_frame_expansion_uw_group

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
noncomputable section
namespace GlobalTheory.TensorStd
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k : ℕ}
end GlobalTheory.TensorStd
namespace GlobalTheory
open TensorStd
private lemma herm_sum_smul_left' {n m : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (a : Fin m → ℂ)
    (w : Fin m → Fin n → ℂ) (u : Fin n → ℂ) :
    herm H (∑ c, a c • w c) u = ∑ c, a c * herm H (w c) u := by
  simp [herm, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul]
private lemma herm_sum_smul_right' {n m : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (a : Fin m → ℂ)
    (w : Fin m → Fin n → ℂ) (v : Fin n → ℂ) :
    herm H v (∑ c, a c • w c) = ∑ c, star (a c) * herm H v (w c) := by
  simp [herm, star_sum, sum_dotProduct, star_smul, smul_dotProduct]
end GlobalTheory
end
end

set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
noncomputable section
open GlobalTheory
open TensorStd
namespace GlobalTheory
theorem _root_.solution :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (k r : ℕ) (z : (Fin (2 * r + k + 1) → ℂ)) (π : Mx k r → (V →L[ℂ] V)) (B : Fin k → (Fin (2 * r + k + 1) → ℂ)), inWb k r z → 0 < Tz k r z → IsRepW k r z π → (∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖) → IsFrameOf k r [z] B → ∃ πt : Mx k r → ((PiLp 2 (fun _ : Fin k => V)) →L[ℂ] (PiLp 2 (fun _ : Fin k => V))), IsRepW k r z πt ∧ (∀ h ∈ UWset k r z, ∀ v, ‖πt h v‖ = ‖v‖) ∧ (∀ h ∈ UWset k r z, ∀ y c, πt h y c = ∑ d, herm (Hpk k r) (h *ᵥ B d) (B c) • π h (y d)) := by
  intro V _ _ _ k r z π B hz hT hπ hiso hB
  obtain ⟨hcomp, hgrp⟩ := GlobalTheory.FrameExpansion.frame_expansion_uw_group k r z B hz hT hB

  have hexp : ∀ h ∈ UWset k r z, ∀ d,
      h *ᵥ B d = ∑ e, herm (Hpk k r) (h *ᵥ B d) (B e) • B e := by
    intro h hh d
    obtain ⟨h1, h2⟩ := (hgrp h hh).1 (B d) (hB.1 d) (hB.2.2 d z (List.mem_singleton_self z))
    exact hcomp _ h1 h2
  refine ⟨fun h => tenOp (fun c d => herm (Hpk k r) (h *ᵥ B d) (B c)) (π h), ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun y => PiLp.ext fun c => ?_
    rw [tenOp_apply, hπ.1.1]
    simp [hB.2.1]
  · intro a ha b hb
    refine ContinuousLinearMap.ext fun y => PiLp.ext fun c => ?_
    simp only [ContinuousLinearMap.comp_apply, tenOp_apply, hπ.1.2 a ha b hb, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    conv_lhs => rw [← Matrix.mulVec_mulVec, hexp b hb d, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
    rw [herm_sum_smul_left']
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  · rw [continuousOn_clm_apply]
    intro y
    have hrepr : ∀ h, tenOp (fun c d => herm (Hpk k r) (h *ᵥ B d) (B c)) (π h) y =
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => V)).symm
          (fun c => ∑ d, herm (Hpk k r) (h *ᵥ B d) (B c) • π h (y d)) := by
      intro h
      exact PiLp.ext fun c => by rw [tenOp_apply]; rfl
    simp only [hrepr]
    refine (PiLp.continuousLinearEquiv 2 ℂ _).symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.2 fun c => continuousOn_finsetSum _ fun d _ => ?_
    refine ContinuousOn.smul ?_ (hπ.2.clm_apply continuousOn_const)
    exact Continuous.continuousOn (by unfold herm; fun_prop)
  · intro h hh y
    refine tenOp_norm _ _ (fun d e => ?_) (hiso h hh) y
    have hpres := (hgrp h hh).2.1 (B e) (B d)
    rw [hB.2.1 e d] at hpres
    rw [← hpres]
    conv_rhs => rw [hexp h hh d, herm_sum_smul_right']
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  · intro h hh y c
    exact tenOp_apply _ _ _ _
end GlobalTheory
