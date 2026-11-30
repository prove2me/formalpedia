-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirFourier.eq_zero_of_forall_twKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:14:38.329138+00:00
-- url     : https://prove2.me/submissions/500a3d39-c511-474b-92da-e29304e9528b

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_ac.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelOfSmallBoxCharacterStatement
import Definitions.hex_05.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedInvariantSmallBoxesStatement
import Definitions.hex_1d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformTwistedInvarianceOnBallStatement
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedBySmallBoxStatement
import Definitions.hex_b2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicRestrictionUnipotentSmoothStatement
import Definitions.hex_d4.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvertibleMatrixLastLineGivenStatement
import Definitions.hex_c7.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothMirabolicKernelEqZero
import Theorems.hex_93.hex_a6.Thm_GlobalTheory_CompanionTheory_MirFourier_mem_chi_row
import Theorems.hex_d1.hex_cc.Thm_GlobalTheory_CompanionTheory_MirFourier_mem_chi_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c9.hex_ad.Thm_GlobalTheory_T_exists_invertible_matrix_last_line_given
import Theorems.hex_eb.hex_47.Thm_GlobalTheory_T_mirabolic_restriction_unipotent_smooth
import Theorems.hex_52.hex_42.Thm_GlobalTheory_T_smooth_vector_fixed_by_small_box
import Theorems.hex_25.hex_ab.Thm_GlobalTheory_T_twisted_invariant_small_boxes
import Theorems.hex_32.hex_98.Thm_GlobalTheory_T_twisted_kernel_of_small_box_character
import Theorems.hex_33.hex_5f.Thm_GlobalTheory_T_uniform_twisted_invariance_on_ball


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier
namespace GlobalTheory.CompanionTheory.MirFourier
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (Mir k (m + 1)) V), IsSmooth τ → ∀ v : V, v ∈ twKer τ (MirUin k (m + 1)) 1 → (∀ g : GL (Fin (m + 1)) k, τ (levi k (m + 1) g) v ∈ twKer τ (MirUin k (m + 1)) (mirChar k ψ m)) → v = 0 := by
  intro k _ _ _ _ ψ hψ hψ1 m V _ _ τ hτ v h0 hg
  have hρ : IsSmooth (τ.comp (unipMir k (m + 1))) := GlobalTheory.T.mirabolic_restriction_unipotent_smooth k (m + 1) V τ hτ
  have hall : ∀ a : Fin (m + 1) → k,
      v ∈ twKer (τ.comp (unipMir k (m + 1))) ⊤ (chiOn k ψ a ⊤) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      exact mem_chi_zero ψ τ h0
    · obtain ⟨g, hgr⟩ := GlobalTheory.T.exists_invertible_matrix_last_line_given k m a ha
      have e : (fun j => (g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (Fin.last m) j) = a := funext hgr
      have := mem_chi_row ψ τ g (hg g)
      rw [e, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
        Module.End.one_apply] at this
      exact this
  obtain ⟨N, hN⟩ := GlobalTheory.T.smooth_vector_fixed_by_small_box k (m + 1) V _ hρ v
  obtain ⟨J, hJ⟩ := GlobalTheory.T.uniform_twisted_invariance_on_ball k ψ hψ (m + 1) V _ v (addCharConductor ψ - N)
    (fun a => GlobalTheory.T.twisted_invariant_small_boxes k (m + 1) V _ (chi k ψ a) v (hall a))
  exact GlobalTheory.T.twisted_kernel_of_small_box_character k ψ hψ hψ1 (m + 1) V _ hρ v N (min J N) (min_le_right _ _) hN
    (fun a ha => hJ (min J N) (min_le_left _ _) a ha)
end GlobalTheory.CompanionTheory.MirFourier
