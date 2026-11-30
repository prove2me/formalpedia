-- Prove2me | solution 1 for GlobalTheory.QSA.strongApprox_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:47.983606+00:00
-- url     : https://prove2.me/submissions/49f821d9-fb2f-4661-b58d-fb9a51000fff

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionSplitOfIsotropicNormStatement
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSL2AdelesStatement
import Definitions.hex_32.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationNormOneSplitQuaternionAlgebra
import Theorems.hex_bf.hex_48.Thm_P2M_GlobalTheory_QSA_Split___smul_b67c16d59b17
import Theorems.hex_8d.hex_93.Thm_P2M_GlobalTheory_QSA_Split___map_ee8f5b2990e2
import Theorems.hex_5a.hex_83.Thm_P2M_GlobalTheory_QSA_Split_____5795afa9c0b7
import Theorems.hex_3c.hex_e0.Thm_P2M_GlobalTheory_QSA_Split___mul_b478eec2fd63
import Theorems.hex_17.hex_bc.Thm_P2M_GlobalTheory_QSA_Split_det___06f0f763703a
import Theorems.hex_31.hex_a1.Thm_P2M_GlobalTheory_QSA_Split_nrm___377a7d7d72da
import Theorems.hex_a2.hex_2d.Thm_P2M_GlobalTheory_QSA_Split___cont_e75be4b418a4
import Theorems.hex_53.hex_ea.Thm_P2M_GlobalTheory_QSA_Split___sub_one_89873f29fd36
import Theorems.hex_da.hex_7f.Thm_GlobalTheory_T_quaternion_split_of_isotropic_norm
import Theorems.hex_0f.hex_53.Thm_GlobalTheory_T_strong_approximation_SL2_adeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open GlobalTheory.QSA.Split
namespace GlobalTheory.QSA
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (a b : F), a ≠ 0 → b ≠ 0 → (∃ x : ℍ[F, a, b], x ≠ 0 ∧ nrm x = 0) → ∀ (S₁ : Finset (InfinitePlace F)) (S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ε : AF F), IsPlacesIdem S₁ S₂ ε → (S₁.Nonempty ∨ S₂.Nonempty) → ∀ g : DA F a b, nrm g = 1 → g ∈ closure (H0 (a := a) (b := b) ε) := by
  intro F _ _ a b ha hb hiso S₁ S₂ ε hε hS g hg
  obtain ⟨φ, hφ⟩ := GlobalTheory.T.quaternion_split_of_isotropic_norm F a b ha hb hiso
  have hdet : (Φ φ g).det = 1 := by rw [det_Φ φ hφ, hg]
  have hcl := GlobalTheory.T.strong_approximation_SL2_adeles F S₁ S₂ ε hε hS (Φ φ g) hdet
  rw [← Ψ_Φ φ g]
  refine map_mem_closure (Ψ_cont φ) hcl ?_
  rintro _ ⟨γ, hγ, h, hh, hεh, rfl⟩
  refine ⟨φ.symm γ, ?_, Ψ φ h, ?_, ?_, ?_⟩
  · rw [← hφ, AlgEquiv.apply_symm_apply, hγ]
  · rw [nrm_Ψ φ hφ, hh]
  · rw [← Ψ_sub_one, ← Ψ_smul, hεh]
  · rw [Ψ_mul, Ψ_map]
end GlobalTheory.QSA
