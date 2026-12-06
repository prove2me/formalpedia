-- Prove2me | solution 1 for GlobalTheory.ThK.RealLineGrowthDerivative.isRealLine_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:53:28.531589+00:00
-- url     : https://prove2.me/submissions/bf757e92-4c2c-4f23-b92b-7eff82af05fe

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtFoldrLineDer
import Theorems.hex_66.hex_ee.Thm_GlobalTheory_ThK_RealLineGrowthDerivative_hr_smul_eq
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RealLineGrowthDerivative
open GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
namespace GlobalTheory.ThK.RealLineGrowthDerivative
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (J : Matrix (Fin n) (Fin n) E) {c₀ c₁ : E} (h₀ : c₀ ≠ 0) (h₁ : c₁ ≠ 0)
    {γ : ℝ → GAd σ (c₀ • J.map σ)} (hγ : IsRealLine σ (c₀ • J.map σ) γ) :
    IsRealLine σ (c₁ • J.map σ) (fun t => toGAd hσ J h₁ ((toGAd hσ J h₀).symm (γ t))) := by
  obtain ⟨w, τ, Z, hZ, hy⟩ := hγ
  have hmap : ∀ c : E, (c • J.map σ).map τ.1 = τ.1 c • (J.map σ).map τ.1 := fun c =>
    Matrix.ext fun i j => map_mul τ.1 c _
  have hZ' : Zᴴ * (J.map σ).map τ.1 + (J.map σ).map τ.1 * Z = 0 := by
    rw [hmap, Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at hZ
    exact (smul_eq_zero.1 hZ).resolve_left ((map_ne_zero τ.1).2 h₀)
  refine ⟨w, τ, Z, by rw [hmap, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hZ', smul_zero], fun t => ?_⟩
  obtain ⟨y, e1, e2⟩ := hy t
  refine ⟨⟨y.1, (SetLike.ext_iff.1 (hr_smul_eq _ (J.map σ) h₀ h₁) y.1).1 y.2⟩, ?_, e2⟩
  apply Subtype.ext
  show ((toGAd hσ J h₀).symm (γ t)).1 = _
  rw [e1]
  rfl
end GlobalTheory.ThK.RealLineGrowthDerivative
