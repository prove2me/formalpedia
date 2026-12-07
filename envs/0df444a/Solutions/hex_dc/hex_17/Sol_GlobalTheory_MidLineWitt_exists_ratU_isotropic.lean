-- Prove2me | solution 1 for GlobalTheory.MidLineWitt.exists_ratU_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:18:23.620952+00:00
-- url     : https://prove2.me/submissions/e3e0e308-044f-490a-99fe-4eb22c7ae234

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVector
import Definitions.hex_0d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryLeviLift
import Definitions.hex_d8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPoints
import Definitions.hex_76.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizer
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
import Definitions.hex_3d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatUOfForm
import Definitions.hex_57.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsotropicVectorsTransitive
import Theorems.hex_11.hex_e1.Thm_GlobalTheory_MidLineWitt_exists_eichler
import Theorems.hex_41.hex_9b.Thm_GlobalTheory_MidLineWitt_exists_partner
import Theorems.hex_b0.hex_e5.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_left
import Theorems.hex_23.hex_ac.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_right
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_97.hex_cf.Thm_GlobalTheory_LeviUnique_form_smul_left
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_e4.hex_07.Thm_GlobalTheory_MidLineParam_exists_ratU_of_form
import Theorems.hex_a4.hex_e5.Thm_GlobalTheory_MidLineParam_incM_mulVec
import Theorems.hex_6c.hex_a7.Thm_GlobalTheory_PlaneLevi_form_smul_left
import Theorems.hex_58.hex_dd.Thm_GlobalTheory_PlaneLevi_form_smul_right
import Theorems.hex_7d.hex_64.Thm_GlobalTheory_SgSpan_form_smul_left
import Theorems.hex_04.hex_27.Thm_GlobalTheory_SgSpan_form_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.MidLineWitt
open GlobalTheory.PlaneLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.MidLineWitt
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (x y z : Fin n → E), (∀ e, σ (σ e) = e) → (∀ i j, σ (J j i) = -J i j) → J.det ≠ 0 →
    form σ J x x = 0 → form σ J y y = 0 → form σ J x y = 1 → z ≠ 0 → form σ J z z = 0 →
    ∃ g ∈ ratU σ J, ∃ μ : E, μ ≠ 0 ∧ mat g *ᵥ incV F z = incV F (μ • x) := by
  intro F E _ _ _ _ _ σ n J x y z hσ hJ hd hxx hyy hxy hz hzz
  obtain ⟨q, hqq, hqz, hqx⟩ := exists_partner hσ hJ hd hxx hyy hxy hz hzz
  have hne : ∀ a : E, a ≠ 0 → σ a ≠ 0 := fun a ha h => ha (by rw [← hσ a, h, map_zero])
  have hiso : ∀ (c : E) (w : Fin n → E), form σ J w w = 0 → form σ J (c • w) (c • w) = 0 := fun c w hw => by
    rw [form_smul_left, form_smul_right, hw, mul_zero, mul_zero]
  have hone : ∀ w : Fin n → E, form σ J q w ≠ 0 → form σ J q ((σ (form σ J q w))⁻¹ • w) = 1 := fun w hw => by
    rw [form_smul_right, map_inv₀, hσ, inv_mul_cancel₀ hw]
  obtain ⟨U, hU, hUz⟩ := exists_eichler hσ hJ hqq (hiso _ _ hzz) (hiso _ _ hxx) (hone z hqz) (hone x hqx)
  obtain ⟨g, hg, hm⟩ := GlobalTheory.MidLineParam.exists_ratU_of_form (F := F) (σ := σ) hd U hU
  refine ⟨g, hg, σ (form σ J q z) * (σ (form σ J q x))⁻¹, mul_ne_zero (hne _ hqz) (inv_ne_zero (hne _ hqx)), ?_⟩
  rw [hm, GlobalTheory.MidLineParam.incM_mulVec, mul_smul, ← hUz, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ (hne _ hqz), one_smul]
end GlobalTheory.MidLineWitt
