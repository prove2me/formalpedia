-- Prove2me | solution 1 for GlobalTheory.HermAnisConstTerm.exists_central_shift_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:54.460131+00:00
-- url     : https://prove2.me/submissions/71037146-ab90-4920-9c9d-176f23d60074

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergMatrixPreservesForm
import Definitions.hex_1e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralUnipotentTranslate
import Definitions.hex_aa.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTransvectionUnitary
import Theorems.hex_35.hex_b7.Thm_GlobalTheory_HermAnisConstTerm_mat_cz
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_2e.hex_eb.Thm_GlobalTheory_UnipMass_CentralShift_hA_mat
import Theorems.hex_1c.hex_97.Thm_GlobalTheory_UnipMass_CentralShift_unip_fix
import Theorems.hex_2f.hex_59.Thm_GlobalTheory_UnipMass_ProdFormula_hA_smul_left
import Theorems.hex_44.hex_65.Thm_GlobalTheory_UnipMass_ProdFormula_hA_sub_left
import Theorems.hex_e3.hex_85.Thm_GlobalTheory_UnipMass_Unitary_hA_smul_left
import Theorems.hex_de.hex_ac.Thm_GlobalTheory_UnipMass_Unitary_hA_sub_left
import Theorems.hex_89.hex_7a.Thm_GlobalTheory_UnipMass_hA_incV
import Theorems.hex_60.hex_2c.Thm_P2M_GlobalTheory_UnipMass_CentralShift_mat_inv_mul__a2519c20b738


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
noncomputable section
open GlobalTheory GlobalTheory.HermAnisConstTerm
open GlobalTheory.UnipMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.HermAnisConstTerm
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) {X : Spc F E n} (hJ : ∀ i j, σ (X.J j i) = X.J i j)
    {d₂ : ℕ} (H : Plane E n d₂) (hxx : form σ X.J H.x H.x = 0) (hxy : form σ X.J H.x H.y = 1)
    (c : AE F E) (hc : cA σ c = -c) :
    ∃ z : UA σ X.J, z ∈ unip σ X H ∧ (∀ u ∈ unip σ X H, z * u = u * z) ∧
      mat z⁻¹ *ᵥ incV F H.y = incV F H.y - c • incV F H.x := by
  have hxxA : hA σ X.J (incV F H.x) (incV F H.x) = 0 := by rw [hA_incV, hxx, map_zero]
  have hc' : cA σ (-c) = -(-c) := by rw [map_neg, hc]
  set z := cz hσ hJ (incV F H.x) hxxA (-c) hc' with hz
  have hmz : ∀ v, mat z *ᵥ v = v - (hA σ X.J v (incV F H.x) * -c) • incV F H.x := fun v => by
    rw [hz, mat_cz, unipotent_transvection_mulVec]
  have hzU : z ∈ unip σ X H := by
    refine Subgroup.subset_closure ⟨?_, fun w' => ⟨-(hA σ X.J (incM F H.ι *ᵥ w') (incV F H.x) * -c), ?_⟩⟩
    · rw [hmz, hxxA, zero_mul, zero_smul, sub_zero]
    · rw [hmz, sub_eq_add_neg, neg_smul]
  refine ⟨z, hzU, fun u hu => ?_, ?_⟩
  · apply Subtype.ext
    apply Units.ext
    show mat z * mat u = mat u * mat z
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmz, hmz, Matrix.mulVec_sub, Matrix.mulVec_smul,
      CentralShift.unip_fix u hu]
    have e : hA σ X.J (mat u *ᵥ Pi.single i 1) (incV F H.x) = hA σ X.J (Pi.single i 1) (incV F H.x) :=
      calc hA σ X.J (mat u *ᵥ Pi.single i 1) (incV F H.x)
          = hA σ X.J (mat u *ᵥ Pi.single i 1) (mat u *ᵥ incV F H.x) := by rw [CentralShift.unip_fix u hu]
        _ = _ := CentralShift.hA_mat σ u _ _
    rw [e]
  · have hxy' : hA σ X.J (incV F H.x) (incV F H.y) = 1 := by rw [hA_incV, hxy, map_one]
    have hyx : hA σ X.J (incV F H.y) (incV F H.x) = 1 := by
      rw [hA_swap_herm σ hσ X.J hJ, hxy', map_one]
    have hs : hA σ X.J (incV F H.y - c • incV F H.x) (incV F H.x) = 1 := by
      rw [Unitary.hA_sub_left, Unitary.hA_smul_left, hxxA, mul_zero, sub_zero, hyx]
    have hzy : mat z *ᵥ (incV F H.y - c • incV F H.x) = incV F H.y := by
      rw [hmz, hs, one_mul, neg_smul, sub_neg_eq_add, sub_add_cancel]
    calc mat z⁻¹ *ᵥ incV F H.y
        = mat z⁻¹ *ᵥ (mat z *ᵥ (incV F H.y - c • incV F H.x)) := by rw [hzy]
      _ = incV F H.y - c • incV F H.x := by
        rw [Matrix.mulVec_mulVec, CentralShift.mat_inv_mul', Matrix.one_mulVec]
end GlobalTheory.HermAnisConstTerm
