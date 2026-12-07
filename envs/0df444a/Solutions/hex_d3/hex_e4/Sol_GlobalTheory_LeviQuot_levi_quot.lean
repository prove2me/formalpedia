-- Prove2me | solution 1 for GlobalTheory.LeviQuot.levi_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:49.79729+00:00
-- url     : https://prove2.me/submissions/9ce473e4-7560-4034-988e-bad38fd5d90b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_42.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleStabilizer
import Theorems.hex_f3.hex_6a.Thm_GlobalTheory_LeviQuot_cvec_vecMul
import Theorems.hex_ea.hex_08.Thm_GlobalTheory_LeviQuot_vecMul_J_map
import Theorems.hex_43.hex_ca.Thm_GlobalTheory_LeviQuot_coef_mul
import Theorems.hex_74.hex_6a.Thm_GlobalTheory_LeviQuot_proj
import Theorems.hex_a7.hex_41.Thm_GlobalTheory_LeviQuot_incM_mul
import Theorems.hex_a9.hex_4f.Thm_GlobalTheory_LeviQuot_incM_one
import Theorems.hex_dd.hex_e9.Thm_GlobalTheory_LeviQuot_decomp
import Theorems.hex_10.hex_6c.Thm_GlobalTheory_LeviQuot_unitary
import Theorems.hex_65.hex_92.Thm_GlobalTheory_LeviQuot_isUnit_det_of_hasSig
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_Mem_Chr_IsDelta_unitary
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ea.hex_7c.Thm_GlobalTheory_Published_JacquetShalikaRigidity_unitary
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d5.hex_6c.Thm_GlobalTheory_TriangleColumns_decomp
import Theorems.hex_74.hex_6e.Thm_GlobalTheory_TriangleRows_decomp
import Theorems.hex_a1.hex_50.Thm_GlobalTheory_WeilM_IsQuad_invol
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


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
noncomputable section
open GlobalTheory GlobalTheory.LeviQuot
open Matrix
namespace GlobalTheory.LeviQuot
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a'))
    (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    CfgA B G G₁ H H' → IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (v : Pl F) (k : UA σ G.V.J), k ∈ UAt σ G.V (evFin F v) → ∀ l : (AE F E)ˣ,
      mat k *ᵥ incV F H.x = (l : AE F E) • incV F H.x → ∃ g₁ ∈ UAt σ G₁.V (evFin F v), (∀ z : Fin b → AE F E, ∃ a : AE F E, mat k *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ (mat g₁ *ᵥ z) + a • incV F H.x) := by
  intro F E _ _ _ _ _ σ B b a' G G₁ H H' X om om' om₁ om₁' hA hT hT₁ v k hk l hl
  have hH := hA.hH
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have invol : ∀ e, σ (σ e) = e := by
    intro e
    apply (B.emb w).1.injective
    rw [hT.base.cm.2.2.2, hT.base.cm.2.2.2, star_star]
  have herm := hT.geo.hV.herm
  have hJ₁ : IsUnit G₁.V.J.det := by
    have h := isUnit_det_of_hasSig (hT₁.geo.hV.sig w)
    have h' : (B.emb w).1 G₁.V.J.det ≠ 0 := by
      rw [RingHom.map_det]; exact h.ne_zero
    exact Ne.isUnit (fun h0 => h' (by rw [h0, map_zero]))
  have hcx := cvec_vecMul σ (fun u => (hH.orth u).1)
  have hxJ := vecMul_J_map σ invol herm (fun u => (hH.orth u).1)
  have hP := proj σ invol herm hH.rank hH.xx hH.yy hH.xy hH.orth hH.gram hJ₁
  have hU : (mat k)ᵀ * incM F G.V.J * (mat k).map (cA σ) = incM F G.V.J := k.2
  have hSι := coef_mul σ hH.gram hJ₁
  have hun := unitary σ _ hP hcx hxJ hH.xx hH.gram hU hl
  have hdet : IsUnit (incM F (coef σ G.V.J H.ι G₁.V.J) * mat k * incM F H.ι).det := by
    have h := congrArg Matrix.det hun
    rw [det_mul, det_mul, det_transpose] at h
    have hJA : IsUnit (incM F G₁.V.J).det := by
      have := hJ₁.map (inclR (AF F) : E →+* AE F E)
      rwa [RingHom.map_det] at this
    refine isUnit_iff_exists_inv.2 ⟨((incM F (coef σ G.V.J H.ι G₁.V.J) * mat k * incM F H.ι).map (cA σ)).det,
      hJA.mul_left_cancel ?_⟩
    linear_combination h
  refine ⟨⟨⟨incM F (coef σ G.V.J H.ι G₁.V.J) * mat k * incM F H.ι,
    (incM F (coef σ G.V.J H.ι G₁.V.J) * mat k * incM F H.ι)⁻¹, Matrix.mul_nonsing_inv _ hdet,
    Matrix.nonsing_inv_mul _ hdet⟩, hun⟩, ?_, fun z => ⟨_, decomp σ _ hP hcx hU hl z⟩⟩
  show At (evFin F v) (incM F (coef σ G.V.J H.ι G₁.V.J) * mat k * incM F H.ι - 1)
  intro u hu
  have hk' : u • (mat k - 1) = 0 := hk u hu
  have e : incM F (coef σ G.V.J H.ι G₁.V.J) * mat k * incM F H.ι - 1 =
      incM F (coef σ G.V.J H.ι G₁.V.J) * (mat k - 1) * incM F H.ι := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← incM_mul, hSι, incM_one]
  rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, hk', Matrix.mul_zero, Matrix.zero_mul]
end GlobalTheory.LeviQuot
