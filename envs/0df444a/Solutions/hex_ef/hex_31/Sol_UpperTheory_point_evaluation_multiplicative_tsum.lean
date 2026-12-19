-- Prove2me | solution 1 for UpperTheory.point_evaluation_multiplicative_tsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:08:54.78195+00:00
-- url     : https://prove2.me/submissions/474617c1-6474-404a-b488-0ef3e11e9185

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_cd.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_RationalPointRetractionExistsCmDatum
import Definitions.hex_e4.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_CmDatumInfinitePlacesComplexSplit
import Definitions.hex_69.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_PointEvaluationMultiplicativeTsum
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_21.hex_34.Thm_UpperTheory_cmDatum_infinitePlaces_complex_split
import Theorems.hex_67.hex_a4.Thm_UpperTheory_rationalPoint_retraction_exists_cmDatum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open UpperTheory.V.Lit.Geo
open NumberField Matrix GlobalTheory.CuspRep
private theorem tsum_reindex {α M : Type} [AddCommGroup α] [AddCommMonoid M] [TopologicalSpace M]
    (S T : AddSubgroup α) (e : α ≃ α) (he : ∀ v, v ∈ S ↔ e v ∈ T) (f f' : α → M) (hf : ∀ v, f v = f' (e v)) :
    ∑' v : S, f v.1 = ∑' v : T, f' v.1 := by
  rw [← (e.subtypeEquiv he : S ≃ T).tsum_eq (fun v : T => f' v.1)]
  exact tsum_congr fun v => hf v.1
section
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
private theorem ptF_mul (g k : GA E a) (v : Fin a → E) :
    ptF (g * k) v = ptF g v ᵥ* (GeneralLinearGroup.map (pFin E) k).val := by
  show vFin v ᵥ* (GeneralLinearGroup.map (pFin E) (g * k)).val = (vFin v ᵥ* (GeneralLinearGroup.map (pFin E) g).val) ᵥ* _
  rw [map_mul, Units.val_mul, Matrix.vecMul_vecMul]
variable [IsTotallyComplex E]
private theorem pt_mul (g k : GA E a) (v : Fin a → E) :
    pt (g * k) v = pt g v ᵥ* (GeneralLinearGroup.map (pInf E) k).val := by
  show vInf v ᵥ* (GeneralLinearGroup.map (pInf E) (g * k)).val = (vInf v ᵥ* (GeneralLinearGroup.map (pInf E) g).val) ᵥ* _
  rw [map_mul, Units.val_mul, Matrix.vecMul_vecMul]
end
end

set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField Matrix GlobalTheory.CuspRep
namespace UpperTheory
theorem _root_.solution :
    SumInv := by
  intro E _ _ _ a ha L M _ _ F
  obtain ⟨h1, h2, h3, h4⟩ := UpperTheory.rationalPoint_retraction_exists_cmDatum E a ha
  have h5 := UpperTheory.cmDatum_infinitePlaces_complex_split E a ha
  refine ⟨fun γ t g => ?_, fun g h => ?_, fun U hU hL u hu g => ?_⟩
  · refine tsum_reindex _ _ (mulEquivRow γ) (fun v => ?_) (fun v => F (pt (rt _) v)) (fun v => F (pt (rt g) v))
      (fun v => ?_)
    · show ptF _ v ∈ L ↔ ptF g (v ᵥ* γ.val) ∈ L
      rw [← (h2 _).2.2, h1, (h3 γ (rt g) v).1, (h2 g).2.2]
    · show F (pt (rt _) v) = F (pt (rt g) (v ᵥ* γ.val))
      rw [h1, (h3 γ (rt g) v).2]
  · refine tsum_reindex _ _ (Equiv.refl _) (fun v => ?_) (fun v => F (pt (rt _) v))
      (fun v => F (sc h.val • (pt (rt g) v ᵥ* h.val))) (fun v => ?_)
    · show ptF _ v ∈ L ↔ ptF g v ∈ L
      rw [ptF_mul, pFin_infGL, Units.val_one, Matrix.vecMul_one]
    · show F (pt (rt _) v) = F (sc h.val • (pt (rt g) v ᵥ* h.val))
      rw [h5]
  · refine tsum_reindex _ _ (Equiv.refl _) (fun v => ?_) (fun v => F (pt (rt _) v)) (fun v => F (pt (rt g) v))
      (fun v => ?_)
    · show ptF _ v ∈ L ↔ ptF g v ∈ L
      rw [ptF_mul, pFin_finGL]
      refine ⟨fun hv => ?_, hL u hu _⟩
      have h6 := hL u⁻¹ (U.inv_mem hu) _ hv
      rwa [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one] at h6
    · show F (pt (rt _) v) = F (pt (rt g) v)
      rw [h4 U hU u hu, pt_mul, pInf_finGL, Units.val_one, Matrix.vecMul_one]
end UpperTheory
