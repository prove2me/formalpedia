-- Prove2me | solution 1 for P2M_GlobalTheory_FieldTransportInd_prod__transport_7eeca86106d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:09:19.945743+00:00
-- url     : https://prove2.me/submissions/6c0a5c3b-9797-45b9-b72f-85e7c6ddf848

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_87.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRingEquivLocalFieldPreservesValuation
import Definitions.hex_c0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubquotientTransport
import Theorems.hex_ad.hex_cf.Thm_GlobalTheory_FieldTransportInd_parInd_transport
import Theorems.hex_58.hex_07.Thm_GlobalTheory_FieldTransportInd_detRep_glMap
import Theorems.hex_67.hex_6c.Thm_GlobalTheory_FieldTransportInd_transported_char
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.FieldTransportInd
open GlobalTheory.PRep
open GlobalTheory.SmGL
open scoped TensorProduct
variable {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
namespace GlobalTheory.FieldTransportInd
theorem _root_.solution (ψ : K ≃+* L) (hψ : Continuous ψ) (x x' : ℕ) (χ₁ χ₂ : Kˣ →* ℂˣ) (s₁ s₂ : ℂ) :
    ∃ T : (prod₂ (detRep (Fin x) (χ₁ * absPow K s₁)) (detRep (Fin x') (χ₂ * absPow K s₂))).IntertwiningMap
      ((prod₂ (detRep (Fin x) (χ₁.comp (Units.map ψ.symm.toRingHom.toMonoidHom) * absPow L s₁))
        (detRep (Fin x') (χ₂.comp (Units.map ψ.symm.toRingHom.toMonoidHom) * absPow L s₂))).comp
          (GlobalTheory.LFun.SplitTie.glEquiv (x + x') ψ).toMonoidHom), Function.Injective T := by
  refine parInd_transport ψ hψ _ _ _ fun g => ?_
  refine TensorProduct.ext' fun u w => ?_
  change extTensor _ _ (levMap ψ g false, levMap ψ g true) (u ⊗ₜ w) =
    extTensor _ _ (g false, g true) (u ⊗ₜ w)
  rw [extTensor_tmul, extTensor_tmul]
  change detRep (Fin x) _ (glMap ψ _ (g false)) u ⊗ₜ detRep (Fin x') _ (glMap ψ _ (g true)) w = _
  rw [detRep_glMap ψ _ _ (transported_char ψ hψ χ₁ s₁), detRep_glMap ψ _ _ (transported_char ψ hψ χ₂ s₂)]
end GlobalTheory.FieldTransportInd
