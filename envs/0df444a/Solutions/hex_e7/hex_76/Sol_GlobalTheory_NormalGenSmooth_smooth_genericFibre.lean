-- Prove2me | solution 1 for GlobalTheory.NormalGenSmooth.smooth_genericFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:11:23.011908+00:00
-- url     : https://prove2.me/submissions/57a322b3-843c-47ec-ac66-2a2748dea917

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Definitions.hex_ad.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalCurveSmoothNearPoint
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_NormalGenSmooth_isRegularLocalRing_of_isIntegrallyClosed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_0e.hex_d5.Thm_GlobalTheory_CommonModel_isProper_of_isProjOver
import Theorems.hex_0c.hex_60.Thm_GlobalTheory_GenSpread_isIso_stalkMap_of_flat
import Theorems.hex_dd.hex_5a.Thm_GlobalTheory_IsArithVar_charZero_base
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_27.hex_98.Thm_GlobalTheory_RegGenSmooth_ringKrullDim_chart
import Theorems.hex_68.hex_87.Thm_GlobalTheory_RegGenSmooth_smooth_of_regular
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_3a.hex_3a.Thm_GlobalTheory_exists_affine_chart_of_isPullback
import Theorems.hex_90.hex_25.Thm_GlobalTheory_height_add_ringKrullDim_quotient_of_finiteType
import Theorems.hex_ab.hex_fa.Thm_GlobalTheory_smoothOfRelativeDimension_genericFibre_of_affine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open scoped TensorProduct
open GlobalTheory GlobalTheory.NormalGenSmooth
open GlobalTheory.RegGenSmooth
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
namespace GlobalTheory.NormalGenSmooth
theorem _root_.solution (h : IsArithVar p 1) (hn : Geo.Tor.IsNormalScheme X) :
    SmoothOfRelativeDimension 1 (pullback.snd p (spMap (algebraMap k (FractionRing k)))) := by
  have := h.isDomain
  have := h.charZero_base
  have H := IsPullback.of_hasPullback p (spMap (algebraMap k (FractionRing k)))
  refine smoothOfRelativeDimension_genericFibre_of_affine k X p 1 fun A _ _ i _ hi => ?_
  have : IsProper p := CommonModel.isProper_of_isProjOver h.isProjOver
  have hft : LocallyOfFiniteType (spMap (algebraMap k A)) := by rw [← hi]; infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hft
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp hft
  refine smooth_of_regular _ _ 1 fun m hm => ?_
  have hdim : ringKrullDim (Localization.AtPrime m) = (1 : ℕ) := by
    have : Nontrivial (FractionRing k ⊗[k] A) := Ideal.Quotient.nontrivial_iff.2 hm.ne_top |>
      fun _ => (Ideal.Quotient.mk m).domain_nontrivial
    have : Nontrivial A := by
      by_contra hA
      rw [not_nontrivial_iff_subsingleton] at hA
      exact false_of_nontrivial_of_subsingleton (FractionRing k ⊗[k] A)
    obtain ⟨_, hd⟩ := ringKrullDim_chart h H i hi
    have e := height_add_ringKrullDim_quotient_of_finiteType (FractionRing k) m
    rw [hd, ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm),
      add_zero] at e
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m), e]
  refine ⟨?_, hdim⟩
  obtain ⟨i₀, _, -⟩ := exists_affine_chart_of_isPullback H i hi
  have : Flat (spMap (algebraMap k (FractionRing k))) :=
    flat_specMap_localization (nonZeroDivisors k) _
  have : IsPreimmersion (spMap (algebraMap k (FractionRing k))) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors k)
  let y : Spec (.of (FractionRing k ⊗[k] A)) := (⟨m, inferInstance⟩ : PrimeSpectrum _)
  have := GenSpread.isIso_stalkMap_of_flat
    (pullback.fst p (spMap (algebraMap k (FractionRing k)))) (i₀ y)
  let e : X.presheaf.stalk (pullback.fst p (spMap (algebraMap k (FractionRing k))) (i₀ y)) ≃+*
      Localization.AtPrime m :=
    (asIso ((pullback.fst p (spMap (algebraMap k (FractionRing k)))).stalkMap (i₀ y)) ≪≫
      asIso (i₀.stalkMap y) ≪≫ Spec.stalkIso (.of _) y).commRingCatIsoToRingEquiv
  obtain ⟨h₁, h₂⟩ := hn (pullback.fst p (spMap (algebraMap k (FractionRing k))) (i₀ y))
  have : IsDomain (Localization.AtPrime m) := e.symm.toMulEquiv.isDomain _
  have : IsIntegrallyClosed (Localization.AtPrime m) := IsIntegrallyClosed.of_equiv e
  have : IsNoetherianRing (FractionRing k ⊗[k] A) := Algebra.FiniteType.isNoetherianRing (FractionRing k) _
  have : IsNoetherianRing (Localization.AtPrime m) := IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
  exact isRegularLocalRing_of_isIntegrallyClosed _ (by rw [hdim]; norm_num)
end GlobalTheory.NormalGenSmooth
