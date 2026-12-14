-- Prove2me | solution 1 for GlobalTheory.KeyVals.ring_of_isAffineOpen
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:24:20.80473+00:00
-- url     : https://prove2.me/submissions/1796f5b0-d86c-4e5d-beed-b18028128af0

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_2c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapGermFromSpec
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_37.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenRingNormalCharZeroFiniteTypeOverInt
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.KeyVals

theorem solution : ∀ (S : Scheme.{0}) [IsIntegral S] (s : S ⟶ Sp ℤ) (W : S.Opens), IsAffineOpen W → (W : Set S).Nonempty →
    Geo.Tor.IsNormalScheme S → LocallyOfFiniteType s → CharZero Γ(S, ⊤) →
    IsIntegrallyClosed Γ(S, W) ∧ CharZero Γ(S, W) ∧ Algebra.FiniteType ℤ Γ(S, W) := by
  intro S _ s W hW hne hN hft hC
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty W := ⟨⟨x0, hx0⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · refine IsIntegrallyClosed.of_localization_maximal (fun p _ hpm => ?_)
    let y : PrimeSpectrum Γ(S, W) := ⟨p, hpm.isPrime⟩
    have hy : hW.fromSpec y ∈ W := by
      have h0 : hW.fromSpec y ∈ Set.range hW.fromSpec := ⟨y, rfl⟩
      rwa [AlgebraicGeometry.IsAffineOpen.range_fromSpec] at h0
    letI := TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨hW.fromSpec y, hy⟩
    have hloc : IsLocalization p.primeCompl (S.presheaf.stalk (hW.fromSpec y)) :=
      hW.isLocalization_stalk' y hy
    have hic : IsIntegrallyClosed (S.presheaf.stalk (hW.fromSpec y)) := (hN (hW.fromSpec y)).2
    exact IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv p.primeCompl
      (S.presheaf.stalk (hW.fromSpec y)) (Localization.AtPrime p)).toRingEquiv
  · have := hC
    have hinj := AlgebraicGeometry.map_injective_of_isIntegral (X := S) (homOfLE (le_top : W ≤ ⊤))
    exact charZero_of_injective_ringHom (f := (S.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom) hinj
  · have hP := AlgebraicGeometry.HasRingHomProperty.appLE @AlgebraicGeometry.LocallyOfFiniteType s hft
      ⟨⊤, AlgebraicGeometry.isAffineOpen_top _⟩ ⟨W, hW⟩ (by first | simp | exact fun x _ => trivial)
    have hiso : RingHom.FiniteType
        (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv.hom :=
      RingHom.FiniteType.of_surjective _
        (CategoryTheory.ConcreteCategory.bijective_of_isIso
          (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv).2
    have hcomp := hP.comp hiso
    have key : ∀ f : ℤ →+* Γ(S, W), f.FiniteType → (algebraMap ℤ Γ(S, W)).FiniteType := by
      intro f hf
      rwa [RingHom.ext_int f (algebraMap ℤ Γ(S, W))] at hf
    exact RingHom.finiteType_algebraMap.mp (key _ hcomp)
