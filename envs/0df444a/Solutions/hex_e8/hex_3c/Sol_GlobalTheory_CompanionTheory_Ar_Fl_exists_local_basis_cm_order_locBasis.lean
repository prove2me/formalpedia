-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order.locBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:00:05.278738+00:00
-- url     : https://prove2.me/submissions/f55d2a9f-79bb-498a-a892-ccbe2fde00db

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_1e.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DOkBasis
import Theorems.hex_48.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Fl_exists_local_basis_cm_order_primeTo_le
import Theorems.hex_92.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Fl_exists_local_basis_cm_order_finite_primes
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_fe.hex_17.Thm_GlobalTheory_IsSymplecticFamily_linearIndependent
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
variable (R : Type) [CommRing R] [IsDomain R] [CharZero R] (ℓ : ℕ) (hℓ : ℓ.Prime)
include hℓ
namespace GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
theorem _root_.solution [IsDedekindDomain R] [Module.Finite ℤ R] {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.IsTorsionFree R M] : ∃ (g : ℕ) (b : Fin g → M), IsLocBasis R ℓ b := by
  classical
  haveI : IsDomain (Localization (primeTo R ℓ hℓ)) := IsLocalization.isDomain_localization (primeTo_le R ℓ hℓ)
  haveI : IsDedekindDomain (Localization (primeTo R ℓ hℓ)) := IsLocalization.isDedekindDomain R (primeTo_le R ℓ hℓ) _
  haveI : IsPrincipalIdealRing (Localization (primeTo R ℓ hℓ)) := IsPrincipalIdealRing.of_finite_primes (finite_primes R ℓ hℓ)
  haveI : Module.Finite (Localization (primeTo R ℓ hℓ)) (LocalizedModule (primeTo R ℓ hℓ) M) :=
    Module.Finite.of_isLocalizedModule (primeTo R ℓ hℓ) (LocalizedModule.mkLinearMap (primeTo R ℓ hℓ) M)
  haveI : Module.Free (Localization (primeTo R ℓ hℓ)) (LocalizedModule (primeTo R ℓ hℓ) M) := Module.free_of_finite_type_torsion_free'
  have hinj : Function.Injective (algebraMap R (Localization (primeTo R ℓ hℓ))) :=
    IsLocalization.injective _ (primeTo_le R ℓ hℓ)
  haveI : FaithfulSMul R (Localization (primeTo R ℓ hℓ)) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  set f := LocalizedModule.mkLinearMap (primeTo R ℓ hℓ) M with hf
  set v := Module.finBasis (Localization (primeTo R ℓ hℓ)) (LocalizedModule (primeTo R ℓ hℓ) M) with hv
  choose q hq using fun i => IsLocalizedModule.mk'_surjective (primeTo R ℓ hℓ) f (v i)
  have hu : ∀ i, IsUnit (algebraMap R (Localization (primeTo R ℓ hℓ)) ((q i).2 : R)) :=
    fun i => IsLocalization.map_units _ (q i).2
  have hfb : ∀ i, f (q i).1 = (hu i).unit • v i := by
    intro i
    rw [Units.smul_def, IsUnit.unit_spec, algebraMap_smul, ← hq i]
    exact (IsLocalizedModule.mk'_cancel' f _ _).symm
  have hfb' : ⇑f ∘ (fun i => (q i).1) = (fun i => (hu i).unit) • ⇑v := by
    funext i
    exact hfb i
  have hliL : LinearIndependent (Localization (primeTo R ℓ hℓ)) (⇑f ∘ fun i => (q i).1) := by
    rw [hfb']
    exact v.linearIndependent.units_smul _
  have hliR : LinearIndependent R (fun i => (q i).1) :=
    LinearIndependent.of_comp f (hliL.restrict_scalars' R)
  have hspan : Submodule.span (Localization (primeTo R ℓ hℓ)) (Set.range (⇑f ∘ fun i => (q i).1)) = ⊤ := by
    rw [eq_top_iff, ← v.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : v i = (hu i).unit⁻¹ • f (q i).1 := by
      rw [hfb i, inv_smul_smul]
    rw [h1]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hpt : ∀ y : M, ∃ t : primeTo R ℓ hℓ, (t : R) • y ∈ Submodule.span R (Set.range fun i => (q i).1) := by
    intro y
    have hy : f y ∈ Submodule.localized' (Localization (primeTo R ℓ hℓ)) (primeTo R ℓ hℓ) f
        (Submodule.span R (Set.range fun i => (q i).1)) := by
      rw [Submodule.localized'_span, ← Set.range_comp, hspan]
      trivial
    obtain ⟨m0, hm0, s0, hs0⟩ := (Submodule.mem_localized' _ _ f _ _).mp hy
    rw [IsLocalizedModule.mk'_eq_iff] at hs0
    have h2 : f m0 = f (s0 • y) := by
      rw [hs0, Submonoid.smul_def, Submonoid.smul_def, map_smul]
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := primeTo R ℓ hℓ) h2
    refine ⟨c * s0, ?_⟩
    rw [Submonoid.coe_mul, mul_smul, ← Submonoid.smul_def, ← Submonoid.smul_def, ← hc, Submonoid.smul_def]
    exact Submodule.smul_mem _ _ hm0
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  choose t ht using fun j => hpt (g j)
  choose nn hnn hnn' using fun j => (t j).2
  refine ⟨_, fun i => (q i).1, hliR, ∏ j, nn j, ?_, ?_⟩
  · intro h
    obtain ⟨j, -, hj⟩ := (Prime.dvd_finset_prod_iff hℓ.prime _).mp h
    exact hnn j hj
  · intro y
    have hy : y ∈ Submodule.span R (Set.range g) := by
      rw [hg]
      trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul R (nn j), ← hnn' j]
      exact Submodule.smul_of_tower_mem _ _ (ht j)
    | zero => simp
    | add x z _ _ hx hz =>
      rw [smul_add]
      exact add_mem hx hz
    | smul r x _ hx =>
      rw [smul_comm]
      exact Submodule.smul_mem _ _ hx
end GlobalTheory.CompanionTheory.Ar.Fl.exists_local_basis_cm_order
