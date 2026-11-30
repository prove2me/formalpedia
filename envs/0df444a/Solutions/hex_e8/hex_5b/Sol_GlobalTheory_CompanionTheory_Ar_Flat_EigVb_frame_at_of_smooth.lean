-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.EigVb.frame_at_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:44:14.434408+00:00
-- url     : https://prove2.me/submissions/f4e5718c-2566-465e-a19a-14e09c98bed4

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_54.hex_ac.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfB
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_da.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_genMap_fromSpecStalk
import Theorems.hex_05.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_isCoord
import Theorems.hex_fb.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_lat_coord
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_spec_cancel
import Theorems.hex_a7.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_unit_base
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.EigVb
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {V : Type} [AddCommGroup V] [Module Ω V]
namespace GlobalTheory.CompanionTheory.Ar.Flat.EigVb
theorem _root_.solution [IsCommMonObj G] (hs : Smooth G.hom) (M : LieModel G ξ V) (p : Cpt ξ) :
    ∃ U : X.Opens, p.1 ∈ U ∧ ∃ (g : ℕ) (Bs : Module.Basis (Fin g) Ω V), ∀ q : Cpt ξ, q.1 ∈ U →
      M.lat q = Submodule.span (regAt ξ q) (Set.range Bs) := by
  open LieVB in
  let s : X ⟶ G.left := (1 : Over.mk (𝟙 X) ⟶ G).left
  have hs1 : ∀ {T : Type} [CommRing T] (x : Spec (CommRingCat.of T) ⟶ X),
      (1 : Over.mk x ⟶ G).left = x ≫ s := by
    intro T _ x
    have := MonObj.comp_one (M := G) (Over.homMk x (by simp) : Over.mk x ⟶ Over.mk (𝟙 X))
    exact (congrArg (fun k : Over.mk x ⟶ G => k.left) this).symm
  obtain ⟨U, hU, W, hW, hx, e, hsm⟩ := Smooth.exists_isStandardSmooth G.hom (s p.1)
  letI : Algebra Γ(X, U) Γ(G.left, W) := (G.hom.appLE U W e).hom.toAlgebra
  haveI : Algebra.IsStandardSmooth Γ(X, U) Γ(G.left, W) := hsm
  haveI : Nonempty W := ⟨⟨s p.1, hx⟩⟩
  haveI : Nontrivial Γ(G.left, W) := inferInstance
  let c := Module.finBasis Γ(G.left, W) Ω[Γ(G.left, W)⁄Γ(X, U)]
  obtain ⟨d, w, hd⟩ := exists_isCoord c
  have hc : IsChart (A := Γ(X, U)) (B := Γ(G.left, W)) hW.fromSpec hU.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec G.hom hU hW e).symm
  have hpt : ∀ {T : Type} [CommRing T] (x : Spec (CommRingCat.of T) ⟶ X), Set.range x ⊆ (s ⁻¹ᵁ W : Set X) →
      ∃ ε : Γ(G.left, W) →+* T, IsUnitIn (B := Γ(G.left, W)) hW.fromSpec x ε := by
    intro T _ x hx
    have hr : Set.range (x ≫ s) ⊆ Set.range hW.fromSpec := by
      rw [hW.range_fromSpec]
      rintro _ ⟨y, rfl⟩
      exact hx ⟨y, rfl⟩
    refine ⟨(Spec.preimage (IsOpenImmersion.lift hW.fromSpec (x ≫ s) hr)).hom, ?_⟩
    change Spec.map (CommRingCat.ofHom _) ≫ _ = _
    rw [hs1, CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hst : ∀ q : Cpt ξ, q.1 ∈ s ⁻¹ᵁ W → Set.range (X.fromSpecStalk q.1) ⊆ (s ⁻¹ᵁ W : Set X) := by
    intro q hq
    rw [Scheme.range_fromSpecStalk]
    intro y hy
    exact Specializes.mem_open hy (s ⁻¹ᵁ W).isOpen hq
  have hbase : ∀ (q : Cpt ξ) (εq : Γ(G.left, W) →+* X.presheaf.stalk q.1),
      IsUnitIn (B := Γ(G.left, W)) (T := X.presheaf.stalk q.1) hW.fromSpec (X.fromSpecStalk q.1) εq →
      IsUnitIn (B := Γ(G.left, W)) hW.fromSpec ξ ((genMap ξ q).comp εq) :=
    fun q εq h => unit_base (genMap ξ q) (LieCarrier.genMap_fromSpecStalk q) h
  have hp : p.1 ∈ s ⁻¹ᵁ W := hx
  obtain ⟨εp, hεp⟩ := hpt (X.fromSpecStalk p.1) (hst p hp)
  obtain ⟨Bs, hB⟩ := lat_coord hc hd (hbase p εp hεp) M
  refine ⟨s ⁻¹ᵁ W, hp, _, Bs, fun q hq => ?_⟩
  obtain ⟨εq, hεq⟩ := hpt (X.fromSpecStalk q.1) (hst q hq)
  exact hB q εq hεq (spec_cancel hW.fromSpec ((hbase p εp hεp).trans (hbase q εq hεq).symm))
end GlobalTheory.CompanionTheory.Ar.Flat.EigVb
