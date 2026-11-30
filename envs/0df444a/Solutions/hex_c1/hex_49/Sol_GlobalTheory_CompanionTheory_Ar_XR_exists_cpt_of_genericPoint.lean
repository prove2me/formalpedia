-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.XR.exists_cpt_of_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:40:38.313798+00:00
-- url     : https://prove2.me/submissions/de0a37d3-4f7a-427a-a877-08373722930d

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_40.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCptGenResidueFieldGeneric
import Definitions.hex_47.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsInGenericFibreStatement
import Definitions.hex_1d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FieldPointLiftsGenericFibreStatement
import Definitions.hex_a5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveOverCoordsExistStatement
import Definitions.hex_fe.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveOverRestrictIntStatement
import Definitions.hex_29.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointNormalCoords
import Theorems.hex_27.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_XR_normalCpt_of_isCptGen
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_ee.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_isCptGen_of_maximal
import Theorems.hex_95.hex_ac.Thm_GlobalTheory_CompanionTheory_Relay_projective_over_coords_exist
import Theorems.hex_e0.hex_e1.Thm_GlobalTheory_T_field_point_lifts_generic_fibre
import Theorems.hex_92.hex_41.Thm_GlobalTheory_T_generic_points_in_generic_fibre
import Theorems.hex_fb.hex_ca.Thm_GlobalTheory_T_projective_over_coords_exist
import Theorems.hex_16.hex_56.Thm_GlobalTheory_T_projective_over_restrict_int
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
namespace GlobalTheory.CompanionTheory.Ar.XR
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), ∀ (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)), ∀ e ∈ genericPoints Y.X, ∃ (K : Type) (_ : Field K) (_ : CharZero K) (n : ℕ) (x : Fin n → K) (y : Sp K ⟶ Xo.XF c), CoordTie ℤ (y ≫ Y.j) x ∧ Flat.NormalCpt (y ≫ Y.j) ∧ GlobalTheory.CompanionTheory.Ar.genPt (y ≫ Y.j) = e := by
  intro E _ _ _ H D l Xo c Y e he
  haveI : FiniteDimensional ℚ c.F := c.fin
  haveI : NumberField c.F := { to_charZero := inferInstance, to_finiteDimensional := c.fin }
  have hfrac : (letI := (algebraMap (𝓞 c.F) c.F).toAlgebra; IsFractionRing (𝓞 c.F) c.F) := by
    have : (algebraMap (𝓞 c.F) c.F).toAlgebra = (inferInstance : Algebra (𝓞 c.F) c.F) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [this]
    infer_instance
  have hmax : ∀ y : Y.X, y ⤳ e → y = e := by
    intro y hy
    have h1 : closure {e} = closure {y} :=
      (show Maximal IsIrreducible (closure {e}) from he).eq_of_le isIrreducible_singleton.closure
        (specializes_iff_closure_subset.1 hy)
    exact (inseparable_iff_closure_eq.2 h1.symm).eq
  have hgen : IsCptGen (Ω := Y.X.residueField e) (Y.X.fromSpecResidueField e) :=
    isCptGen_of_maximal Y.X (fun x => (Y.normal x).1) e hmax
  have hj : e ∈ Set.range Y.j :=
    GlobalTheory.T.generic_points_in_generic_fibre E H D l Xo c (𝓞 c.F) _ Y inferInstance hfrac he
  have hr : Set.range (Y.X.fromSpecResidueField e) ⊆ Set.range Y.j := by
    rw [Scheme.range_fromSpecResidueField]
    exact Set.singleton_subset_iff.2 hj
  obtain ⟨y, hy⟩ := GlobalTheory.T.field_point_lifts_generic_fibre E H D l Xo c (𝓞 c.F) _ Y hfrac (Y.X.residueField e)
    (Y.X.fromSpecResidueField e) hr
  have hch : CharZero (Y.X.residueField e) := by
    let φ : c.F →+* Y.X.residueField e :=
      (Spec.preimage (y ≫ pullback.snd Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom))).hom
    exact charZero_of_injective_ringHom φ.injective
  have hover : Y.X.fromSpecResidueField e ≫ Y.s ≫ spMap (Int.castRingHom (𝓞 c.F)) =
      spMap (algebraMap ℤ (Y.X.residueField e)) := by
    rw [← Spec.map_preimage (Y.X.fromSpecResidueField e ≫ Y.s ≫ spMap (Int.castRingHom (𝓞 c.F)))]
    congr 1
    ext1
    exact Subsingleton.elim (α := ℤ →+* Y.X.residueField e) _ _
  obtain ⟨n, x, hx⟩ := GlobalTheory.T.projective_over_coords_exist ℤ Y.X (Y.s ≫ spMap (Int.castRingHom (𝓞 c.F)))
    (GlobalTheory.T.projective_over_restrict_int (𝓞 c.F) Y.X Y.s Y.proj) (Y.X.residueField e) (Y.X.fromSpecResidueField e) hgen hover
  refine ⟨Y.X.residueField e, inferInstance, hch, n, x, y, ?_, ?_, ?_⟩
  · rw [hy]; exact hx
  · rw [hy]; exact normalCpt_of_isCptGen hgen Y.normal
  · rw [hy]; exact Y.X.fromSpecResidueField_apply e _
end GlobalTheory.CompanionTheory.Ar.XR
