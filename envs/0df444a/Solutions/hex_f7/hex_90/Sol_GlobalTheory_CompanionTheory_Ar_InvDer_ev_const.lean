-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.InvDer.ev_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:13:28.369905+00:00
-- url     : https://prove2.me/submissions/6c24901f-9225-4777-8cb5-9ebee58d6005

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.InvDer
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.InvDer
theorem _root_.solution {C : Type} [CommRing C] {X : Scheme.{0}} (p : X ⟶ Sp R) (y : Sp C ⟶ X) (V : X.Opens) (h : ⊤ ≤ y ⁻¹ᵁ V)
    (c : R) : ev y V h (constFn p V c) = bmap (y ≫ p) c := by
  have m1 : (y ≫ p).appTop = p.appLE ⊤ V le_top ≫ y.appLE V ⊤ h :=
    ((Scheme.Hom.appLE_comp_appLE y p ⊤ V ⊤ le_top h).trans (Scheme.Hom.appLE_eq_app (f := y ≫ p) (U := ⊤))).symm
  have hq : y ≫ p = spMap (bmap (y ≫ p)) := (spMap_bmap _).symm
  have m2 : (y ≫ p).appTop = (spMap (bmap (y ≫ p))).appTop := by
    generalize bmap (y ≫ p) = β at hq
    rw [hq]
  have m3 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (bmap (y ≫ p)))
  have e1 : (y.appLE V ⊤ h).hom (constFn p V c) =
      (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom (bmap (y ≫ p) c) := by
    have e2 : (y.appLE V ⊤ h).hom (constFn p V c) = (p.appLE ⊤ V le_top ≫ y.appLE V ⊤ h).hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c) := rfl
    rw [e2, ← m1, m2]
    exact congrArg (fun m => m.hom c) m3.symm
  show (Scheme.ΓSpecIso (CommRingCat.of C)).hom.hom ((y.appLE V ⊤ h).hom (constFn p V c)) = _
  rw [e1]
  exact congrArg (fun m => m.hom (bmap (y ≫ p) c)) (Scheme.ΓSpecIso (CommRingCat.of C)).inv_hom_id
end GlobalTheory.CompanionTheory.Ar.InvDer
