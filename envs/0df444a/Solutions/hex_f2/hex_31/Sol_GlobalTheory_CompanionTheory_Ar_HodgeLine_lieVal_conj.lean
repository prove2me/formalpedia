-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeLine.lieVal_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:36:37.063947+00:00
-- url     : https://prove2.me/submissions/1a8020c9-348d-4c62-8687-e5350e445e82

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_3b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlagStatement
import Definitions.hex_17.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugateStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a1.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdeg
import Theorems.hex_f5.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_HodgeLine_specMap_dual_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeLine
open scoped ComplexConjugate
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {z : Spec (CommRingCat.of ℂ) ⟶ X}
variable {Li : Type} [AddCommGroup Li] [Module Ω Li]
namespace GlobalTheory.CompanionTheory.Ar.HodgeLine
theorem _root_.solution {G : Over X} [GrpObj G] (M : LieModel G ξ Li) {e : Li} {v : epsAt z ⟶ G}
    (h : M.ValAt z e v) : M.ValAt (cj z) e (cjTan v) := by
  obtain ⟨h1, v0, hv0, hv⟩ := h
  refine conj_transport z (fun q f => ∃ (h : genPt ξ ⤳ q)
    (v1 : epsAt (R := X.presheaf.stalk q) (X.fromSpecStalk q) ⟶ G), M.Extends ⟨q, h⟩ e v1 ∧
      (cjTan v).left = Spec.map (CommRingCat.ofHom (dualMap f.hom)) ≫ v1.left) ⟨h1, v0, hv0, ?_⟩
  have e2 : Spec.map (CommRingCat.ofHom (dualMap
      (Scheme.stalkClosedPointTo z ≫ CommRingCat.ofHom (starRingEnd ℂ)).hom)) =
      spMap (dualMap (starRingEnd ℂ)) ≫
        Spec.map (CommRingCat.ofHom (dualMap (Scheme.stalkClosedPointTo z).hom)) :=
    specMap_dual_comp (starRingEnd ℂ) (Scheme.stalkClosedPointTo z).hom
  exact (congrArg (fun t => spMap (dualMap (starRingEnd ℂ)) ≫ t) hv).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v0.left) e2.symm))
end GlobalTheory.CompanionTheory.Ar.HodgeLine
