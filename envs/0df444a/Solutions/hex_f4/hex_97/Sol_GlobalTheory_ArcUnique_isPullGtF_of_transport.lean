-- Prove2me | solution 1 for GlobalTheory.ArcUnique.isPullGtF_of_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:39:11.277466+00:00
-- url     : https://prove2.me/submissions/fa967ee2-5943-4d9c-9048-f9b894672666

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_71.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AdmissibleBasePowerSeries
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_30.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataIsoOfTwoWitnessesStatement
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericIsoOfUniformisationsIsoDataStatement
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_8b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjMapIdCompCancel
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_37.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationData
import Theorems.hex_43.hex_a0.Thm_GlobalTheory_ArcUnique_genRel_cancel
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_d1.hex_bb.Thm_P2M_GlobalTheory_ArcTransport_gt__push_64b33aecfb9b
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ArcUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'} {a : ArcIn D l β O' b}
  {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {f : O' →+* R} {u : R}
namespace GlobalTheory.ArcUnique
theorem _root_.solution {χ χ' : Sp R ⟶ Y.X} (W : ArcWit Y a I f u χ) (W' : ArcWit Y a I f u χ')
    (hD : IsPullDeg (RingHom.id R) W.P.D.toPre W'.P.D.toPre) (he : ∀ y, hD.xe (W'.e y) = W.e y)
    (w' : LB.Iso W'.P.D.toPre.P.L (a.D₀.P.L.pull ((hD.e.hom.left ≫
      pullback.fst W.P.D.toPre.P.A.hom (specOf (RingHom.id R))) ≫ W.φ)))
    (hφ : W'.φ = (hD.e.hom.left ≫ pullback.fst W.P.D.toPre.P.A.hom (specOf (RingHom.id R))) ≫ W.φ)
    (hw : HEq W'.w w') (T : Tri W.w hD.w w') {F : Type} [Field F] [Algebra (FractionRing R) F]
    [Algebra (FractionRing O') F] {g₀ : GtPtF a.D₀ F} {g : GtPtF W.P.D.toPre F} {g' : GtPtF W'.P.D.toPre F}
    {x : a.D₀.X → F} (h : ∀ z, GenRel W.w (g.s (W.e z)) (g₀.s z) (x z))
    (h' : ∀ z, GenRel W'.w (g'.s (W'.e z)) (g₀.s z) (x z)) : IsPullGtF (RingHom.id R) hD F g g' := by
  have hF : ArcPull.Compat (RingHom.id R) F := fun _ => rfl
  have hg' : w'.IsGen ∧ ∀ z, GenRel w' (g'.s (W'.e z)) (g₀.s z) (x z) := by
    have k := And.intro W'.spec.2.1 h'
    generalize W'.w = w₀ at hw k
    generalize W'.φ = φ₀ at hφ w₀
    subst hφ
    obtain rfl := eq_of_heq hw
    exact k
  have gp := pull_grp hD
  have hb : ArcTransport.pushF gp hF.base g'.b = g.b := Over.OverMorphism.ext (W.spec.1.1.hom_ext
    ((Category.assoc _ _ _).trans (((hg'.2 0).1 2).trans ((h 0).1 2).symm)) (by rw [Over.w, Over.w]))
  refine (ArcPull.isPullGtF_iff hD hF g g').2 fun z => ?_
  obtain ⟨z, rfl⟩ := W.e.surjective z
  have e : hD.xe.symm (W.e z) = W'.e z := hD.xe.symm_apply_eq.2 (he z).symm
  have p := ArcTransport.gtφ_push gp hF.base (ArcPull.c_symm hD) g'.b (W.e z)
  rw [hb] at p
  rw [e] at p ⊢
  exact genRel_cancel a.D₀.P.isLB W.P.D.toPre.P.isLB W'.P.D.toPre.P.isLB W.spec.2.1 hD.w_gen hg'.1 T (g₀.isGen _)
    (g.isGen _) (g'.isGen _) (h z) (hg'.2 z) p
end GlobalTheory.ArcUnique
