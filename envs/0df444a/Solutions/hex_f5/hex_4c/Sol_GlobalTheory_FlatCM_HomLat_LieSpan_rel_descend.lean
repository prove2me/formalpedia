-- Prove2me | solution 1 for GlobalTheory.FlatCM.HomLat.LieSpan.rel_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:13:58.645841+00:00
-- url     : https://prove2.me/submissions/0e1ef9a2-ee40-42a0-958e-90001bb08080

import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_a0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasis
import Definitions.hex_03.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyIdentitiesDescendFieldToDedekind
import Definitions.hex_e5.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmFamilyDescendsToNumberField
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeBaseChange
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionPrincipalTriplesTensorLattiStatement
import Definitions.hex_53.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTensorRetractOfCmDatumRankOneStatement
import Definitions.hex_68.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerRelationLinearHomsCmSignatureTypeStatement
import Definitions.hex_57.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqPowOfBaseChangeEqPowPrincipalAbelianCMTripleStatement
import Definitions.hex_ec.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmObjHomOfTypeLinearIndependentStatement
import Definitions.hex_4b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfMemSpanRingOfIntegersMapNumberFieldStatement
import Definitions.hex_8d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenLatticeImageLeSpanAfterBaseChangeStatement
import Definitions.hex_32.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieEigenLatticeLeSpanCmHomImages
import Theorems.hex_b1.hex_90.Thm_GlobalTheory_FlatCM_HomLat_LieSpan_one_over
import Theorems.hex_9f.hex_36.Thm_GlobalTheory_FlatCM_HomLat_LieSpan_comb_over
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_ExtUnique_isSchemeTheoreticallyDominant_spec_of_injective
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ExtUnique_over_hom_ext_of_isPullback
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.HomLat GlobalTheory.FlatCM.HomLat.LieSpan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {R R' : Type} [CommRing R] [CommRing R']
  {j : R →+* R'} {A B : PAT H (Sp R)} {A' B' : PAT H (Sp R')} (mA : SABMap A'.t A.t (spMap j))
  (mB : SABMap B'.t B.t (spMap j))
namespace GlobalTheory.FlatCM.HomLat.LieSpan
theorem _root_.solution (hj : Function.Injective j) {n : ℕ} {f : Fin n → (A.t.G ⟶ B.t.G)}
    {f' : Fin n → (A'.t.G ⟶ B'.t.G)} (h : ∀ i, (f' i).left ≫ mB.φ = mA.φ ≫ (f i).left) (x : Fin n → 𝓞 E)
    (hx : ∏ i, (A'.t.act.act (x i) ≫ f' i) = 1) : ∏ i, (A.t.act.act (x i) ≫ f i) = 1 := by
  have : IsSchemeTheoreticallyDominant (spMap j) :=
    ExtUnique.isSchemeTheoreticallyDominant_spec_of_injective (CommRingCat.ofHom j) hj
  have : QuasiCompact (spMap j) := inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom j)))
  have := A.ab.smooth
  have : Flat A.t.G.hom := inferInstance
  have : IsSeparated B.t.G.hom := B.t.semi.separated
  refine ExtUnique.over_hom_ext_of_isPullback mA.cart.1 ?_
  rw [← comb_over mA mB h x, hx]
  exact one_over mA.cart.1.w mB.cart
end GlobalTheory.FlatCM.HomLat.LieSpan
