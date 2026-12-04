-- Prove2me | solution 1 for GlobalTheory.IntDiv.flat_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:13:08.385731+00:00
-- url     : https://prove2.me/submissions/74800c12-2762-451a-bed6-2e5ac7d914d2

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_54.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionApplyEqOfIsAlgClosed
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_b6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RingHomFlatCodescendsAlongFaithfullyFlat
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FlatOfFlatFibresDvr
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_aa.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericFlatnessScheme
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralNthRootTestModelPoint
import Theorems.hex_46.hex_2a.Thm_GlobalTheory_IntDiv_flat_of_quasiFinite_grpEnd
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_AbLaw_MulN_isPullback_baseChange
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_ProjSpace_isPullback_baseChange
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_49.hex_79.Thm_GlobalTheory_flat_of_flat_fieldBaseChange
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_grpObj_geometricallyIntegral_of_smooth
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.IntDiv
namespace GlobalTheory.IntDiv
theorem _root_.solution {S : Scheme.{0}} (G : Over S) [GrpObj G] [Smooth G.hom] [GeometricallyConnected G.hom]
    (φ : G ⟶ G) [IsMonHom φ] [LocallyQuasiFinite φ.left] [QuasiCompact φ.left] (k : Type) [Field k]
    (s : Sp k ⟶ S) : Flat ((Over.pullback s).map φ).left := by
  refine flat_of_flat_fieldBaseChange k (AlgebraicClosure k) (algebraMap _ _) _ _ _ ?_
  let t : Sp (AlgebraicClosure k) ⟶ Sp k := spMap (algebraMap _ _)
  have hi := grpObj_geometricallyIntegral_of_smooth _ G
  have h₁ : GeometricallyIntegral ((Over.pullback s).obj G).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd G.hom s))
  have h₂ : GeometricallyIntegral ((Over.pullback t).obj ((Over.pullback s).obj G)).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd ((Over.pullback s).obj G).hom t))
  have := GeometricallyIntegral.isIntegral_of_subsingleton ((Over.pullback t).obj ((Over.pullback s).obj G)).hom
  have h₃ : LocallyOfFiniteType ((Over.pullback s).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom s))
  have h₄ : LocallyOfFiniteType ((Over.pullback t).obj ((Over.pullback s).obj G)).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd ((Over.pullback s).obj G).hom t))
  have p₁ := AbLaw.MulN.isPullback_baseChange s φ
  have p₂ := AbLaw.MulN.isPullback_baseChange t ((Over.pullback s).map φ)
  have : LocallyQuasiFinite ((Over.pullback t).map ((Over.pullback s).map φ)).left :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) p₂
      (MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) p₁ inferInstance)
  have : QuasiCompact ((Over.pullback t).map ((Over.pullback s).map φ)).left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) p₂
      (MorphismProperty.of_isPullback (P := @QuasiCompact) p₁ inferInstance)
  exact flat_of_quasiFinite_grpEnd _ _ _
end GlobalTheory.IntDiv
