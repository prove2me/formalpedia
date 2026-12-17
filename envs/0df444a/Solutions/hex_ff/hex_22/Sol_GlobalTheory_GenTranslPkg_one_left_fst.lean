-- Prove2me | solution 1 for GlobalTheory.GenTranslPkg.one_left_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:12:39.050489+00:00
-- url     : https://prove2.me/submissions/a43b9e84-7624-4b54-86da-63413d680ccd

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ec.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitClosed
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenTransl
import Definitions.hex_e4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalSymmetricStructureOfGenericSymmetriStatement
import Definitions.hex_9e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleGenericFibreExtendsOverDvrStatement
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricOfLineBundleIsoPullGroupHomStatement
import Definitions.hex_25.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoMumfordOfGenericExtensionStatement
import Definitions.hex_1a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTw
import Definitions.hex_56.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSquareUnique
import Definitions.hex_c9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegDataFiniteUnramified
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_73.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslateCubicalBundlePrincipalPolarisatio
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.GenTranslPkg
open GlobalTheory.RigidTranslate GlobalTheory.PolTranslate GlobalTheory.GenTransl
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.GenTranslPkg
theorem _root_.solution (G : Over (Sp R)) [GrpObj G] (T : Over (Sp (FractionRing R))) :
    (1 : T ⟶ (Over.pullback (jK R)).obj G).left ≫ pullback.fst G.hom (jK R) =
      (1 : Over.mk (T.hom ≫ jK R) ⟶ G).left := by
  have H := isGrpPullback_pullback G (jK R)
  let c : Over.mk (T.hom ≫ jK R) ⟶ G :=
    Over.homMk ((1 : T ⟶ (Over.pullback (jK R)).obj G).left ≫ pullback.fst G.hom (jK R)) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      erw [Over.w (1 : T ⟶ (Over.pullback (jK R)).obj G)]
      rfl)
  have hc : c * c = c := by
    apply Over.OverMorphism.ext
    rw [H.2 T 1 1 c c rfl rfl, _root_.mul_one]
    rfl
  have : c = 1 := mul_eq_left.mp hc
  exact congrArg (fun q => q.left) this
end GlobalTheory.GenTranslPkg
