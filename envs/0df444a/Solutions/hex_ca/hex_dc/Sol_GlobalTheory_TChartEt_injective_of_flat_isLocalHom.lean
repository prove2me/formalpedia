-- Prove2me | solution 1 for GlobalTheory.TChartEt.injective_of_flat_isLocalHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T04:22:40.717619+00:00
-- url     : https://prove2.me/submissions/e98b77b8-16c4-4716-a0f3-68da18fd4f95

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_7c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalChartGaloisRigidStalkStatement
import Definitions.hex_19.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiFiniteTautologicalChartOfSeparationStatement
import Definitions.hex_c3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimStalkLeTautologicalChartRingStatement
import Definitions.hex_aa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCompletionOfQuasiFiniteGaloisRigidStatement
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_db.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalChartCentreIsCompletedEtaleLocalMap
import Theorems.hex_ee.hex_61.Thm_CrisToDeRhamInjective_Bridge_alg_Bcris_injective_aux_algebraMap_injective
import Theorems.hex_66.hex_9d.Thm_Formalism_DV_GaussP_algebraMap_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3c.hex_84.Thm_GlobalTheory_ArcConst_algebraMap_injective
import Theorems.hex_57.hex_cf.Thm_GlobalTheory_LocM_FJ_MultiRing_algebraMap_injective
import Theorems.hex_b2.hex_ad.Thm_GlobalTheory_ThetaReal_algebraMap_injective
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_8b.hex_31.Thm_Reformulated_AutPerF_Bst_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.Poinc GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TChartEt
namespace GlobalTheory.TChartEt
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) (hf : f.Flat) [hl : IsLocalHom f] : Function.Injective f := by
  algebraize [f]
  have : IsLocalHom (algebraMap A B) := hl
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := A) (B := B)
  exact FaithfulSMul.algebraMap_injective A B
end GlobalTheory.TChartEt
