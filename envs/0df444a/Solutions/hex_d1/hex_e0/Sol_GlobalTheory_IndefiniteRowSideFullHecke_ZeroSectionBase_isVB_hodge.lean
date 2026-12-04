-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.isVB_hodge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:27:58.961765+00:00
-- url     : https://prove2.me/submissions/5c7ad7b0-7bb7-439c-9fe3-fdd17d01e709

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdjointEndomorphismsCubeLBOfDenseFibres
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Theorems.hex_d8.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroSectionBase_zeroSec_comp
import Theorems.hex_90.hex_89.Thm_GlobalTheory_Conormal_isVB_conormal
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.CechPic GlobalTheory.VB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase
variable {S S' : Scheme.{0}} (A : Over S)
variable [GrpObj A]
namespace GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase
theorem _root_.solution (hA : IsAbelianScheme A) (g : ℕ) [SmoothOfRelativeDimension g A.hom] :
    IsVB (hodge A) g := by
  have := hA.proper
  have : IsClosedImmersion (zeroSec A ≫ A.hom) := by rw [zeroSec_comp]; infer_instance
  have : IsClosedImmersion (zeroSec A) := IsClosedImmersion.of_comp (zeroSec A) A.hom
  exact Conormal.isVB_conormal (zeroSec_comp A) g
end GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase
