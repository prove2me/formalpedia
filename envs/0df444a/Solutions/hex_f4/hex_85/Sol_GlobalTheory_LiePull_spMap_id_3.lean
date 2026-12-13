-- Prove2me | solution 3 for GlobalTheory.LiePull.spMap_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:27.788487+00:00
-- url     : https://prove2.me/submissions/373ca9ef-fa54-4c8c-92da-928f8691d6ad

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_b9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedMapSendsChartOpens
import Theorems.hex_c9.hex_ce.Thm_GlobalTheory_Frames_ChgBC_spMap_id
import Theorems.hex_d6.hex_86.Thm_GlobalTheory_Frames_Model_spMap_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_79.hex_92.Thm_GlobalTheory_LevelTheta_spMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_7a.hex_ce.Thm_GlobalTheory_SiegelFromSharp_spMap_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_c1.hex_45.Thm_GlobalTheory_ZH_PowSec_spMap_id
import Theorems.hex_f5.hex_a2.Thm_GlobalTheory_ZM_FamOf_spMap_id
import Theorems.hex_f4.hex_6f.Thm_GlobalTheory_ZM_FamilyScheme_spMap_id
import Theorems.hex_dd.hex_c2.Thm_GlobalTheory_ZM_GoodFibre_spMap_id
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.LiePull
theorem solution (A : Type) [CommRing A] : spMap (RingHom.id A) = 𝟙 _ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold spMap; try unfold RingHom.id; first | rfl | simp_all | ring | omega | grind | aesop)
