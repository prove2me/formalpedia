-- Prove2me | solution 1 for P2M_GlobalTheory_TautFlag_g_adapt__quot_ebd82f40cfbf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:21:59.210142+00:00
-- url     : https://prove2.me/submissions/c93d5a2c-2318-4044-91d5-5e42695dbf6a

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_f2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1
import Theorems.hex_31.hex_25.Thm_GlobalTheory_TautFlag_detUnit_eq_g_of_iso
import Theorems.hex_0e.hex_5a.Thm_P2M_GlobalTheory_TautFlag_adapt__quot_e_a5f505fbada7
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ProjSpace GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Points
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.TautFlag
namespace GlobalTheory.TautFlag
theorem _root_.solution (j j' : Fin 2) :
    (VB.det (flag.gr 1) 1).g (adapt₁ j).quot (adapt₁ j').quot = (O1 ℤ 1).g j j' :=
  detUnit_eq_g_of_iso (O1_isLB ℤ 1) _ j j' _ _ (adapt₁_quot_e j) (adapt₁_quot_e j')
end GlobalTheory.TautFlag
