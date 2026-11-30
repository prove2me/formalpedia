-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.lift_bounds_of_kernelForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:45:28.129583+00:00
-- url     : https://prove2.me/submissions/06608d6a-befa-41dd-8afd-74aa35c88f72

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_c6.hex_e9.Thm_Formalism_MainNotions_OrbitPlaces_compose
import Theorems.hex_d8.hex_a7.Thm_Formalism_MainNotions_OrbitPlaces_isReps_repsPl
import Theorems.hex_55.hex_30.Thm_Formalism_MainNotions_OrbitPlaces_noOp_of
import Theorems.hex_be.hex_15.Thm_Formalism_MainNotions_OrbitPlaces_int_of
import Theorems.hex_7e.hex_41.Thm_Formalism_MainNotions_OrbitPlaces_liftI_of
import Theorems.hex_a6.hex_2b.Thm_Formalism_MainNotions_OrbitPlaces_liftC_of
import Theorems.hex_e9.hex_d6.Thm_Formalism_MainNotions_OrbitPlaces_liftD_of
import Theorems.hex_bc.hex_83.Thm_Formalism_MainNotions_OrbitPlaces_c_of
import Theorems.hex_a3.hex_e3.Thm_Formalism_MainNotions_OrbitPlaces_atD_of
import Theorems.hex_4f.hex_3b.Thm_Formalism_MainNotions_OrbitPlaces_entI_of
import Theorems.hex_3e.hex_ec.Thm_Formalism_MainNotions_OrbitPlaces_entC_of
import Theorems.hex_a3.hex_7e.Thm_Formalism_MainNotions_OrbitPlaces_sumI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution {X : Inst D L} {K : Consts} {Dx : DivX D} {T : TwForms D} {E : Ent D} {lev : LevelData D} {Xe : ErrX D}
    {ce : ErrC} {sp C6 C : ℝ} (hk : KForm E Dx T sp) (hA : AdmK D L X K Dx E ce C6 C) (hC : Core D L X K Dx E ce C) :
    Conclusion₂ D L X K Dx T E lev Xe ce sp C := by
  obtain ⟨ho, hgd, hb, hbc, hall, ha', hint, _, hS, _⟩ := hA
  obtain ⟨c2, c3, c4, c5, c6, c7, c9, c10⟩ := hC
  have c1 := compose D T
  have c8 := sumI X K ce
  have eI := entI_of (isReps_repsPl X) ho hb c2 c6 ha'
  have eC := entC_of ho hbc c3 hall hS
  have lI : OneLiftInertBound D L X K Dx T lev Xe ce sp := liftI_of hk eI c8 ho hbc c10
  have lC : OneLiftAtC D L K Dx T lev Xe ce sp := liftC_of hk ho eC c9
  have lD : OneLiftAtDiscriminant D L K Dx T lev Xe ce sp := liftD_of hk hgd c7
  exact ⟨c1, c2, c3, c4, c5, c6, eI, eC, c7, c8, c9, lI, lC, lD, noOp_of c1 lI, c_of c1 lC, atD_of c1 lD, int_of hk hint⟩
end Formalism.MainNotions.OrbitPlaces
