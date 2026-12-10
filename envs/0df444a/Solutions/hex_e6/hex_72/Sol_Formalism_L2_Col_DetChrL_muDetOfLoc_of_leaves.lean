-- Prove2me | solution 1 for Formalism.L2.Col.DetChrL.muDetOfLoc_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:15:08.915092+00:00
-- url     : https://prove2.me/submissions/90bb15a7-80a4-4279-ac52-38cbb28786c7

import Mathlib
import Definitions.hex_b5.hex_f6.Def_Formalism_LocalToGlobal_Columns_DetChrLeaves
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_5d.hex_87.Def_Formalism_LocalToGlobal_Columns_DetChrJoint
import Theorems.hex_55.hex_10.Thm_Formalism_L2_Col_DetChrL_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.DetChrL
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col.DetChrL
theorem _root_.solution (h1 : HilbertNinetyDeterminant) (h3 : DetAtP) (h2 : CharFactor) : MuDetOfLoc := by
  intro X Pr R Ch sel S cst Dc hc u hX hPr hsel hLoc hPt i hi n hn p
  have hnm : n ≤ R.m := by rcases hn with rfl | rfl <;> omega
  exact core h1 h3 h2 hX hPr hsel hLoc hi p (hPt n hnm p)
end Formalism.L2.Col.DetChrL
