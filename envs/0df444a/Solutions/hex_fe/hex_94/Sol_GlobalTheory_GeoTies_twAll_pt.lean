-- Prove2me | solution 1 for GlobalTheory.GeoTies.twAll_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T11:27:01.317376+00:00
-- url     : https://prove2.me/submissions/6757f9e5-8c05-477f-9e53-3de35dcf7b5b

import Mathlib
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GeometricWeakTiesOfStrong
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StrictHenselianAcyclic
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumDivisibilityBundleStatement
import Definitions.hex_d6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentReadingBundleStatement
import Definitions.hex_33.hex_04.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasExpOfLayer
import Definitions.hex_85.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RowEPartTies
import Definitions.hex_bc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TiesOfTiesB
import Definitions.hex_f5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LargeBaseRayCondition
import Definitions.hex_96.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoreSlotRX
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PtRealised
import Definitions.hex_2d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowOfCovolumeOntoGrid
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumDivisorAll
import Theorems.hex_ae.hex_89.Thm_GlobalTheory_GeoTies_twAllAt_tr
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoTies
namespace GlobalTheory.GeoTies
theorem _root_.solution {K : Ctx} (β : BPt K) : DQ.TwAllAt β.D β.O.ex.nch β.O.ex.xd := twAllAt_tr (nPrime β.p.L) β.p.ht β.twAll
end GlobalTheory.GeoTies
