-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Refill.refill_divisionSide
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:19:34.056986+00:00
-- url     : https://prove2.me/submissions/3e95c67c-9a1a-4a60-9b97-6ad32e76119b

import Mathlib
import Definitions.hex_39.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReplacementValuesBaseLevelTypePartsEq
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_d9.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroIndexPlacesTransferAlongSameFiniteGroup
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory.RealGeo GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Tr
variable {B : Base} {C : Cols B} {a b : Late B C} {px : PreX B.toPre} {I : ColIn B px} {hX : B.fields.Ok} {T : Top.TwDat B}
  {Wt : Set B.places.Pl}
variable {ix : C.Tup ≃ I.ι} {p0 : BaseLevelRowSide a.D}
namespace GlobalTheory.Mem.R3
namespace Refill
theorem _root_.solution (L : ∀ u, Submodule (𝓞 B.LL) (a.V.div.Nu u).V) (h : B.Word → ℝ) (p0 : BaseLevelRowSide a.D) :
    baseLevelRowSideTransport (Refill.ofDiv a L h) p0 = (@BaseLevelRowSide.mk (EX.OB.setDiv (@Late.D B C a) L h) (@EX.OB.sideTr (@Late.D B C a) L h (@Rows.Data.EE0 (EX.OB.setDiv (@Late.D B C a) L h).R (EX.OB.setDiv (@Late.D B C a) L h).what₂) (@Rows.Data.instEE0 (EX.OB.setDiv (@Late.D B C a) L h).R (EX.OB.setDiv (@Late.D B C a) L h).what₂) (@Rows.Data.instEE0i (EX.OB.setDiv (@Late.D B C a) L h).R (EX.OB.setDiv (@Late.D B C a) L h).what₂) (@Rows.Data.instEE0f (EX.OB.setDiv (@Late.D B C a) L h).R (EX.OB.setDiv (@Late.D B C a) L h).what₂) (@BaseLevelRowSide.s (@Late.D B C a) p0))) :=
  (by with_unfolding_all exact ((Eq.refl (baseLevelRowSideTransport (Refill.ofDiv a L h) p0)) :))
end Refill
end GlobalTheory.Mem.R3
