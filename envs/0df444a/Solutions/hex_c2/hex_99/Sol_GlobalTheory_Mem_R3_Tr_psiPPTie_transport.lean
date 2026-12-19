-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.psiPPTie_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T13:09:36.512783+00:00
-- url     : https://prove2.me/submissions/170d862f-d6d2-4219-b0f8-b9b5dc7fbe0f

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
import Theorems.hex_e4.hex_e6.Thm_GlobalTheory_Mem_R3_SameGrp_pl_back
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Tr
variable {B : Base} {C : Cols B}
open GlobalTheory.Mem.R3.Tr
variable {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
omit [Fintype G]
namespace GlobalTheory.Mem.R3.Tr
theorem _root_.solution (s : SameGrp a b) {P0 P1 : Subgroup G} {ψ0 ψ1} {eR : G ≃* G0g a.D.nd} (h : PsiPPTie a.D P0 ψ0 P1 ψ1 eR) :
    PsiPPTie b.D P0 ((ψ0)) P1 ((ψ1)) (eR.trans s.iso) := by
  obtain ⟨Pg, pl, res, ψ, eC, h1, h2⟩ := h
  refine ⟨(by with_unfolding_all exact (Pg :)), (by with_unfolding_all exact ((s.back.trans pl) :)), fun kv => (by with_unfolding_all exact ((res (s.back kv)) :)), (by with_unfolding_all exact (ψ :)), (by with_unfolding_all exact (eC :)), ?_, fun kv => ?_⟩
  · constructor
    case place => intro kv; exact (by with_unfolding_all exact (((h1.place (s.back kv)).trans (s.pl_back kv)) :))
    case comp => intro g kv; exact (by with_unfolding_all exact ((h1.comp g (s.back kv)) :))
    case gen => exact (by with_unfolding_all exact (h1.gen :))
    case p0 => exact (by with_unfolding_all exact (h1.p0 :))
    case chi0 => exact (by with_unfolding_all exact (h1.chi0 :))
    case ps => exact (by with_unfolding_all exact (h1.ps :))
    case chis => exact (by with_unfolding_all exact (h1.chis :))
  · exact (by with_unfolding_all exact ((h2 (s.back kv)) :))
end GlobalTheory.Mem.R3.Tr
