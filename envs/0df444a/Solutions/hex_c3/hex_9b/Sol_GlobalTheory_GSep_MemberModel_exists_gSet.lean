-- Prove2me | solution 1 for GlobalTheory.GSep.MemberModel.exists_gSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T01:22:44.087222+00:00
-- url     : https://prove2.me/submissions/82d8665f-98c6-49b5-a20e-6869a16c225a

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_de.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
import Definitions.hex_c5.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosExtTMap
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculus
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_bf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteOverClosureOfIsFractionRing
import Definitions.hex_43.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMemberPOfIsMember
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_54.hex_2d.Thm_GlobalTheory_Poinc_Setup_div
import Theorems.hex_69.hex_e9.Thm_GlobalTheory_Poinc_Setup_projM
import Theorems.hex_d1.hex_47.Thm_GlobalTheory_RealInhabitant_exists_real_dim_one_isFractionRing
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ZH_ClosLift_big
import Theorems.hex_97.hex_6b.Thm_GlobalTheory_ZH_ClosureExample_exists_adm
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_ZH_TestMap_big
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_ZH_TorsCrd_big
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_65.hex_d8.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.MemberModel
namespace GlobalTheory.GSep.MemberModel
theorem _root_.solution : ∃ X₁ : GSet, X₁.S.g = 1 := by
  obtain ⟨o, Ω, _, _, _, hb, S, ρ, hg, hB, -⟩ := GlobalTheory.RealInhabitant.exists_real_dim_one_isFractionRing
    GlobalTheory.firstFiveLaws.1 GlobalTheory.firstFiveLaws.2.1
  obtain ⟨M, U₀, h⟩ := GlobalTheory.ZH.ClosureExample.exists_adm o Ω S
  exact ⟨{ o₁ := o, Ω₁ := Ω, S := S, ρ := ρ, big := hB, M := M
           normal := (GlobalTheory.isNormalScheme_iff_pred _).2 h.1.normal, projM := h.1.proj, div := h.1.div }, hg⟩
end GlobalTheory.GSep.MemberModel
