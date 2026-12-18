-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Ex0.BadSplitP.isLevel_of_isCong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:46:19.296158+00:00
-- url     : https://prove2.me/submissions/89c153ab-2494-40bd-bae0-1d2c1f50b370

import Definitions.hex_ca.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BadEx2
import Definitions.hex_b9.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchBPf
import Definitions.hex_dc.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_SymIdx
import Definitions.hex_83.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemULOfSplit
import Definitions.hex_b6.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_QuadraticCharacterNorms_BadSplit
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b6.hex_23.Thm_GlobalTheory_Ker_CongTop_isOpen_congSub
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9a.hex_ef.Thm_GlobalTheory_PrincCong_isOpen_congSub
import Theorems.hex_c9.hex_d4.Thm_GlobalTheory_PrincCong_mem_congSub_iff
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.Bc.ArchbcB.B
open PositivityTheory.Rg.BcB.F.Ex0
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Ex0 PositivityTheory.Rg.BcB.F.Ex0.BadSplitP
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Ex0.BadSplitP
theorem _root_.solution {n m : ℕ} {w : Pl E} {KB : Subgroup (UL n w)} (hKB : IsCong m KB) :
    GlobalTheory.BCT.IsLevel (MonoidHom.id (UL n w)) (KL n w) KB := by
  have e : KB = (GlobalTheory.PrincCong.congSub w n m).subgroupOf (UL n w) := by
    ext k
    rw [Subgroup.mem_subgroupOf, GlobalTheory.PrincCong.mem_congSub_iff, hKB k]
    exact Iff.rfl
  rw [e]
  refine ⟨?_, fun k hk => ?_, fun k hk => hk⟩
  · rw [Subgroup.coe_subgroupOf]
    exact (GlobalTheory.PrincCong.isOpen_congSub w n m).preimage continuous_subtype_val
  · exact Subgroup.mem_subgroupOf.2 ((GlobalTheory.PrincCong.mem_congSub_iff w n m _).1 (Subgroup.mem_subgroupOf.1 hk)).1
end PositivityTheory.Rg.BcB.F.Ex0.BadSplitP
