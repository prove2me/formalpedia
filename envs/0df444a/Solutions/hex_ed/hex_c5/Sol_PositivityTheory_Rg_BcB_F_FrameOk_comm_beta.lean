-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FrameOk.comm_beta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T00:35:51.637425+00:00
-- url     : https://prove2.me/submissions/dfa1be72-d052-43f9-9a6e-d1eb0b51eceb

import Definitions.hex_93.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameA
import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_ec.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_Imports
import Definitions.hex_2a.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PStruct
import Theorems.hex_12.hex_cd.Thm_PositivityTheory_Rg_BcB_F_FrameOk_ptW_ok
import Theorems.hex_85.hex_d8.Thm_PositivityTheory_Rg_BcB_F_FrameOk_comm_pt
import Theorems.hex_82.hex_23.Thm_PositivityTheory_Rg_BcB_F_FrameOk_commStar_pt
import Theorems.hex_45.hex_bc.Thm_PositivityTheory_Rg_BcB_F_FrameOk_gen_ok
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_8b.hex_7a.Thm_P2M_PositivityTheory_Rg_BcB_F_BlockFiniteConvolution_locComm__8797b707f587
import Theorems.hex_17.hex_62.Thm_P2M_PositivityTheory_Rg_BcB_F_BlockFiniteConvolution_locOk__da75b150ac11
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory.Rg.BcB.F.FrameOk
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] blk_complete
variable {n a : ℕ} {l₁ : InfinitePlace E → DomWeight a} {l₂ : InfinitePlace E → DomWeight (n - a)}
  {μ₁ : Measure (GA E a)} {μ₂ : Measure (GA E (n - a))} {μa : Measure (G a)} {μb : Measure (G (n - a))}
  (A : Arch E a (n - a) l₁ l₂ μ₁ μ₂ μa μb) (d : LocData E n) (Sec : Set (Pl E))
variable {A d Sec}
namespace PositivityTheory.Rg.BcB.F.FrameOk
theorem _root_.solution (hd : d.Ok) (hS : IsSection Sec) (hP : (↑d.P : Set (Pl E)) ⊆ Sec) (ha : a ≤ n)
    {L : LM d.kap a (n - a)} (hL : d.IsGen a ha L) (wa wb wa' wb' : InfinitePlace E → List (Bool × ℕ)) :
    Commute (ptW A d Sec wa wb (d.betaL a ha)).op (ptW A d Sec wa' wb' L).op ∧
      Commute (ptW A d Sec wa wb (d.betaL a ha)).op (ContinuousLinearMap.adjoint (ptW A d Sec wa' wb' L).op) := by
  have h₁ := (BlockFiniteConvolution.locOk₀ E n d hd a ha).2.1
  have h₂ := gen_ok hd ha hL
  have hq := BlockFiniteConvolution.locComm₀ E n d hd a ha L L hL hL
  exact ⟨comm_pt hS hP (ptW_ok hS hP wa wb h₁) (ptW_ok hS hP wa' wb' h₂) h₁ h₂ rfl rfl hq.2.2.1,
    commStar_pt hS hP (ptW_ok hS hP wa wb h₁) (ptW_ok hS hP wa' wb' h₂) h₁ h₂ rfl rfl hq.2.2.2⟩
end PositivityTheory.Rg.BcB.F.FrameOk
