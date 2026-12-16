-- Prove2me | Theorems.hex_25.hex_e8.Thm_GlobalTheory_BaseChain_reach_dn
-- name    : GlobalTheory.BaseChain.reach_dn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:58:23.30769+00:00
-- url     : https://prove2.me/theorems/25e8f00c-7e41-5905-a0e4-8cdad5d95283
-- title:
--   Base Chain: reach dn
-- statement:
--   The Base Chain construction uses the reach dn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FamilyLinkOnto.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FamilyLinkOnto.lean#L45-L49

import Mathlib
import Definitions.hex_b1.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FrameTopAlt
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_f1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StageY
import Definitions.hex_3a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainCommutationValidStatement
import Definitions.hex_9b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStageYValidStatement
import Definitions.hex_bb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStageXValidStatement
import Definitions.hex_32.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowsMemBaseChainStageZeroStatement
import Definitions.hex_50.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStepWeilDatumStatement
import Definitions.hex_9d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStepThetaFunctionsStatement
import Definitions.hex_ad.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainStepThetaLiftStatement
import Definitions.hex_1f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainTopWeilDatumStatement
import Definitions.hex_de.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainTopThetaFunctionsStatement
import Definitions.hex_19.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChainTopThetaLiftStatement
import Definitions.hex_44.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FamilyLinkOnto
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e8.hex_50.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_dn
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BaseChain
open GlobalTheory.ChainOnto
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX}

theorem GlobalTheory.BaseChain.reach_dn {W : RealPack ex} {u : D.what₂.Word} (f : FamCh W u) (hP : PkHyp W) (hf : f.RowOK) :
    ∀ k, k + 1 ≤ D.R.m → Reach (com W) (stageY W 0) k (stageY W k) ((f.t W.P.A3.A.μ0).dn k)
  := by sorry
