-- Prove2me | Theorems.hex_3a.hex_34.Thm_P2M_PositivityTheory_Rg_BcB_F_RS_tw_zero__c35a88272c4b
-- name    : P2M_PositivityTheory_Rg_BcB_F_RS_tw_zero__c35a88272c4b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:24:25.910318+00:00
-- url     : https://prove2.me/theorems/3a344b76-3956-52af-b73c-12a0c9678995
-- title:
--   P2 M Positivity Theory Rg Bc B F RS tw zero  c35a88272c4b: P2 M Positivity Theory Rg Bc B F RS tw zero  c35a88272c4b
-- statement:
--   The P2 M Positivity Theory Rg Bc B F RS tw zero  c35a88272c4b construction uses the P2 M Positivity Theory Rg Bc B F RS tw zero  c35a88272c4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PTreeModOf.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PTreeModOf.lean#L17-L25

import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_LocalL
import Definitions.hex_55.hex_da.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PTreeModOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_F_RS_tw_zero__c35a88272c4b {N : ℕ} (V : Submodule ℂ (Sm E N)) : tw V 0 = V := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«RS».«tw_zero'» := P2M_PositivityTheory_Rg_BcB_F_RS_tw_zero__c35a88272c4b
