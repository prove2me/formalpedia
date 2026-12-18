-- Prove2me | Theorems.hex_1d.hex_bc.Thm_GlobalTheory_AdForm_clsPinD_of_famCol
-- name    : GlobalTheory.AdForm.clsPinD_of_famCol
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:08:14.961546+00:00
-- url     : https://prove2.me/theorems/1dbce143-8329-5b46-8361-285cad576b5b
-- title:
--   Ad Form: cls Pin D of fam Col
-- statement:
--   The Ad Form construction uses the cls Pin D of fam Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueFamilyTopRow.lean#L18-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueFamilyTopRow.lean#L18-L88

import Mathlib
import Definitions.hex_6b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FamCol
import Definitions.hex_a0.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNonzeroJetScaleTrueColumnsStatement
import Definitions.hex_07.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTranslatesOfValuesFramesStatement
import Definitions.hex_87.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsRealDataSpecStatement
import Definitions.hex_26.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KernelPartLawsOfColumnPinsStatement
import Definitions.hex_6f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLastPeriodClassDataOfLastStepStatement
import Definitions.hex_b1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRowFormReadingLevelFormLastSpaceStatement
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueFamilyTopRow
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.MiS GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdForm
set_option maxHeartbeats 2000000

theorem GlobalTheory.AdForm.clsPinD_of_famCol : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {L : SizeData₂ (I.rec7 l Z)} {hT : GatTies (I.rec7 l Z)} {Gi : Formalism.MainNotions.G.Inst (I.rec7 l Z) L} {Gl : Formalism.MainNotions.G.LatInst (I.rec7 l Z)} {Kc : Formalism.MainNotions.G.Consts} {Yd : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Yd cX} (W : RealPack ex) (u : (I.rec7 l Z).what₂.Word) (f : FamCh W u), TrueW W → TwStd W → TopReadAt W u f.j f.g.bT → f.RowOK → FamCol f → ClsPinD f.t := by sorry
