-- Prove2me | Theorems.hex_47.hex_c9.Thm_GlobalTheory_ExpTie_Asm_hasExpBound_at
-- name    : GlobalTheory.ExpTie.Asm.hasExpBound_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T07:10:28.541702+00:00
-- url     : https://prove2.me/theorems/47c95261-0526-5a27-a33f-732a1c87e512
-- title:
--   Asm: has Exp Bound at
-- statement:
--   The Asm construction uses the has Exp Bound at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpansionOfNumericsModel.lean#L50-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpansionOfNumericsModel.lean#L50-L76

import Mathlib
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SumExpSt
import Definitions.hex_84.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimePowerLatticeInclusionOfLocalModelsStatement
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentDatumLeOfPrimePowerLatticeInclusionStatement
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentOfRecordVsFormulas
import Definitions.hex_f8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExponentLogLeOfCut
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_06.hex_17.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExcSet
import Definitions.hex_ad.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionOfNumericsModel
import Theorems.hex_6b.hex_06.Thm_Formalism_CohomologicalDescent_Down_hD
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpTie GlobalTheory.ExpTie.Asm
open Formalism.L2.Indef Formalism.L2.Indef.Tree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ} (p : PtAt ex Csz)
open Classical

theorem GlobalTheory.ExpTie.Asm.hasExpBound_at (hcut : Formalism.CohomologicalDescent.E.ExCut) {c : OnConst} (O : Obj p c)
    (hm : O.m = (D.R.m : ℝ)) (hx : O.x = L.sc.x) (heps : O.eps = L.sc.eps) (hT2 : O.T2 = D.host.T2.card)
    (Pj : Fin D.R.m → Par) (Wj : Fin D.R.m → Wts D.what₂.Tau) (hD : ∀ j, Dict L j (Pj j) (Wj j))
    (hN : ∀ j, NumOk (Pj j) (Wj j))
    (hS : ∀ j t w, LIncl (blk p j t) (lvlL p) (subZ p j t) w ((Wj j).JA (Pj j) (Formalism.EigenvalueLevelCeiling.plc w)))
    (hM : ∀ j, ∀ w ∈ p.R.twPl, (Wj j).WRange (Pj j) (Formalism.EigenvalueLevelCeiling.plc w) → ModelAt p j (Pj j) (Wj j) w) (C CH : ℝ) :
    HasExpBound ((R2 p).num (F2 p) C CH) O := by sorry
