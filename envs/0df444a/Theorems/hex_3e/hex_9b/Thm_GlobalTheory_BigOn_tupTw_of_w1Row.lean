-- Prove2me | Theorems.hex_3e.hex_9b.Thm_GlobalTheory_BigOn_tupTw_of_w1Row
-- name    : GlobalTheory.BigOn.tupTw_of_w1Row
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T06:43:29.705035+00:00
-- url     : https://prove2.me/theorems/3e9b4930-e3f4-52c4-9979-afb3871a272e
-- title:
--   Big On: tup Tw of w1 Row
-- statement:
--   The Big On construction uses the tup Tw of w1 Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPartNonzeroIndexPlacesTwisted.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPartNonzeroIndexPlacesTwisted.lean#L61-L65

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_62.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharacterUpdateOfWeakRealisation
import Definitions.hex_b9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartNonzeroIndexPlacesTwisted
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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
open GlobalTheory.CharRealise
open Formalism.DivisionValues
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ} (p : PtAt ex Csz)

theorem GlobalTheory.BigOn.tupTw_of_w1Row : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : Formalism.MainNotions.G.Inst D L) (Gl : Formalism.MainNotions.G.LatInst D)
    (Kc : Formalism.MainNotions.G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl Kc Y cX) (Csz : ℝ) (p : PtAt ex Csz),
    SingleIndexPlacesAreTwisted p → p.R.toRealDat.tup_tw (F2 p) := by sorry
