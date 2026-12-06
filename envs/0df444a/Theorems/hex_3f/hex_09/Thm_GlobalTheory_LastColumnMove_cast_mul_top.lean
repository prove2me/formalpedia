-- Prove2me | Theorems.hex_3f.hex_09.Thm_GlobalTheory_LastColumnMove_cast_mul_top
-- name    : GlobalTheory.LastColumnMove.cast_mul_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:49:26.895077+00:00
-- url     : https://prove2.me/theorems/3f097ec9-1f40-5e5a-862e-3e47e0564fe0
-- title:
--   Last Column Move: cast mul top
-- statement:
--   The Last Column Move construction uses the cast mul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColMapVUpdateLast.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColMapVUpdateLast.lean#L36-L38

import Mathlib
import Definitions.hex_bc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftTheta
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_04.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColMapVUpdateLast
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.LastVertexInv
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.LastColumnMove
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}

theorem GlobalTheory.LastColumnMove.cast_mul_top {a b : ℕ} (h : a = b) (x : ∀ j, FinPt G (.top j)) (p : FinPt G (.top a)) :
    (h ▸ (x a * p) : FinPt G (.top b)) = x b * (h ▸ p : FinPt G (.top b)) := by sorry
