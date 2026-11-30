-- Prove2me | Theorems.hex_3f.hex_6e.Thm_GlobalTheory_T_jumpWindowBlockExponentCondition_of_jumpWindow
-- name    : GlobalTheory.T.jumpWindowBlockExponentCondition_of_jumpWindow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:57:18.589912+00:00
-- url     : https://prove2.me/theorems/3f6e2272-2abb-5f0f-b11a-25e3f74cbb15
-- title:
--   T: jump Window Block Exponent Condition of jump Window
-- statement:
--   The T construction uses the jump Window Block Exponent Condition of jump Window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JumpWindowBlockExponentConditionOfJumpWindowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JumpWindowBlockExponentConditionOfJumpWindowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c2.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpWindowBlockExponentConditionOfJumpWindow
import Definitions.hex_c3.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JumpWindow
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_94.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpWindowBlockExponentConditionOfJumpWindowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jumpWindowBlockExponentCondition_of_jumpWindow : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i) (h₁ : ℕ), D.nd.l i ∉ D.host.small → D.nd.l i ≠ D.host.q → D.nd.l i ≠ D.host.d → D.R.t ≤ h₁ → GlobalTheory.BlockWindow.JumpWindow D i r π h₁ → GlobalTheory.BlockWindow.JointTB D HW F i r π h₁ h₁ (GlobalTheory.HubLoc.cBnum (D.nd.l i) h₁ D.R.t (4 * D.R.n * D.R.nV)) := by sorry
