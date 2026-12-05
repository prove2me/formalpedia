-- Prove2me | Theorems.hex_08.hex_e0.Thm_GlobalTheory_SteepMult_TLie_isKLieAct_tAct
-- name    : GlobalTheory.SteepMult.TLie.isKLieAct_tAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:19:58.425484+00:00
-- url     : https://prove2.me/theorems/08e09b98-f3b5-5ec7-a299-2153537c2440
-- title:
--   TLie: is KLie Act t Act
-- statement:
--   The TLie construction uses the is KLie Act t Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorActionIsLieAction.lean#L114-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorActionIsLieAction.lean#L114-L140

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.TLie
variable {R S : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.SteepMult.TLie.isKLieAct_tAct (R S k : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (h : IsKLieAct actW) : IsKLieAct (tAct k actW) := by sorry
