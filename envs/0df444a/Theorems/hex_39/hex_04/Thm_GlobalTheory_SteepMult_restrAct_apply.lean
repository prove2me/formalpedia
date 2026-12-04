-- Prove2me | Theorems.hex_39.hex_04.Thm_GlobalTheory_SteepMult_restrAct_apply
-- name    : GlobalTheory.SteepMult.restrAct_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:19:17.643327+00:00
-- url     : https://prove2.me/theorems/39044c0f-feb5-5ee2-a3fe-6fbd06c43562
-- title:
--   Steep Mult: restr Act apply
-- statement:
--   The Steep Mult construction uses the restr Act apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrActApply.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrActApply.lean#L96-L97

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.SteepMult
variable {R S : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.SteepMult.restrAct_apply (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V) (hN : KStable act N) (Z : Mat R S)
    (x : N) : (restrAct act N hN Z x : V) = act (kpart Z) x := by sorry
