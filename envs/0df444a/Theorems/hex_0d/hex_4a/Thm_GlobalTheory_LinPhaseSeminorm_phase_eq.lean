-- Prove2me | Theorems.hex_0d.hex_4a.Thm_GlobalTheory_LinPhaseSeminorm_phase_eq
-- name    : GlobalTheory.LinPhaseSeminorm.phase_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T18:07:19.43996+00:00
-- url     : https://prove2.me/theorems/0d4a1274-007e-4bc3-b9c2-8ce795e63694
-- title:
--   Lin Phase Seminorm: phase eq
-- statement:
--   The Lin Phase Seminorm construction uses the phase eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSeminormSmulLeftLinearPhaseLe.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSeminormSmulLeftLinearPhaseLe.lean#L34-L39

import Mathlib
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormSmulLeftLinearPhaseLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
open Complex
open GlobalTheory GlobalTheory.LinPhaseSeminorm

theorem GlobalTheory.LinPhaseSeminorm.phase_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] ℝ) (c t : ℝ) :
    (fun x : V => Complex.exp (-(2 * Real.pi * Complex.I) * ((t * L x + t ^ 2 * c : ℝ) : ℂ)))
      = phaseLine c t ∘ ⇑L := by sorry
