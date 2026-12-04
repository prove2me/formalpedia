-- Prove2me | Theorems.hex_03.hex_9a.Thm_GlobalTheory_SteepMult_Filt_word_cons
-- name    : GlobalTheory.SteepMult.Filt.word_cons
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:25:00.609401+00:00
-- url     : https://prove2.me/theorems/039aa813-7c67-5f90-9bcf-b9177fd2eb57
-- title:
--   Filt: word cons
-- statement:
--   The Filt construction uses the word cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStableAndIncreasing.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStableAndIncreasing.lean#L68-L70

import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStableAndIncreasing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Filt
variable {R S : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.SteepMult.Filt.word_cons (act : Mat R S →ₗ[ℂ] Module.End ℂ V) {k : ℕ} (x : NC R S) (g : Fin k → NC R S) :
    word act (Fin.cons x g : Fin (k + 1) → NC R S) = act (eNC x) * word act g := by sorry
