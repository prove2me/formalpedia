-- Prove2me | Theorems.hex_08.hex_34.Thm_GlobalTheory_GelfValSym_amat_swap_semiconj
-- name    : GlobalTheory.GelfValSym.amat_swap_semiconj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:47:48.180166+00:00
-- url     : https://prove2.me/theorems/08343846-62c5-5d51-808b-61e28dfa3b68
-- title:
--   Gelf Val Sym: amat swap semiconj
-- statement:
--   The Gelf Val Sym construction uses the amat swap semiconj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L82-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L82-L111

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_be.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.GelfValSym

theorem GlobalTheory.GelfValSym.amat_swap_semiconj {n : ℕ} (l : Fin n → ℂ) (p q : Fin n) (hpq : q.val = p.val + 1)
    (t : ℂ) (ht : t * (l p - l q - 1) = l p - l q) :
    (1 - t • vecMulVec (Pi.single p 1 - Pi.single q 1) (Pi.single p 1 - Pi.single q 1)) * Formalism.REAL.Amat l =
      Formalism.REAL.Amat (l ∘ Equiv.swap p q) *
        (1 - t • vecMulVec (Pi.single p 1 - Pi.single q 1) (Pi.single p 1 - Pi.single q 1)) := by sorry
