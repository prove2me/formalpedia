-- Prove2me | Theorems.hex_14.hex_03.Thm_GlobalTheory_GelfValSym_coldiff
-- name    : GlobalTheory.GelfValSym.coldiff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:47:47.407102+00:00
-- url     : https://prove2.me/theorems/1403dda6-1603-57c2-ba46-c5a0f9893f1a
-- title:
--   Gelf Val Sym: coldiff
-- statement:
--   The Gelf Val Sym construction uses the coldiff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L45-L66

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

theorem GlobalTheory.GelfValSym.coldiff {n : ℕ} (l : Fin n → ℂ) (p q : Fin n) (hpq : q.val = p.val + 1) (a : Fin n) :
    Formalism.REAL.Amat (l ∘ Equiv.swap p q) a p - Formalism.REAL.Amat (l ∘ Equiv.swap p q) a q =
      if a = p then l q + 1 else if a = q then - l p else 0 := by sorry
