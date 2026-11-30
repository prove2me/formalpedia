-- Prove2me | Theorems.hex_31.hex_c2.Thm_GlobalTheory_GelfValSym_tot_swap
-- name    : GlobalTheory.GelfValSym.tot_swap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:47:43.131873+00:00
-- url     : https://prove2.me/theorems/31c20620-7d84-5566-95fd-b3c1988414b3
-- title:
--   Gelf Val Sym: tot swap
-- statement:
--   The Gelf Val Sym construction uses the tot swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L147-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L147-L159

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

theorem GlobalTheory.GelfValSym.tot_swap {n : ℕ} (l : Fin n → ℂ) (p q : Fin n) (hpq : q.val = p.val + 1) (k : ℕ) :
    ∑ a, ∑ b, (Formalism.REAL.Amat (l ∘ Equiv.swap p q) ^ k) a b = ∑ a, ∑ b, (Formalism.REAL.Amat l ^ k) a b := by sorry
