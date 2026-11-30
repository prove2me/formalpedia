-- Prove2me | Theorems.hex_12.hex_df.Thm_GlobalTheory_GelfValSym_amat_add_const
-- name    : GlobalTheory.GelfValSym.amat_add_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:47:44.435435+00:00
-- url     : https://prove2.me/theorems/12dfdedf-daf3-5588-8dba-e52a3be2b7e1
-- title:
--   Gelf Val Sym: amat add const
-- statement:
--   The Gelf Val Sym construction uses the amat add const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L12-L17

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

theorem GlobalTheory.GelfValSym.amat_add_const {n : ℕ} (l : Fin n → ℂ) (t : ℂ) :
    Formalism.REAL.Amat (fun a => l a + t) = Formalism.REAL.Amat l + t • (1 : Matrix (Fin n) (Fin n) ℂ) := by sorry
