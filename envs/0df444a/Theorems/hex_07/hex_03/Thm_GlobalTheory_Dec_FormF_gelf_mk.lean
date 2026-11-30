-- Prove2me | Theorems.hex_07.hex_03.Thm_GlobalTheory_Dec_FormF_gelf_mk
-- name    : GlobalTheory.Dec.FormF.gelf_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:42:43.053537+00:00
-- url     : https://prove2.me/theorems/0703bd01-8b18-5274-8689-063d4178b777
-- title:
--   Form F: gelf mk
-- statement:
--   The Form F construction uses the gelf mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceTransposePow.lean#L240-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceTransposePow.lean#L240-L251

import Mathlib
import Definitions.hex_5f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScalarOfMultOne
import Definitions.hex_b5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothAddSmul
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_0e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceTransposePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.FormF
variable {n : ℕ}
open GlobalTheory.CapelliCentral

theorem GlobalTheory.Dec.FormF.gelf_mk {ε : Fin n → Bool} {χ : Fin n → ℂ} {f : Matrix (Fin n) (Fin n) ℂ → ℂ} (h : IsZEigen ε χ f) (k : ℕ) :
    (∑ c, (Matrix.of (eabEnd ε ℂ) ^ k) c c) (mk f h.1) = gelfVal χ k • mk f h.1 := by sorry
