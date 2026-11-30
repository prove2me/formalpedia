-- Prove2me | Theorems.hex_28.hex_28.Thm_GlobalTheory_Dec_FormF_Eab_conj
-- name    : GlobalTheory.Dec.FormF.Eab_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:42:37.47514+00:00
-- url     : https://prove2.me/theorems/2828918c-ef18-5326-92d6-d966c3eed062
-- title:
--   Form F: Eab conj
-- statement:
--   The Form F construction uses the Eab conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceTransposePow.lean#L316-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceTransposePow.lean#L316-L325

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

theorem GlobalTheory.Dec.FormF.Eab_conj (ε : Fin n → Bool) (a b : Fin n) (f : Matrix (Fin n) (Fin n) ℂ → ℂ) (c : ℂ) (g : Matrix (Fin n) (Fin n) ℂ) :
    Eab ε a b (fun x => c * f (x.map star)) g =
      -((Formalism.REAL.sgn ε a b : ℝ) : ℂ) * c * Eab ε b a f (g.map star) := by sorry
