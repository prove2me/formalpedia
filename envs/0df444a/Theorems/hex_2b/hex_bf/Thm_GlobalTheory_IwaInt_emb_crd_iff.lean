-- Prove2me | Theorems.hex_2b.hex_bf.Thm_GlobalTheory_IwaInt_emb_crd_iff
-- name    : GlobalTheory.IwaInt.emb_crd_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:46:57.257056+00:00
-- url     : https://prove2.me/theorems/2bbfc66e-a65f-5d5e-8be0-3d0d716c18c1
-- title:
--   Iwa Int: emb crd iff
-- statement:
--   The Iwa Int construction uses the emb crd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InstSecondCountableSub.lean#L50-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InstSecondCountableSub.lean#L50-L68

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
variable {n : ℕ}

theorem GlobalTheory.IwaInt.emb_crd_iff (p : Fin n × Fin n × Bool → Prop) [DecidablePred p] (x : Matrix (Fin n) (Fin n) ℂ) :
    emb p (crd p x) = x ↔ ∀ i j, (¬ p (i, j, false) → (x i j).re = 0) ∧ (¬ p (i, j, true) → (x i j).im = 0) := by sorry
