-- Prove2me | Theorems.hex_05.hex_cf.Thm_GlobalTheory_GKConjScale_inv_offdiag
-- name    : GlobalTheory.GKConjScale.inv_offdiag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:37:43.250884+00:00
-- url     : https://prove2.me/theorems/05cf9a20-6a14-5432-9b8f-2209d15a4e22
-- title:
--   GKConj Scale: inv offdiag
-- statement:
--   The GKConj Scale construction uses the inv offdiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylCellStabilizerMeasureTwo.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylCellStabilizerMeasureTwo.lean#L40-L44

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_9b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylCellStabilizerMeasureStatement
import Definitions.hex_62.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusConjugationWeylCell
import Definitions.hex_db.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCompactSecondCountable
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_db.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylCellStabilizerMeasureTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory
open GlobalTheory.GKConjScale
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {n : ℕ}

theorem GlobalTheory.GKConjScale.inv_offdiag {σ : L →+* L} (t : GU σ n)
    (ht : ∀ i j, i ≠ j → ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0) (i j : Fin n) (hij : i ≠ j) :
    (((t⁻¹ : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0 := by sorry
