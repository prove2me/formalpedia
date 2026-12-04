-- Prove2me | Theorems.hex_22.hex_85.Thm_GlobalTheory_ColAction_mem_symplecticGroup_of_sympl
-- name    : GlobalTheory.ColAction.mem_symplecticGroup_of_sympl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:06:27.80536+00:00
-- url     : https://prove2.me/theorems/22855f54-fea6-51bb-ac7a-b093a738a16d
-- title:
--   Col Action: mem symplectic Group of sympl
-- statement:
--   The Col Action construction uses the mem symplectic Group of sympl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousSymplecticHomOfIndefiniteUnitary.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousSymplecticHomOfIndefiniteUnitary.lean#L16-L25

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_63.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousSymplecticHomOfIndefiniteUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
noncomputable section
open GlobalTheory GlobalTheory.ColAction

theorem GlobalTheory.ColAction.mem_symplecticGroup_of_sympl {l : Type} [Fintype l] [DecidableEq l] (M : Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (h : ∀ u v, sympl (M *ᵥ u) (M *ᵥ v) = sympl u v) : M ∈ Matrix.symplecticGroup l ℝ := by sorry
