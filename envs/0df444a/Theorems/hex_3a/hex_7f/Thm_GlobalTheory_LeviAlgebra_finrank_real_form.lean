-- Prove2me | Theorems.hex_3a.hex_7f.Thm_GlobalTheory_LeviAlgebra_finrank_real_form
-- name    : GlobalTheory.LeviAlgebra.finrank_real_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:30:59.469601+00:00
-- url     : https://prove2.me/theorems/3a7f8b1d-e9a7-5eb5-bbf6-7a75c156551a
-- title:
--   Levi Algebra: finrank real form
-- statement:
--   The Levi Algebra construction uses the finrank real form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebraIsotropicFlagSelfAdjointLevi.lean#L124-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebraIsotropicFlagSelfAdjointLevi.lean#L124-L188

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebraIsotropicFlagSelfAdjointLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.LeviAlgebra
variable {n : ℕ}

theorem GlobalTheory.LeviAlgebra.finrank_real_form (ε : Fin n → Bool) (C : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (hC : ∀ X ∈ C, Formalism.REAL.Jm ε * Xᴴ * Formalism.REAL.Jm ε ∈ C) (G : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hG : ∀ X, X ∈ G ↔ X ∈ C ∧ Formalism.REAL.inG ε X) : Module.finrank ℝ G = Module.finrank ℂ C := by sorry
