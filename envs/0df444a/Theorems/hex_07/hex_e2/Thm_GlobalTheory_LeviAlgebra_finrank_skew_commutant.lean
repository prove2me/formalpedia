-- Prove2me | Theorems.hex_07.hex_e2.Thm_GlobalTheory_LeviAlgebra_finrank_skew_commutant
-- name    : GlobalTheory.LeviAlgebra.finrank_skew_commutant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:02.587225+00:00
-- url     : https://prove2.me/theorems/07e29c1c-9460-5532-a5ac-387e1e378dd2
-- title:
--   Levi Algebra: finrank skew commutant
-- statement:
--   The Levi Algebra construction uses the finrank skew commutant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebraIsotropicFlagSelfAdjointLevi.lean#L217-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebraIsotropicFlagSelfAdjointLevi.lean#L217-L311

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

theorem GlobalTheory.LeviAlgebra.finrank_skew_commutant (ε : Fin n → Bool) {a : ℕ} (j : Fin a → ℕ)
    (u : Fin a → Matrix (Fin n) (Fin n) ℂ) (hu : OrthogonalIdempotents u) (hH : ∀ i, (u i)ᴴ = u i)
    (hiso : ∀ i k, u i * Formalism.REAL.Jm ε * u k = 0) (htr : ∀ i, (u i).trace = j i)
    (G : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hG : ∀ X, X ∈ G ↔ (∀ i, X * u i = u i * X) ∧ Formalism.REAL.inG ε X) :
    Module.finrank ℝ G = (n - 2 * ∑ i, j i) ^ 2 + 2 * ∑ i, j i ^ 2 := by sorry
