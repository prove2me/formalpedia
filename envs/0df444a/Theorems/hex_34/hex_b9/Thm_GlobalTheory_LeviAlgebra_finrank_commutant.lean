-- Prove2me | Theorems.hex_34.hex_b9.Thm_GlobalTheory_LeviAlgebra_finrank_commutant
-- name    : GlobalTheory.LeviAlgebra.finrank_commutant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:00.618186+00:00
-- url     : https://prove2.me/theorems/34b94ef9-d49e-55e1-ab9d-df03e2ce617c
-- title:
--   Levi Algebra: finrank commutant
-- statement:
--   The Levi Algebra construction uses the finrank commutant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebraIsotropicFlagSelfAdjointLevi.lean#L35-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAlgebraIsotropicFlagSelfAdjointLevi.lean#L35-L59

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

theorem GlobalTheory.LeviAlgebra.finrank_commutant {ι : Type} [Fintype ι] (e : ι → Matrix (Fin n) (Fin n) ℂ)
    (he : CompleteOrthogonalIdempotents e) :
    (Module.finrank ℂ (commutant e) : ℂ) = ∑ k, (e k).trace ^ 2 := by sorry
