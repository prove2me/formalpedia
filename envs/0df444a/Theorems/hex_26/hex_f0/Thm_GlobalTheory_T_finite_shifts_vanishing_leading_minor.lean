-- Prove2me | Theorems.hex_26.hex_f0.Thm_GlobalTheory_T_finite_shifts_vanishing_leading_minor
-- name    : GlobalTheory.T.finite_shifts_vanishing_leading_minor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:07:50.820418+00:00
-- url     : https://prove2.me/theorems/26f0d1d5-df4f-5716-8ae6-779dfe601ce6
-- title:
--   T: finite shifts vanishing leading minor
-- statement:
--   The T construction uses the finite shifts vanishing leading minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteShiftsVanishingLeadingMinorStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteShiftsVanishingLeadingMinorStatement.lean#L7-L8

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteShiftsVanishingLeadingMinor
import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_25.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteShiftsVanishingLeadingMinorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_shifts_vanishing_leading_minor : ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ), Set.Finite {s : ℂ | ¬ ∀ (k : ℕ) (hk : k ≤ n), ((B + s • (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0} := by sorry
