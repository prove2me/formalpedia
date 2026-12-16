-- Prove2me | Theorems.hex_39.hex_cf.Thm_GlobalTheory_SiegelCone_tail_sum
-- name    : GlobalTheory.SiegelCone.tail_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:12.371519+00:00
-- url     : https://prove2.me/theorems/39cfbbe1-7621-5d4d-9b76-f5085c9c80e7
-- title:
--   Siegel Cone: tail sum
-- statement:
--   The Siegel Cone construction uses the tail sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelGramMemConeIntegerSquares.lean#L119-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelGramMemConeIntegerSquares.lean#L119-L145

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_86.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetSquaresConeOfCompactPosDefStatement
import Definitions.hex_e8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelGramMemConeIntegerSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh
noncomputable section
open GlobalTheory GlobalTheory.SiegelCone

theorem GlobalTheory.SiegelCone.tail_sum {n : ℕ} (k : Fin n) {u : Matrix (Fin n) (Fin n) ℝ} (hu : u ∈ unip n) (T : Finset (Tail k → ℤ))
    (C : (Tail k → ℤ) → ℝ)
    (hC : tailForm k u = ∑ l ∈ T, C l • vecMulVec (fun i => (l i : ℝ)) (fun i => (l i : ℝ))) (i j : Fin n) :
    ∑ l ∈ T, C l * ((extZ k l i : ℝ) * (extZ k l j : ℝ)) =
      ∑ m : Fin n, if k ≤ m then ((4 : ℝ) ^ (m : ℕ))⁻¹ * u m i * u m j else 0 := by sorry
