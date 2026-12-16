-- Prove2me | Theorems.hex_3a.hex_d8.Thm_GlobalTheory_SiegelCone_tailForm_apply
-- name    : GlobalTheory.SiegelCone.tailForm_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:56:38.682824+00:00
-- url     : https://prove2.me/theorems/3ad863fc-49ae-5a66-95a4-2de0aee80795
-- title:
--   Siegel Cone: tail Form apply
-- statement:
--   The Siegel Cone construction uses the tail Form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelGramMemConeIntegerSquares.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelGramMemConeIntegerSquares.lean#L66-L71

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_86.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetSquaresConeOfCompactPosDefStatement
import Definitions.hex_e8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelGramMemConeIntegerSquares
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.SiegelCone.tailForm_apply {n : ℕ} (k : Fin n) (u : Matrix (Fin n) (Fin n) ℝ) (a b : Tail k) :
    tailForm k u a b = ∑ m : Fin n, if k ≤ m then ((4 : ℝ) ^ (m : ℕ))⁻¹ * u m a.1 * u m b.1 else 0 := by sorry
