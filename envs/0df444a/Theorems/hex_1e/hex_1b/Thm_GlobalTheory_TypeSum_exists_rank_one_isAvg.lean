-- Prove2me | Theorems.hex_1e.hex_1b.Thm_GlobalTheory_TypeSum_exists_rank_one_isAvg
-- name    : GlobalTheory.TypeSum.exists_rank_one_isAvg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:51:16.210794+00:00
-- url     : https://prove2.me/theorems/1e1b9f56-ab40-58c1-8323-dec6216c8b36
-- title:
--   Type Sum: exists rank one is Avg
-- statement:
--   The Type Sum construction uses the exists rank one is Avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRankOneIsAvg.lean#L28-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRankOneIsAvg.lean#L28-L79

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_a5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAvgClosure
import Definitions.hex_81.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerKAvgNeZero
import Definitions.hex_e0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactAverageKFiniteFiniteRankStatement
import Definitions.hex_9d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRankOneIsAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum

theorem GlobalTheory.TypeSum.exists_rank_one_isAvg : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mx n → (H →L[ℂ] H)), Std ε σ → ∃ a c : H, a ≠ 0 ∧ c ≠ 0 ∧ IsKFin ε σ a ∧ IsKFin ε σ c ∧ IsAvg ε σ (fun w => ⟪c, w⟫_ℂ • a) := by sorry
