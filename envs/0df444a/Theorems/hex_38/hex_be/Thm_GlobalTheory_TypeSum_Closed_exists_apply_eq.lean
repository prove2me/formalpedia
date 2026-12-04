-- Prove2me | Theorems.hex_38.hex_be.Thm_GlobalTheory_TypeSum_Closed_exists_apply_eq
-- name    : GlobalTheory.TypeSum.Closed.exists_apply_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:05:53.928551+00:00
-- url     : https://prove2.me/theorems/38be05c0-d4f4-547b-8f4a-d0ff67058d39
-- title:
--   Closed: exists apply eq
-- statement:
--   The Closed construction uses the exists apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RankOneOperatorMemOfTranslationAverageClosed.lean#L18-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RankOneOperatorMemOfTranslationAverageClosed.lean#L18-L73

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_a5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAvgClosure
import Definitions.hex_81.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerKAvgNeZero
import Definitions.hex_e7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactAverageKFiniteFiniteRank
import Definitions.hex_9d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRankOneIsAvg
import Definitions.hex_44.hex_66.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RankOneOperatorMemOfTranslationAverageClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.Closed
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem GlobalTheory.TypeSum.Closed.exists_apply_eq (h : Std ε σ) (P : (H → H) → Prop) (a1 : ∀ g ∈ UJset ε, P (σ g))
    (a2 : ∀ T T' : H → H, P T → P T' → P (fun w => T w + T' w) ∧ P (fun w => T (T' w)))
    (a3 : ∀ (c : ℂ) (T : H → H), P T → P (fun w => c • T w))
    (a4 : ∀ e : KG ε → ℂ, KFinFun ε e → P (kAvg ε σ e)) (a5 : P (fun _ => 0))
    {a : H} (ha : a ≠ 0) {v : H} (hv : IsKFin ε σ v) : ∃ T : H → H, P T ∧ T a = v := by sorry
