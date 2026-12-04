-- Prove2me | Theorems.hex_0f.hex_d6.Thm_GlobalTheory_TypeSum_KAvgRank_sigma_kAvg
-- name    : GlobalTheory.TypeSum.KAvgRank.sigma_kAvg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:12.697269+00:00
-- url     : https://prove2.me/theorems/0fd6277f-00d1-5fff-b1fd-edc83c670eb8
-- title:
--   KAvg Rank: sigma k Avg
-- statement:
--   The KAvg Rank construction uses the sigma k Avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompactAverageKFiniteFiniteRank.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompactAverageKFiniteFiniteRank.lean#L15-L19

import Mathlib
import Definitions.hex_81.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerKAvgNeZero
import Definitions.hex_dd.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalOfBoundedKorbitDimensionStatement
import Definitions.hex_e7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactAverageKFiniteFiniteRank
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
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.KAvgRank
open GlobalTheory.TypeSum.KCoef
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem GlobalTheory.TypeSum.KAvgRank.sigma_kAvg (hσ : IsURepOn (UJset ε) σ) {e : KG ε → ℂ} (he : Continuous e) (k₀ : KG ε) (w : H) :
    σ (toMK k₀) (kAvg ε σ e w) = kAvg ε σ (fun k => e (k₀⁻¹ * k)) w := by sorry
