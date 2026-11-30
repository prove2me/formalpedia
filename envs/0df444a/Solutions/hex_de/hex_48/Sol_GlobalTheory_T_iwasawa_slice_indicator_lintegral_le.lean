-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_slice_indicator_lintegral_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:14:14.514145+00:00
-- url     : https://prove2.me/submissions/67229a1a-6f2a-442b-99ad-efd5a8a70dc7

import Mathlib
import Definitions.hex_5e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaSliceIndicatorLintegralLe
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaSliceIndicatorLintegralLeStatement
import Theorems.hex_ba.hex_d9.Thm_GlobalTheory_iwasawa_slice_lintegral_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul₂ G] (N M K : Subgroup G) (μN μM μK : Measure G) [SFinite μN] [SFinite μM] [SFinite μK] (δ : G → ENNReal) (κ : G → G) (D DN DM : Set G), Measurable δ → Measurable κ → MeasurableSet DN → MeasurableSet DM → μN (N : Set G)ᶜ = 0 → μM (M : Set G)ᶜ = 0 → μK (K : Set G)ᶜ = 0 → μK Set.univ = 1 → (∀ k ∈ K, κ k ∈ K ⊓ M) → (∀ l ∈ K ⊓ M, μM.map (fun g => g * l) = μM) → (∀ l ∈ K ⊓ M, ∀ m ∈ M, δ (m * l) = δ m) → (∀ u ∈ N, ∀ m ∈ M, ∀ k ∈ K, u * m * k ∈ D → u ∈ DN ∧ m * κ k ∈ DM) → ∫⁻ u, ∫⁻ m, δ m * ∫⁻ k, D.indicator (1 : G → ENNReal) (u * m * k) ∂μK ∂μM ∂μN ≤ μN DN * ∫⁻ m in DM, δ m ∂μM := by
  first | exact @GlobalTheory.iwasawa_slice_lintegral_le | exact GlobalTheory.iwasawa_slice_lintegral_le | (intros; apply GlobalTheory.iwasawa_slice_lintegral_le <;> assumption)
end _root_.GlobalTheory.T
