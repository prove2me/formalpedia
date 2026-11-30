-- Prove2me | solution 1 for P2M_GlobalTheory_T_tsum_setIntegral_prod_eq_zero_of_inner__53ff8c015259
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:05.760593+00:00
-- url     : https://prove2.me/submissions/7384d604-8711-4166-9fb6-ba70fb072635

import Mathlib
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumSetIntegralProdEqZeroOfInner
import Mathlib
import Definitions.hex_6a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumSetIntegralProdEqZeroOfInnerStatement
import Theorems.hex_1d.hex_d8.Thm_GlobalTheory_tsum_setIntegral_prod_eq_zero_of_inner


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
theorem _root_.solution : ∀ {G X : Type} [MeasurableSpace G], Countable X → ∀ (ν : Measure G), SFinite ν → ∀ (𝓖 : Set G) (H : X → G × G → ℂ), (∀ x, AEStronglyMeasurable (H x) (ν.prod ν)) → ∫⁻ g₁ in 𝓖, ∫⁻ g₂ in 𝓖, ∑' x, ‖H x (g₁, g₂)‖ₑ ∂ν ∂ν ≠ ⊤ → (∀ g₂, ∑' x, ∫⁻ g₁ in 𝓖, ‖H x (g₁, g₂)‖ₑ ∂ν ≠ ⊤ → ∑' x, ∫ g₁ in 𝓖, H x (g₁, g₂) ∂ν = 0) → ∑' x, ∫ p in 𝓖 ×ˢ 𝓖, H x p ∂(ν.prod ν) = 0 := by
  first | exact @GlobalTheory.tsum_setIntegral_prod_eq_zero_of_inner | exact GlobalTheory.tsum_setIntegral_prod_eq_zero_of_inner | (intros; apply GlobalTheory.tsum_setIntegral_prod_eq_zero_of_inner <;> assumption)
end _root_.GlobalTheory.T
