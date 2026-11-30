-- Prove2me | Theorems.hex_45.hex_2f.Thm_GlobalTheory_fundamentalDomain_integral_unfold_left
-- name    : GlobalTheory.fundamentalDomain_integral_unfold_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:07:47.502808+00:00
-- url     : https://prove2.me/theorems/452fc1ac-7f47-4f4d-9fab-0a5f07d12f25
-- title:
--   Global Theory: fundamental Domain integral unfold left
-- statement:
--   The Global Theory construction uses the fundamental Domain integral unfold left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnfoldTsumIntegralFundamentalDomain.lean#L27-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnfoldTsumIntegralFundamentalDomain.lean#L27-L50

import Mathlib
import Definitions.hex_5a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldTsumIntegralFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [ν.IsHaarMeasure]
    {Γ : Subgroup G} [Countable Γ] {𝓖 : Set G}

theorem GlobalTheory.fundamentalDomain_integral_unfold_left (h𝓖 : IsFundamentalDomain Γ 𝓖 ν) {a b P : G → ℂ}
    (hb : ∀ γ ∈ Γ, ∀ g, b (γ * g) = b g) (hbm : Measurable b) (hPm : Measurable P) (x : G)
    (hfin : ∫⁻ g, ‖P g‖ₑ * ‖a x‖ₑ * ‖b (x * g)‖ₑ ∂ν ≠ ⊤) :
    ∑' γ : Γ, ∫ y in 𝓖, star (a x) * b y * P (x⁻¹ * (γ : G)⁻¹ * y) ∂ν
      = ∫ g, star (a x) * b (x * g) * P g ∂ν := by sorry
