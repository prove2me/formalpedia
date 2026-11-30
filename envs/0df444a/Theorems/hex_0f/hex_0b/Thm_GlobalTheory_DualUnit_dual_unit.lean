-- Prove2me | Theorems.hex_0f.hex_0b.Thm_GlobalTheory_DualUnit_dual_unit
-- name    : GlobalTheory.DualUnit.dual_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:14.328847+00:00
-- url     : https://prove2.me/theorems/0f0b9d42-b10e-4fe6-a6ee-ae97b37b3328
-- title:
--   Dual Unit: dual unit
-- statement:
--   The Dual Unit construction uses the dual unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimultaneousUnitsModN.lean#L103-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimultaneousUnitsModN.lean#L103-L117

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_89.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimultaneousUnitsModN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.DualUnit

theorem GlobalTheory.DualUnit.dual_unit : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ), 0 < N →
    ∀ T₁ T₂ : 𝓞 E →+ ℤ, (∀ c, T₁ (H.bar c) = - T₁ c) → (∀ c, T₂ (H.bar c) = - T₂ c) →
    (∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T₁ (c * d)) → ∃ b : 𝓞 E, c = N • b) →
    (∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T₂ (c * d)) → ∃ b : 𝓞 E, c = N • b) →
    ∃ μ ν : 𝓞 E, (∃ b : 𝓞 E, μ * ν - 1 = N • b) ∧ (∃ b : 𝓞 E, H.bar μ - μ = N • b) ∧
      ∀ c : 𝓞 E, (N : ℤ) ∣ T₁ (μ * c) - T₂ c := by sorry
