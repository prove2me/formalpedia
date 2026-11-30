-- Prove2me | Theorems.hex_24.hex_98.Thm_Formalism_MainNotions_LeviCoordinates_cnd_pointG
-- name    : Formalism.MainNotions.LeviCoordinates.cnd_pointG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:27:20.944688+00:00
-- url     : https://prove2.me/theorems/2498c055-7922-434b-9d7a-6c43abd32e12
-- title:
--   Levi Coordinates: cnd point G
-- statement:
--   The Levi Coordinates construction uses the cnd point G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndDiamOfProved.lean#L44-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndDiamOfProved.lean#L44-L74

import Definitions.hex_f3.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfKnown
import Definitions.hex_38.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfProved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (P0 b1 Ydat)

theorem Formalism.MainNotions.LeviCoordinates.cnd_pointG (Cd : ℝ) (hCd : 1 ≤ Cd) : ∃ C₁₀ : ℝ, 1 ≤ C₁₀ ∧ ∀ (n q f : ℕ) (rd g b τ₁ τs ρ Kxx Bs D volG volK : ℝ),
    1 ≤ n → 1 ≤ q → q ^ 2 ≤ n → 1 ≤ f → 1 ≤ rd → 1 ≤ g → 2 ≤ b → 0 < τ₁ → τ₁ < τs →
    τs ≤ Ydat n f rd g b ^ (-(C₁₀ * (q : ℝ))) → 0 ≤ D → 0 < volK → 0 ≤ volG → 0 ≤ ρ →
    ρ ≤ Cd * (n : ℝ) ^ 2 * (f : ℝ) * g * rd * (2 * τ₁) ^ (1 / (q : ℝ)) →
    Kxx ≤ (Cd * ρ * (n : ℝ) ^ 2 * (f : ℝ) * b1 n q f b) ^ (2 * P0 n q f) * Bs →
    Bs ≤ D * volK⁻¹ * (Cd * (n : ℝ) ^ 2 * b1 n q f b) ^ (n ^ 2 * f) * (Cd / τ₁) ^ (4 * n ^ 2 * f) →
    volG / volK ≤ Ydat n f rd g b ^ (Cd * (n : ℝ) ^ 2 * (f : ℝ)) →
    volG * Kxx ≤ D * Real.exp (-((n : ℝ) ^ 2 * (f : ℝ))) := by sorry
