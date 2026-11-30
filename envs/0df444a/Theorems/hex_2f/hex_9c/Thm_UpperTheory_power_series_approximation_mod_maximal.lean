-- Prove2me | Theorems.hex_2f.hex_9c.Thm_UpperTheory_power_series_approximation_mod_maximal
-- name    : UpperTheory.power_series_approximation_mod_maximal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:32:42.913021+00:00
-- url     : https://prove2.me/theorems/2f9c9a5a-81f3-530d-a01e-287723261894
-- title:
--   Upper Theory: power series approximation mod maximal
-- statement:
--   The Upper Theory construction uses the power series approximation mod maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PowerSeriesApproximationModMaximal.lean#L81-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/PowerSeriesApproximationModMaximal.lean#L81-L107

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_cd.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemSpanVariable
import Definitions.hex_a9.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PowerSeriesApproximationModMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg

theorem UpperTheory.power_series_approximation_mod_maximal :
    ∀ (O E : Type) [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E] (R : Type) [CommRing R] [Algebra O R] (n : ℕ) (φ : R →ₐ[O] MvPowerSeries (Fin n) E) (t : Fin n → R) (c : O), c ≠ 0 → (∀ i, φ (t i) - c • MvPowerSeries.X i ∈ maximalIdeal (MvPowerSeries (Fin n) E) ^ 2) → ∀ (N : ℕ) (f : MvPowerSeries (Fin n) E), ∃ (a : R) (e : O), e ≠ 0 ∧ e • f - φ a ∈ maximalIdeal (MvPowerSeries (Fin n) E) ^ N := by sorry
