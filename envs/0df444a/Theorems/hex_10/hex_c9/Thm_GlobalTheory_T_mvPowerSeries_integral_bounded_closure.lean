-- Prove2me | Theorems.hex_10.hex_c9.Thm_GlobalTheory_T_mvPowerSeries_integral_bounded_closure
-- name    : GlobalTheory.T.mvPowerSeries_integral_bounded_closure
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:09:27.536618+00:00
-- url     : https://prove2.me/theorems/10c9b909-f8be-479c-8ad7-98093137067d
-- title:
--   T: mv Power Series integral bounded closure
-- statement:
--   The T construction uses the mv Power Series integral bounded closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosureStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosureStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_15.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mvPowerSeries_integral_bounded_closure : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (σ : Type), (∀ S T : MvPowerSeries σ K, Intg S → Intg T → Intg (S + T) ∧ Intg (S - T) ∧ Intg (S * T)) ∧ (∀ S T : MvPowerSeries σ K, Bdd S → Bdd T → Bdd (S + T) ∧ Bdd (S - T) ∧ Bdd (S * T)) ∧ (∀ (S : MvPowerSeries σ K) (n : ℕ), (Intg S → Intg (S ^ n)) ∧ (Bdd S → Bdd (S ^ n)) ∧ (Intg S → Bdd S)) ∧ (∀ a : K, Bdd (MvPowerSeries.C a : MvPowerSeries σ K) ∧ (‖a‖ ≤ 1 → Intg (MvPowerSeries.C a : MvPowerSeries σ K)) ∧ (‖a‖ < 1 → Small (MvPowerSeries.C a : MvPowerSeries σ K))) ∧ (∀ i : σ, Small (MvPowerSeries.X i : MvPowerSeries σ K)) ∧ (∀ (ι : Type) (t : Finset ι) (f : ι → MvPowerSeries σ K), ((∀ i ∈ t, Intg (f i)) → Intg (∏ i ∈ t, f i) ∧ Intg (∑ i ∈ t, f i)) ∧ ((∀ i ∈ t, Bdd (f i)) → Bdd (∏ i ∈ t, f i) ∧ Bdd (∑ i ∈ t, f i))) ∧ (∀ (ρ : Type) [Fintype ρ] (a : ρ → MvPowerSeries σ K) (S : MvPowerSeries ρ K), (∀ j, Intg (a j)) → (∀ j, MvPowerSeries.constantCoeff (a j) = 0) → (Intg S → Intg (MvPowerSeries.subst a S)) ∧ (Bdd S → Bdd (MvPowerSeries.subst a S))) ∧ (∀ (a : MvPowerSeries σ K) (f : PowerSeries K), Intg a → MvPowerSeries.constantCoeff a = 0 → (Intg f → Intg (f.subst a)) ∧ (Bdd f → Bdd (f.subst a))) ∧ (∀ (k ι : Type) [CommRing k] (φ : k →+* K) (a : ι → MvPowerSeries σ K) (A : MvPolynomial ι k), (∀ j, Bdd (a j)) → Bdd (MvPolynomial.eval₂ ((MvPowerSeries.C : K →+* MvPowerSeries σ K).comp φ) a A)) ∧ (∀ f : PowerSeries K, (Intg f ↔ ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) ∧ (Bdd f ↔ ∃ C : ℝ, ∀ n, ‖PowerSeries.coeff n f‖ ≤ C)) := by sorry
