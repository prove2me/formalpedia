-- Prove2me | Theorems.hex_2a.hex_cd.Thm_UpperTheory_integral_mvExp_sum_logS_of_odd_period
-- name    : UpperTheory.integral_mvExp_sum_logS_of_odd_period
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:20:37.796246+00:00
-- url     : https://prove2.me/theorems/2acd7460-06be-5387-9b74-11eef81edd78
-- title:
--   Upper Theory: integral mv Exp sum log S of odd period
-- statement:
--   The Upper Theory construction uses the integral mv Exp sum log S of odd period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/IntegralMvExpSumLogSOfOddPeriod.lean#L256-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/IntegralMvExpSumLogSOfOddPeriod.lean#L256-L394

import Mathlib
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_7d.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementE
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_90.hex_a1.Def_Formalism_GaussJetBounds_GaussJetProofs_Transfer
import Definitions.hex_2d.hex_a7.Def_Development_AutomorphicArithmetic_OrbitLabellings_IntegralMvExpSumLogSOfOddPeriod
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.G2 Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (OwOK TrDual phFF thetaS NormRel)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob at1 lgF)
open MvPowerSeries Formalism.L2.Th1.D UpperTheory.G2.ConjugatePartitionShape
open Formalism.InvariantFactorPaths.G7 (Simeq)
open Formalism.DworkPowerSeriesWeights (Integral mvExp)

theorem UpperTheory.integral_mvExp_sum_logS_of_odd_period :
    ∀ (p : ℕ) [Fact p.Prime] (g2 g3 s2 ε : MaximalUnramifiedExtension p) (σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p) (F : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension p)),
    (5 ≤ p ∧ ‖g2‖ ≤ 1 ∧ ‖g3‖ ≤ 1 ∧ ‖ε‖ = 1 ∧ (∀ n, ‖PowerSeries.coeff n (thetaS p g2 g3 ε)‖ ≤ 1) ∧
      UnrOK (MaximalUnramifiedExtension p) p σ ∧ IsLawOfLog p F ∧ ∀ α : MaximalUnramifiedExtension p, ‖α‖ = 1 → σ (σ α) = α → NormRel p σ (phFF p g2 g3 s2 ε) α) →
     ∀ (i : ℕ) [NeZero i], Odd i → ∀ om : Fin i → MaximalUnramifiedExtension p,
    OwOK (2 * i) σ om (fun r => σ^[i] (om r)) → TrDual (2 * i) σ om (fun r => σ^[i] (om r)) →
    ∀ (Lt β : Type) [Fintype Lt] [Fintype β] [DecidableEq Lt] [DecidableEq β] (pos : Lt → ℕ → Lt), IsPos i pos →
    ∀ (R : Finset Lt) (Θ : MvPowerSeries (({r // r ∈ R} × Fin i) × β) ℂ_[p]),
    Formalism.DworkPowerSeriesWeights.Integral (Formalism.DworkPowerSeriesWeights.mvExp (∑ e : ({r // r ∈ R} × Fin i) × β,
              at1 e (PowerSeries.map (MaximalUnramifiedExtension p).subtype (phFF p g2 g3 s2 ε)) : MvPowerSeries (({r // r ∈ R} × Fin i) × β) ℂ_[p]) *
      (MvPowerSeries.subst (fun e : ({r // r ∈ R} × Fin i) × β => (at1 e (lgF ℂ_[p] p) : MvPowerSeries (({r // r ∈ R} × Fin i) × β) ℂ_[p])) Θ :
        MvPowerSeries (({r // r ∈ R} × Fin i) × β) ℂ_[p])) →
    ∀ (ep : ℂ_[p]) (Th : MvPowerSeries (Lt × β) ℂ_[p]), ‖ep‖ = 1 →
    (MvPowerSeries.subst (fun v : Lt × β => (MvPowerSeries.C ep * MvPowerSeries.X v : MvPowerSeries (Lt × β) ℂ_[p])) Th : MvPowerSeries (Lt × β) ℂ_[p]) =
      MvPowerSeries.subst (fun e : ({r // r ∈ R} × Fin i) × β => linS (MaximalUnramifiedExtension p).subtype σ i pos (σ^[i] (om e.1.2)) e.1.1.1 e.2) Θ →
    HasThetaProductForm p i pos Th := by sorry
