-- Prove2me | Theorems.hex_14.hex_8f.Thm_Chemotaxis_Paper1_weightedPopulation_inner_spatialGenerator_eq
-- name    : Chemotaxis.Paper1.weightedPopulation_inner_spatialGenerator_eq
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:38.039766+00:00
-- url     : https://prove2.me/theorems/148f81e0-f83e-5932-84b7-3fb794774897
-- title:
--   Conditional whole-line pairing identity for the weighted diffusion and drift operator
-- statement:
--   Fix real numbers $\eta$, $c$ and $t$, denoting the exponential weight, frame speed and observation time. Let $u$ be a real field of time and laboratory position and let $U$ be a real reference profile on $\mathbb R$. Assume $x\mapsto u(t,x+ct)$ and $U$ belong to $C^2(\mathbb R)$. Set $W(x)=e^{\eta x}(u(t,x+ct)-U(x))$ and assume $W^2$ and $(W')^2$ are Lebesgue integrable, with primes denoting spatial derivatives. Let $Z$, $X$ and $A$ belong to real $L^2(\mathbb R)$ with Lebesgue measure and agree almost everywhere with $W$, $W'$ and $W''+(c-2\eta)W'+(\eta^2-c\eta)W$, respectively.
--
--   Under these conditions the pairing satisfies
--   $$
--   \langle Z,A\rangle_{L^2}=-\|X\|_{L^2}^2+(\eta^2-c\eta)\|Z\|_{L^2}^2,
--   $$
--   where $\langle\cdot,\cdot\rangle_{L^2}$ and $\|\cdot\|_{L^2}$ are the real whole-line inner product and norm.
--
--   The identity isolates the negative squared derivative norm and the zeroth-order contribution to the spatial energy pairing. The first-order drift has no contribution to that pairing.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGeneratorPairing.lean, lines 20-166, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ce.hex_76.Def_Chemotaxis_Paper1_Theorem12WeightedEnergy
import Definitions.hex_df.hex_7e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTime
import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.weightedPopulation_inner_spatialGenerator_eq
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {Z X A : WholeLineRealL2}
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hU2 : ContDiff ℝ 2 U)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u t x - U x| ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hZrep : ((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      weightedPopulation eta (coMovingPath c u) U t)
    (hXrep : ((X : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      weightedPopulationX eta (coMovingPath c u) U t)
    (hArep : ((A : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x +
          (c - 2 * eta) *
            weightedPopulationX eta (coMovingPath c u) U t x +
          (eta ^ 2 - c * eta) *
            weightedPopulation eta (coMovingPath c u) U t x) :
    ⟪Z, A⟫ = -‖X‖ ^ 2 + (eta ^ 2 - c * eta) * ‖Z‖ ^ 2 := by sorry
