-- Prove2me | Theorems.hex_11.hex_0d.Thm_Chemotaxis_Paper1_frozenElliptic_tendsto_atBot_of_profile_tendsto
-- name    : Chemotaxis.Paper1.frozenElliptic_tendsto_atBot_of_profile_tendsto
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:03.782344+00:00
-- url     : https://prove2.me/theorems/110d17ca-b463-56dd-b2be-537d8a4d73cc
-- title:
--   Conditional transfer of a general left limit under the elliptic resolvent
-- statement:
--   Let $m,\alpha,\gamma,\chi\in\mathbb R$ be chemotaxis parameters with $m,\alpha,\gamma\ge 1$. Here $m$ is the chemotactic flux exponent, $\alpha$ is the reaction exponent, $\gamma$ is the elliptic source exponent, and $\chi$ is the chemotactic coefficient, with no sign restriction. Let $U$ be a bounded continuous real-valued profile on $\mathbb R$ with $U(y)\ge 0$ for every $y\in\mathbb R$. For each observation point $x\in\mathbb R$, define the elliptic response by $V(x)=\frac12\int_{\mathbb R}e^{-|x-y|}U(y)^\gamma\,dy$, where $y$ is the spatial integration variable. Let $L\in\mathbb R$ be the proposed left limit of the profile. Conditional on $U(x)\to L$ as $x\to-\infty$, one has
--   $$
--   \lim_{x\to-\infty}V(x)=L^\gamma.
--   $$
--
--   This result identifies the left far-field value of the elliptic response as the limit of the profile raised to the source exponent.
-- source:
--   Chemotaxis/Paper1/WavePaperStationaryFloor.lean, lines 180-306, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Chemotaxis
open Filter Topology MeasureTheory Real Set

theorem Chemotaxis.Paper1.frozenElliptic_tendsto_atBot_of_profile_tendsto
    (p : CMParams) {U : ℝ → ℝ} {L : ℝ}
    (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_lim : Tendsto U atBot (𝓝 L)) :
    Tendsto (frozenElliptic p U) atBot (𝓝 (L ^ p.γ)) := by sorry
