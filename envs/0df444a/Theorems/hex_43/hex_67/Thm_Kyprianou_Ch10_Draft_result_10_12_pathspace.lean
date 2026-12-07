-- Prove2me | Theorems.hex_43.hex_67.Thm_Kyprianou_Ch10_Draft_result_10_12_pathspace
-- name    : Kyprianou.Ch10.Draft.result_10_12_pathspace
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T17:47:14.8016+00:00
-- url     : https://prove2.me/theorems/43676a38-3825-518e-9746-ecc02fde94ac
-- title:
--   Theorem 10.12 on canonical path space (path-space twin of result_10_12)
-- statement:
--   Path-space twin of Theorem 10.12 (Kyprianou, Chapter 10), stated so that the survival-conditioned law lives on canonical population paths instead of on the abstract sample space. Under the hypotheses of the original theorem — branching, path-Markov and cadlag properties, an identified branching mechanism $T$ with no killing, $\psi(0)=0$, a finite right slope $\rho \ge 0$ at zero, $\psi(\theta)\to\infty$, and Grey's integrability condition at infinity — for every initial mass $x>0$ there is a single probability law $\nu$ on path space $\mathrm{Time}\to\mathrm{Mass}$, a reconstructed process $U$, and the natural-past filtration $F$, such that: the finite-horizon restrictions of $\nu$ are exactly the size-biased laws obtained from the original law by the Doob density $e^{\rho t}Y_t/x$; conditioning the original law on survival beyond time $t+s$ converges, on every finite-time event, to that same size-biased density as $s\to\infty$; the reconstructed paths never hit zero $\nu$-almost surely; and the scaled population $e^{\rho t}Y_t$ is a martingale under the original law with respect to $F$. No $\mathrm{CandidateLaw}$ on the abstract space $\Omega$ is asserted: a canonical space is necessary because the original sample space need not contain surviving paths.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.12; path-space restatement following the platform precedent result_10_12_v2 (82b57164), with the original card's hypotheses kept verbatim.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)

theorem Kyprianou.Ch10.Draft.result_10_12_pathspace :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      Mechanism.psi T 0 = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      Tendsto (fun theta : Time => Mechanism.psi T theta) atTop atTop →
      (∃ a : Time, 0 < a ∧
        (∫⁻ theta in Set.Ici (a : ℝ),
          (if 0 < Mechanism.psi T (Real.toNNReal theta) then
            ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal theta))
           else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
      ∀ x : Time, 0 < x →
        ∃ (ν : Measure (Time → Mass)) (U : (Time → Mass) → Time → Mass)
          (F : Filtration Time m),
          IsProbabilityMeasure ν ∧ (∀ t : Time, Measurable (fun p => U p t)) ∧
          (∀ t : Time, ν.map (fun p => fun s : Iic t => U p s) =
            ((Y.law x).withDensity (populationDensity Y ρ x t)).map
              (fun w => fun s : Iic t => Y.process s.1 w)) ∧
          (∀ (t : Time) (A : Set Ω), MeasurableSet[naturalPast Y t] A →
            Tendsto (fun s : Time => conditional (Y.law x) A
              {w | (t : Mass) + (s : Mass) < extinction Y w}) atTop
              (nhds (((Y.law x).withDensity (populationDensity Y ρ x t)) A))) ∧
          (∀ᵐ p ∂ν, ∀ t : Time, U p t ≠ 0) ∧
          (∀ t : Time, F t = naturalPast Y t) ∧ OriginalLawMartingaleClause Y F ρ x := by
  sorry
