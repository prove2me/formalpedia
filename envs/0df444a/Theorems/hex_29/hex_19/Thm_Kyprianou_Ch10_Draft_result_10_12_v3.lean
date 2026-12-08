-- Prove2me | Theorems.hex_29.hex_19.Thm_Kyprianou_Ch10_Draft_result_10_12_v3
-- name    : Kyprianou.Ch10.Draft.result_10_12_v3
-- status  : Open
-- author  : @pageman
-- created : 2026-12-08T03:24:36.816312+00:00
-- url     : https://prove2.me/theorems/2919a63b-55e5-5aba-b10e-7040dcdbdb88
-- title:
--   Theorem 10.12 over the Round-21 tilted family (v3)
-- statement:
--   This is the repaired Theorem 10.12 of Kyprianou, Chapter 10, stated over the Round-21 tilted-family interface and over the proved donor $\mathrm{result\_10\_12\_v2}$ (82b57164).
--
--   Let $Y$ be a continuous-state branching process with identified mechanism $T$ and no killing, let $\rho \geq 0$ be the right slope of the mechanism, and assume the mechanism grows at infinity, is Grey at infinity, vanishes at zero, and satisfies the Grey integrability condition at infinity. Then for every initial population $x > 0$ there is a Round-21 tilted family for $Y$ at $\rho$ and $x$, and the canonical path-space conclusion of the donor holds: a probability law on canonical population paths whose finite-horizon restrictions are the density-tilted laws, whose paths never hit zero, whose filtration is the natural past, and under which the scaled population is a martingale under the original law.
--
--   The tilted family carries the three residual clauses of Theorem 10.12 as its fields: mass-one at each time and globally, the filtration clause that the global law is filtered by the natural past, and no-extinction. The second half of the conclusion is the donor $\mathrm{result\_10\_12\_v2}$'s conclusion verbatim, so it is discharged by a single application of that proved theorem; the new content of this card is the existence of the tilted family on the original space $\Omega$.
--
--   **Formalization Note** The statement imports the proved donor as `Theorems.Thm_Kyprianou_Ch10_result_10_12_v2` and the interface as `Definitions.Def_Kyprianou_Ch10_Round21_TiltedFamily`. The universe is $\Omega : \mathrm{Type}$, forced by the donor, which is stated at $\mathrm{Type}$.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.12; repaired twin (v3) over Proved donor result_10_12_v2 (82b57164).

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_19.hex_57.Def_Kyprianou_Ch10_Round21_TiltedFamily
import Theorems.hex_82.hex_b5.Thm_Kyprianou_Ch10_result_10_12_v2
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)

theorem Kyprianou.Ch10.Draft.result_10_12_v3 :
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
      MechanismGrows T → GreyAtInfinity T →
      ∀ x : Time, 0 < x →
        ∃ Fam : Kyprianou.Ch10.Round21.TiltedFamily Y ρ x,
        ∃ (ν : Measure (Time → Mass)) (U : (Time → Mass) → Time → Mass)
          (F : Filtration Time m),
          IsProbabilityMeasure ν ∧ (∀ t : Time, Measurable (fun p => U p t)) ∧
          (∀ t : Time, ν.map (fun p => fun s : Iic t => U p s) =
            ((Y.law x).withDensity (populationDensity Y ρ x t)).map
              (fun w => fun s : Iic t => Y.process s.1 w)) ∧
          (∀ (t : Time) (A : Set Ω), MeasurableSet[naturalPast Y t] A →
            Tendsto (fun s : Time => conditional (Y.law x) A
              {w | (t : Mass)+(s : Mass) < extinction Y w}) atTop
              (nhds (((Y.law x).withDensity (populationDensity Y ρ x t)) A))) ∧
          (∀ᵐ p ∂ν, ∀ t : Time, U p t ≠ 0) ∧
          (∀ t : Time, F t = naturalPast Y t) ∧ OriginalLawMartingaleClause Y F ρ x := by
  sorry
