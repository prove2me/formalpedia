-- Prove2me | solution 1 for Mata2024.Bridges.switchRestartMeasures
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:01:49.159593+00:00
-- url     : https://prove2.me/submissions/ddb5abf8-91b5-4954-aba6-cfc623fb016c

import Theorems.hex_af.hex_7f.Thm_Mata2024_Bridges_switchRestartFullProductLaw
import Theorems.hex_df.hex_44.Thm_Mata2024_Bridges_switchFirstHoldMappedLaw
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let P (n : ℕ) (ω : Ω) : U :=
      (fun k => (S.state (n+k+1) ω,S.hold (n+k) ω),
        fun a => S.driver (a.1+n,a.2) ω,fun a => S.mark (a.val.1+n,a.val.2.1,a.val.2.2) ω)
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let μ (j : E) := (ENNReal.ofReal (S.rate i j / exitRate S i) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let H (j : E) (ω : Ω) : ℝ≥0×(ℝ≥0→ℝ)×ℝ := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
    (∀ n, Measurable (P n)) ∧ (∀ j, Measurable (H j)) ∧
      ∀ j, i ≠ j → ((S.Pmap i).restrict {ω | S.state 1 ω = j}).map (fun ω => (H j ω,P 1 ω))
        = (μ j).prod ((S.Pmap j).map (P 0)) := by
  dsimp only
  have K := hS
  obtain ⟨_,_,_,hZ,hD,hMark,_,_,_,_,_,_,_⟩ := K
  refine ⟨?_,fun j => (hZ 0).2.prodMk ((hD 0 i).prodMk (hMark 0 i j)),?_⟩
  · intro n
    exact (measurable_pi_lambda _ (fun k => ((hZ (n+k+1)).1).prodMk (hZ (n+k)).2)).prodMk
      ((measurable_pi_lambda _ (fun a : ℕ×E => hD (a.1+n) a.2)).prodMk
        (measurable_pi_lambda _ (fun a : {a : ℕ×E×E // a.2.1 ≠ a.2.2} =>
          hMark (a.val.1+n) a.val.2.1 a.val.2.2)))
  · intro j hij
    have H := Mata2024.Bridges.switchRestartFullProductLaw S hS i j hij
    dsimp only at H
    rw [Mata2024.Bridges.switchFirstHoldMappedLaw S hS i j hij] at H
    exact H
