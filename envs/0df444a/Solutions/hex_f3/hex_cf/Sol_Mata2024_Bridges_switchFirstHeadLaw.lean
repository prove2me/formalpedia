-- Prove2me | solution 1 for Mata2024.Bridges.switchFirstHeadLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T21:00:12.373402+00:00
-- url     : https://prove2.me/submissions/0b2fa455-4bae-4ac2-a97e-4a24ac497648

import Theorems.hex_af.hex_7f.Thm_Mata2024_Bridges_switchRestartFullProductLaw
import Theorems.hex_df.hex_44.Thm_Mata2024_Bridges_switchFirstHoldMappedLaw
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j : E) (hij : i ≠ j) :
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let μ := (ENNReal.ofReal (S.rate i j / exitRate S i) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let T : Set Ω := {ω | S.state 1 ω = j}
    let H (ω : Ω) : ℝ≥0×(ℝ≥0→ℝ)×ℝ := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
    ((S.Pmap i).restrict T).map H = μ := by
  dsimp only
  let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
  let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
  let μ := (ENNReal.ofReal (S.rate i j / exitRate S i) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
  let T : Set Ω := {ω | S.state 1 ω = j}
  let H (ω : Ω) : ℝ≥0×(ℝ≥0→ℝ)×ℝ := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
  let Ξ (n : ℕ) (ω : Ω) : U :=
    (fun k => (S.state (n+k+1) ω,S.hold (n+k) ω),
      fun a => S.driver (a.1+n,a.2) ω,fun a => S.mark (a.val.1+n,a.val.2.1,a.val.2.2) ω)
  letI : IsProbabilityMeasure (S.Pmap j) := (hS.2.2.1 j).2.1
  obtain ⟨_,_,_,hZ,hD,hMark,_,_,_,_,_,_,_⟩ := (show IsMAP S from hS)
  have hmΞ (n : ℕ) : Measurable (Ξ n) :=
    (measurable_pi_lambda _ (fun k => ((hZ (n+k+1)).1).prodMk (hZ (n+k)).2)).prodMk
      ((measurable_pi_lambda _ (fun a : ℕ×E => hD (a.1+n) a.2)).prodMk
        (measurable_pi_lambda _ (fun a : A => hMark (a.val.1+n) a.val.2.1 a.val.2.2)))
  have hmH : Measurable H := (hZ 0).2.prodMk ((hD 0 i).prodMk (hMark 0 i j))
  have hl := Mata2024.Bridges.switchRestartFullProductLaw S hS i j hij
  change ((S.Pmap i).restrict T).map (fun ω => (H ω,Ξ 1 ω)) =
    ((((S.Pmap i).restrict T).map (S.hold 0)).prod (Dlaw.prod (S.jumpLaw i j))).prod ((S.Pmap j).map (Ξ 0)) at hl
  rw [Mata2024.Bridges.switchFirstHoldMappedLaw S hS i j hij] at hl
  have h := congrArg (Measure.map Prod.fst) hl
  letI : IsProbabilityMeasure ((S.Pmap j).map (Ξ 0)) := Measure.isProbabilityMeasure_map (hmΞ 0).aemeasurable
  rw [Measure.map_map measurable_fst (hmH.prodMk (hmΞ 1))] at h
  change ((S.Pmap i).restrict T).map H = (μ.prod ((S.Pmap j).map (Ξ 0))).map Prod.fst at h
  simpa only [Measure.map_fst_prod,measure_univ,one_smul] using h
