-- Prove2me | solution 1 for Mata2024.Bridges.switchWeightedConditionalCost
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:49:58.229708+00:00
-- url     : https://prove2.me/submissions/e6bdeef6-74de-4b11-aa8f-f4b1d1aa6ce5

import Theorems.hex_2a.hex_b5.Thm_Mata2024_Bridges_independentSegmentTonelli
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E A : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSpace A] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j k : E) (n : ℕ) (a : ℝ) (Y : Ω → A) (hY : Measurable Y)
    (hI : IndepFun Y (fun ω => (fun l => S.state l ω, fun l => S.hold l ω)) (S.Pmap i))
    (g : ℝ≥0 × A → ℝ≥0∞) (hg : Measurable g) :
    let P := S.Pmap i
    let B := {ω : Ω | S.state n ω = j ∧ S.state (n+1) ω = k}
    let W ω := ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
    (∫⁻ ω in B, W ω * g (S.hold n ω,Y ω) ∂P) =
      ∫⁻ ω in B, W ω * (∫⁻ y, g (S.hold n ω,y) ∂P.map Y) ∂P := by
  dsimp only
  let P := S.Pmap i
  let H := fun ω => (fun l => S.state l ω, fun l => S.hold l ω)
  let C := (ℕ → E) × (ℕ → ℝ≥0)
  let B0 : Set C := {h | h.1 n = j ∧ h.1 (n+1) = k}
  let W0 (h : C) := ENNReal.ofReal (Real.exp (-a*↑(∑ l ∈ Finset.range n,h.2 l : ℝ≥0)))
  let W := B0.indicator W0
  let G (z : C × A) := g (z.1.2 n,z.2)
  letI : IsProbabilityMeasure P := (hS.2.2.1 i).2.1
  have hmH : Measurable H :=
    (measurable_pi_lambda _ (fun n => (hS.2.2.2.1 n).1)).prodMk
      (measurable_pi_lambda _ (fun n => (hS.2.2.2.1 n).2))
  have hm0 (l : ℕ) : Measurable (fun z : C => z.1 l) := (measurable_pi_apply _).comp measurable_fst
  have hm1 (l : ℕ) : Measurable (fun z : C => z.2 l) := (measurable_pi_apply _).comp measurable_snd
  have hmB : MeasurableSet B0 :=
    ((hS.2.1 {j}).preimage (hm0 n)).inter ((hS.2.1 {k}).preimage (hm0 (n+1)))
  have hmW0 : Measurable W0 := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp
      ((measurable_coe_nnreal_real.comp (Finset.measurable_sum _ fun l _ => hm1 l)).const_mul _))
  have hmW : Measurable W := hmW0.indicator hmB
  have hmG : Measurable G := hg.comp (((hm1 n).comp measurable_fst).prodMk measurable_snd)
  have he (f : Ω → ℝ≥0∞) :
      (∫⁻ ω, W (H ω) * f ω ∂P) =
        ∫⁻ ω in {ω | S.state n ω = j ∧ S.state (n+1) ω = k},
          ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ))) * f ω ∂P := by
    have Hf (ω : Ω) : W (H ω) * f ω = (H ⁻¹' B0).indicator
        (fun v => W0 (H v) * f v) ω := by
      by_cases hw : H ω ∈ B0 <;> simp [W,hw]
    simp_rw [Hf]
    rw [lintegral_indicator (hmB.preimage hmH)]
    rfl
  have K := Mata2024.Bridges.independentSegmentTonelli P Y H hY hmH hI W hmW G hmG
  rw [he,he] at K
  exact K
