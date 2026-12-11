-- Prove2me | solution 1 for Mata2024.Bridges.expectedControlledMeshCashSeparatesFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:50.590148+00:00
-- url     : https://prove2.me/submissions/2c760a7f-fe3d-40b0-85d5-d66ae78647cb

import Theorems.hex_40.hex_ce.Thm_Noba2021_Bridges_stieltjesUniformCashCellRepresentation
import Theorems.hex_c2.hex_9a.Thm_Noba2021_Bridges_cashCellChordSeparation
import Theorems.hex_70.hex_b3.Thm_Mata2024_Bridges_controlledGridStepExactFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0≤q) (hβ : 1≤β) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (hw : Slopes w β) (L : ℝ≥0) (hL : LipschitzWith L w)
    (T : ℝ≥0) (hT : 0<T) (n : ℕ) :
    let δ := T/((n:ℝ≥0)+1)
    let t (i : ℕ) := (i:ℝ≥0)*δ
    let k (s : ℝ) := ⌈s/(δ:ℝ)⌉₊ - 1
    let e (i : ℕ) := Real.exp (-q*(t (i+1):ℝ))
    let l (i : ℕ) (ω : Ω) := π.L (t (i+1)) ω-π.L (t i) ω
    let r (i : ℕ) (ω : Ω) := π.R (t (i+1)) ω-π.R (t i) ω
    let y (i : ℕ) (ω : Ω) := reserve M x π (t (i+1)) ω
    let A (i : ℕ) (ω : Ω) := 1-(w (y i ω+l i ω-r i ω)-w (y i ω-r i ω))/l i ω
    let B (i : ℕ) (ω : Ω) := (w (y i ω)-w (y i ω-r i ω))/r i ω-β
    let C (i : ℕ) (ω : Ω) := w (y i ω)-w (y i ω+l i ω-r i ω)+l i ω-β*r i ω
    (∑ i ∈ Finset.range (n+1), e i*(∫ ω,C i ω ∂P)) =
      ∫ ω, ((∫ s in Ioc (0:ℝ) (T:ℝ),e (k s)*A (k s) ω ∂pathMeasure (fun t => π.L t ω))+
          (∫ s in Ioc (0:ℝ) (T:ℝ),e (k s)*B (k s) ω ∂pathMeasure (fun t => π.R t ω))) ∂P := by
  dsimp only
  let δ := T/((n:ℝ≥0)+1)
  let t (i : ℕ) := (i:ℝ≥0)*δ
  let k (s : ℝ) := ⌈s/(δ:ℝ)⌉₊ - 1
  let e (i : ℕ) := Real.exp (-q*(t (i+1):ℝ))
  let l (i : ℕ) (ω : Ω) := π.L (t (i+1)) ω-π.L (t i) ω
  let r (i : ℕ) (ω : Ω) := π.R (t (i+1)) ω-π.R (t i) ω
  let y (i : ℕ) (ω : Ω) := reserve M x π (t (i+1)) ω
  let A (i : ℕ) (ω : Ω) := 1-(w (y i ω+l i ω-r i ω)-w (y i ω-r i ω))/l i ω
  let B (i : ℕ) (ω : Ω) := (w (y i ω)-w (y i ω-r i ω))/r i ω-β
  let C (i : ℕ) (ω : Ω) := w (y i ω)-w (y i ω+l i ω-r i ω)+l i ω-β*r i ω
  have ht (i : ℕ) : t (i+1)=t i+δ := by simp [t,add_mul]
  have hC (i : ℕ) : Integrable (C i) P := by
    have H := (Mata2024.Bridges.controlledGridStepExactFromUnitMoment M hM q x β hq π hπ w L hL (t i) δ).1
    rw [← ht] at H
    exact H
  change (∑ i ∈ Finset.range (n+1), e i*(∫ ω,C i ω ∂P)) =
    ∫ ω, ((∫ s in Ioc (0:ℝ) (T:ℝ),e (k s)*A (k s) ω ∂pathMeasure (fun t => π.L t ω))+
          (∫ s in Ioc (0:ℝ) (T:ℝ),e (k s)*B (k s) ω ∂pathMeasure (fun t => π.R t ω))) ∂P
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum _ (fun i _ => (hC i).const_mul (e i))]
  apply integral_congr_ae
  filter_upwards [hπ.1.2.2] with ω ho
  have H := (Noba2021.Bridges.stieltjesUniformCashCellRepresentation (fun u => π.L u ω)
    ho.1 ho.2.2.1 ho.2.2.2.2.1 T hT n (fun i => e i*A i ω)).2
  have H' := (Noba2021.Bridges.stieltjesUniformCashCellRepresentation (fun u => π.R u ω)
    ho.2.1 ho.2.2.2.1 ho.2.2.2.2.2 T hT n (fun i => e i*B i ω)).2
  change (∫ s in Ioc (0:ℝ) (T:ℝ),e (k s)*A (k s) ω ∂pathMeasure (fun t => π.L t ω)) =
    ∑ i ∈ Finset.range (n+1),e i*A i ω*l i ω at H
  change (∫ s in Ioc (0:ℝ) (T:ℝ),e (k s)*B (k s) ω ∂pathMeasure (fun t => π.R t ω)) =
    ∑ i ∈ Finset.range (n+1),e i*B i ω*r i ω at H'
  rw [H,H',← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hti : t i≤t (i+1) := by rw [ht]; exact le_self_add
  have hl : 0≤l i ω := sub_nonneg.mpr (ho.1 hti)
  have hr : 0≤r i ω := sub_nonneg.mpr (ho.2.1 hti)
  have H := (Noba2021.Bridges.cashCellChordSeparation w β hβ hw (y i ω) (l i ω) (r i ω) hl hr).1
  change C i ω=l i ω*A i ω+r i ω*B i ω at H
  rw [H]
  ring
