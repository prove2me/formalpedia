-- Prove2me | solution 1 for Noba2021.Bridges.nestedBarrierCashGapLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:10:55.749966+00:00
-- url     : https://prove2.me/submissions/fbac02db-078b-48f5-b130-d36904b06fe7

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_8c.hex_d6.Thm_Noba2021_Bridges_nestedBarrierCashOrder
import Theorems.hex_dc.hex_9d.Thm_Noba2021_Bridges_pathMeasureDominatedByCumulativeIncrements
import Theorems.hex_33.hex_77.Thm_Noba2021_Bridges_cashGapConvergenceFromSingularity
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (x : ℝ) (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ b n)
    (hma : Monotone a) (hmb : Antitone b)
    (hgap : Tendsto (fun n => b n-a n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun n => (barrier M (a n) x).L t ω-(barrier M (b n) x).L t ω) atTop (𝓝 0) ∧
      Tendsto (fun n => (barrier M (a n) x).R t ω-(barrier M (b n) x).R t ω) atTop (𝓝 0) := by
  let L (n : ℕ) := barrier M (a n) x
  let R (n : ℕ) := barrier M (b n) x
  have hb (n : ℕ) := (ha n).trans_le (hab n)
  have hp (n : ℕ) := (Noba2021.reflection_exists P F M (a n) x (Or.inl (ha n))).1
  have hr (n : ℕ) := (Noba2021.reflection_exists P F M (b n) x (Or.inl (hb n))).1
  have hC := ae_all_iff.mpr fun n => Noba2021.Bridges.nestedBarrierCashOrder P F M (a n) (b n) x
    (Or.inl (ha n)) (hab n)
  have hCa := ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => ae_all_iff.mpr fun h : n ≤ m =>
    Noba2021.Bridges.nestedBarrierCashOrder P F M (a n) (a m) x (Or.inl (ha n)) (hma h)
  have hCb := ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => ae_all_iff.mpr fun h : n ≤ m =>
    Noba2021.Bridges.nestedBarrierCashOrder P F M (b m) (b n) x (Or.inl (hb m)) (hmb h)
  filter_upwards [hC,hCa,hCb,ae_all_iff.mpr (fun n => (hp n).1.2.2),
    ae_all_iff.mpr (fun n => (hr n).1.2.2),(hp 0).2] with ω ho hoa hob hPa hPb hS
  let A (n : ℕ) (t : ℝ≥0) := (L n).L t ω-(R n).L t ω
  let B (n : ℕ) (t : ℝ≥0) := (L n).R t ω-(R n).R t ω
  have hnA (n : ℕ) (t : ℝ≥0) : 0 ≤ A n t := sub_nonneg.mpr ((ho n).2.2 t).1
  have hnB (n : ℕ) (t : ℝ≥0) : 0 ≤ B n t := sub_nonneg.mpr ((ho n).2.2 t).2.1
  have hAr (n : ℕ) (t : ℝ≥0) : ContinuousWithinAt (A n) (Ici t) t :=
    ((hPa n).2.2.2.2.1 t).sub ((hPb n).2.2.2.2.1 t)
  have hBr (n : ℕ) (t : ℝ≥0) : ContinuousWithinAt (B n) (Ici t) t :=
    ((hPa n).2.2.2.2.2 t).sub ((hPb n).2.2.2.2.2 t)
  have haA (t : ℝ≥0) : Antitone (fun n => A n t) := by
    intro n m h
    have H₁ := ((hoa n m h).2.2 t).1
    have H₂ := ((hob n m h).2.2 t).1
    exact sub_le_sub H₁ H₂
  have haB (t : ℝ≥0) : Antitone (fun n => B n t) := by
    intro n m h
    have H₁ := ((hoa n m h).2.2 t).2.1
    have H₂ := ((hob n m h).2.2 t).2.1
    exact sub_le_sub H₁ H₂
  have hgA (n m : ℕ) (h : n ≤ m) : Monotone (fun t => A n t-A m t) := by
    have H := (hoa n m h).1.add (hob n m h).1
    convert H using 1
    funext t
    dsimp [A,L,R]
    ring
  have hgB (n m : ℕ) (h : n ≤ m) : Monotone (fun t => B n t-B m t) := by
    have H := (hoa n m h).2.1.add (hob n m h).2.1
    convert H using 1
    funext t
    dsimp [B,L,R]
    ring
  have he (t : ℝ≥0) : Tendsto (fun n => A n t-B n t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap (fun n => ?_) (fun n => ?_)
    all_goals
      have hh := ((ho n).2.2 t).2.2
      dsimp [reserve] at hh
      dsimp [A,B,L,R]
      linarith [hh.1,hh.2]
  let U (t : ℝ≥0) := (L 0).L t ω
  let V (t : ℝ≥0) := (L 0).R t ω
  have hAeq : (fun t => U t-A 0 t) = fun t => (R 0).L t ω := by
    funext t
    dsimp [U,A]
    ring
  have hBeq : (fun t => V t-B 0 t) = fun t => (R 0).R t ω := by
    funext t
    dsimp [V,B]
    ring
  have hAμ : pathMeasure (A 0) ≤ pathMeasure U :=
    Noba2021.Bridges.pathMeasureDominatedByCumulativeIncrements U (A 0) (ho 0).1
      (hnA 0 0) (hPa 0).2.2.2.2.1 (hAr 0) (hAeq.symm ▸ (hPb 0).1)
      (congrFun hAeq.symm 0 ▸ (hPb 0).2.2.1)
  have hBν : pathMeasure (B 0) ≤ pathMeasure V :=
    Noba2021.Bridges.pathMeasureDominatedByCumulativeIncrements V (B 0) (ho 0).2.1
      (hnB 0 0) (hPa 0).2.2.2.2.2 (hBr 0) (hBeq.symm ▸ (hPb 0).2.1)
      (congrFun hBeq.symm 0 ▸ (hPb 0).2.2.2.1)
  exact Noba2021.Bridges.cashGapConvergenceFromSingularity A B hnA hnB (fun n => (ho n).1)
    (fun n => (ho n).2.1) hAr hBr haA haB hgA hgB he _ _ hAμ hBν hS.2.2.2
