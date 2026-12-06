-- Prove2me | solution 1 for Kyprianou.Ch09.Games.russianGameEnvelopeAndTerminalDecayV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:52:20.334181+00:00
-- url     : https://prove2.me/submissions/c03e640b-1c8b-406f-8058-524e4aad96a3

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_de.hex_8e.Thm_Kyprianou_Ch09_B1_sourceRussianBVIntegrableEnvelopeV1
import Mathlib.Order.Filter.AtTopBot.Field

open MeasureTheory Filter Topology Set
open scoped NNReal
open Kyprianou.Ch09.B1
set_option autoImplicit false

/-- Strict discount over the unit Lévy exponent ensures both the Russian
reward and the additional game penalty vanish as physical time tends
to infinity, with a single genuine integrable upper envelope. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (jumpMeasure : Measure ℝ) (q x δ : ℝ)
    (hBV : IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hψ : 0 < ψ 1) (hq : ψ 1 < q) (hδ : 0 ≤ δ) :
    let L := fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ) + max x (pathSupAt X t w))
    let H := fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ)) *
      (Real.exp (max x (pathSupAt X t w)) + δ * Real.exp (X t w))
    ∃ M : Ω → ℝ, Integrable M P ∧
      ∀ᵐ w ∂P, (∀ t : ℝ≥0, 0 ≤ L t w ∧ L t w ≤ H t w ∧ H t w ≤ M w) ∧
      Tendsto (fun t => L t w) atTop (𝓝 0) ∧ Tendsto (fun t => H t w) atTop (𝓝 0) := by
  intro L H
  let r := (q + ψ 1) / 2
  have hψr : ψ 1 < r := by dsimp [r]; linarith
  have hrq : r < q := by dsimp [r]; linarith
  obtain ⟨C, hC, hCdom⟩ := sourceRussianBVIntegrableEnvelopeV1 P X ψ d S jumpMeasure r x
    hBV hψr (hψ.trans hψr).le
  refine ⟨fun w => (1 + δ) * C w, hC.const_mul _, ?_⟩
  rcases hBV with ⟨hd, _, _, hsplit, hS, _⟩
  filter_upwards [hsplit, hS, hCdom] with w hXw hSw hCw
  have hC0 : 0 ≤ C w := by
    have h0 := hCw (fun _ => (⊤ : WithTop ℝ≥0))
    simpa [russianGain] using h0
  have hfactor0 (t : ℝ≥0) : 0 ≤ Real.exp (-(q-r)*(t:ℝ)) := Real.exp_nonneg _
  have hfactor1 (t : ℝ≥0) : Real.exp (-(q-r)*(t:ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hrq.le) t.2])
  have hBound (t : ℝ≥0) : L t w ≤ Real.exp (-(q-r)*(t:ℝ)) * C w := by
    have h := hCw (fun _ => (t : WithTop ℝ≥0))
    change Real.exp (-r*(t:ℝ) + max x (pathSupAt X t w)) ≤ C w at h
    have he : L t w = Real.exp (-(q-r)*(t:ℝ)) *
        Real.exp (-r*(t:ℝ) + max x (pathSupAt X t w)) := by
      dsimp [L]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left h (hfactor0 t)
  have hL0 (t : ℝ≥0) : 0 ≤ L t w := Real.exp_nonneg _
  have hLH (t : ℝ≥0) : L t w ≤ H t w := by
    dsimp [L,H]
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hδ (Real.exp_nonneg _))) (Real.exp_nonneg _)
  have hHL (t : ℝ≥0) : H t w ≤ (1+δ) * L t w := by
    have hsup : X t w ≤ pathSupAt X t w := by
      apply le_csSup
      · refine ⟨d*(t:ℝ), ?_⟩
        rintro u ⟨s, hs, rfl⟩
        have hst : s ≤ t := WithTop.coe_le_coe.mp hs
        have hSs : 0 ≤ S s w := by simpa only [hSw.1] using hSw.2 0 s zero_le
        change X s w ≤ d * (t:ℝ)
        rw [hXw s]
        exact (sub_le_self _ hSs).trans (mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr hst) hd.le)
      · exact ⟨t, (show (t : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) from le_rfl), rfl⟩
    have he := Real.exp_le_exp.mpr (hsup.trans (le_max_right x _))
    dsimp [L,H]
    rw [Real.exp_add]
    calc
      _ ≤ Real.exp (-q * (t:ℝ)) *
          (Real.exp (max x (pathSupAt X t w)) + δ * Real.exp (max x (pathSupAt X t w))) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left he hδ) _)
          (Real.exp_nonneg _)
      _ = _ := by
        let A := Real.exp (-q * (t:ℝ))
        let B := Real.exp (max x (pathSupAt X t w))
        change A * (B + δ * B) = (1+δ) * (A * B)
        ring
  have hc : Tendsto (fun t : ℝ≥0 => (q-r)*(t:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (sub_pos.mpr hrq)).2 (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have ht : Tendsto (fun t : ℝ≥0 => Real.exp (-(q-r)*(t:ℝ)) * C w) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ≥0 => C w) atTop (𝓝 (C w)) := tendsto_const_nhds
    simpa only [Function.comp_def, neg_mul, zero_mul] using
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hc).mul hconst)
  have hlT := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hL0 hBound
  have hHcap (t : ℝ≥0) : H t w ≤ (1+δ) * C w :=
    (hHL t).trans (mul_le_mul_of_nonneg_left
      ((hBound t).trans (mul_le_of_le_one_left hC0 (hfactor1 t))) (by positivity))
  have hh0 (t : ℝ≥0) : 0 ≤ H t w := (hL0 t).trans (hLH t)
  have hhT : Tendsto (fun t => (1+δ) * L t w) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 1+δ)).mul hlT
  exact ⟨fun t => ⟨hL0 t, hLH t, hHcap t⟩, hlT,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhT hh0 hHL⟩
