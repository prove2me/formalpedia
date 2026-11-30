-- Prove2me | solution 1 for RamanujanNested.rollUpN_profile_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:57:12.78628+00:00
-- url     : https://prove2.me/submissions/6cc33a6a-0e08-4e85-9f92-9bcbebf7175e

module
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Definitions.hex_a9.hex_ff.Def_RamanujanNested_ProfileGap
public import Theorems.hex_09.hex_28.Thm_RamanujanNested_rollUpN_profile_gap

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (a R : ℕ → ℝ)
    (hR : ∀ k, 1 ≤ R (k + 1))
    (ha : ∀ k, R (k + 1) ^ n = 1 + a (k + 1) * R (k + 2))
    (hdiv : ¬ Summable (fun k => 1 / R (k + 1))) :
    Tendsto (fun d => rollUpN n a 1 d) atTop (𝓝 (R 1)) := by
  have hR1 : 1 ≤ R 1 := by simpa using hR 0
  have hpos : ∀ k, 0 < R (k + 1) := fun k => by linarith [hR k]
  have hnonneg : ∀ k, 0 ≤ 1 / R (k + 1) := fun k => by
    have := hpos k
    positivity
  have hS : Tendsto (fun d => ∑ i ∈ range d, 1 / R (i + 1)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp hdiv
  have hexp : Tendsto (fun d => R 1 * Real.exp (-(∑ i ∈ range d, 1 / R (i + 1)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d => Real.exp (-(∑ i ∈ range d, 1 / R (i + 1)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hS
    simpa using h1.const_mul (R 1)
  have hbound : ∀ d, ∏ j ∈ range d, (1 - 1 / R (j + 1)) ≤
      Real.exp (-(∑ i ∈ range d, 1 / R (i + 1))) := by
    intro d
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro j _
      have hxj : 1 / R (j + 1) ≤ 1 := by
        rw [div_le_one (hpos j)]; exact hR j
      linarith
    · intro j _
      have := Real.add_one_le_exp (-(1 / R (j + 1)))
      linarith
  have hgap : ∀ d, 0 ≤ R 1 - rollUpN n a 1 d ∧
      R 1 - rollUpN n a 1 d ≤ R 1 * Real.exp (-(∑ i ∈ range d, 1 / R (i + 1))) := by
    intro d
    obtain ⟨_, h0, h1⟩ := rollUpN_profile_gap hn d a R hR ha
    refine ⟨h0, ?_⟩
    calc R 1 - rollUpN n a 1 d ≤ R 1 * ∏ j ∈ range d, (1 - 1 / R (j + 1)) := h1
      _ ≤ R 1 * Real.exp (-(∑ i ∈ range d, 1 / R (i + 1))) :=
        mul_le_mul_of_nonneg_left (hbound d) (by linarith)
  have hzero : Tendsto (fun d => R 1 - rollUpN n a 1 d) atTop (𝓝 0) :=
    squeeze_zero (fun d => (hgap d).1) (fun d => (hgap d).2) hexp
  have := (tendsto_const_nhds (x := R 1)).sub hzero
  simpa using this
end RamanujanNested
