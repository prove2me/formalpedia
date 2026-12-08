-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.right_liminf_along_decreasing_sequence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:55:47.652695+00:00
-- url     : https://prove2.me/submissions/7f404880-5aaa-4e4b-8f90-ffe582f2965a

import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.EReal.Lemmas

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (g : ℝ → EReal) :
    ∃ b : ℕ → ℝ, StrictAnti b ∧ (∀ n, 0 < b n) ∧ Tendsto b atTop (𝓝 0) ∧
      Tendsto (fun n => g (b n)) atTop (𝓝 (liminf g (𝓝[>] (0 : ℝ)))) := by
  obtain ⟨u, hgu, hu⟩ := exists_seq_tendsto_liminf (f := 𝓝[>] (0 : ℝ)) (u := g)
  have he : ∀ᶠ n in atTop, 0 < u n :=
    hu.eventually (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  obtain ⟨k, hk, hpos⟩ := extraction_of_eventually_atTop he
  let v : ℕ → ℝ := u ∘ k
  have hv : Tendsto v atTop (𝓝[>] (0 : ℝ)) := hu.comp hk.tendsto_atTop
  have hvpos (n : ℕ) : 0 < v n := hpos n
  have hinv := tendsto_inv_nhdsGT_zero.comp hv
  obtain ⟨l, hl, hli⟩ := strictMono_subseq_of_tendsto_atTop hinv
  let b := v ∘ l
  have hb (n : ℕ) : 0 < b n := hvpos (l n)
  refine ⟨b, ?_, hb, (hv.comp hl.tendsto_atTop).mono_right nhdsWithin_le_nhds,
    (hgu.comp hk.tendsto_atTop).comp hl.tendsto_atTop⟩
  intro i j hij
  exact (inv_lt_inv₀ (hb i) (hb j)).1 (hli hij)
