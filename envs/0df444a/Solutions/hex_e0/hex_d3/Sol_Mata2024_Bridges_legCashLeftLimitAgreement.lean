-- Prove2me | solution 1 for Mata2024.Bridges.legCashLeftLimitAgreement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:41:41.474007+00:00
-- url     : https://prove2.me/submissions/1ec307bf-75d2-4bbf-8012-4625bc073901

import Mathlib
open MeasureTheory Set Filter Function
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (C : ℝ → ℝ) (U : ℝ≥0 → ℝ)
    (d : ℝ≥0) (hd : 0 < d) (hC : ∀ s ≥ 0, C s = A s)
    (hU : ∀ s < d, U s = A (s : ℝ)) :
    limUnder atTop (fun j : ℕ => U (((d : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal)) =
      leftLim C (d : ℝ) := by
  let q (j : ℕ) := (((d : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal)
  have hc : leftLim C (d : ℝ) = leftLim A (d : ℝ) := by
    apply leftLim_eq_of_tendsto
    have H : ∀ᶠ u in 𝓝[<] (d : ℝ), 0 ≤ u :=
      mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by exact_mod_cast hd))
    refine (A.mono.tendsto_leftLim (d : ℝ)).congr' ?_
    exact H.mono (fun u hu => (hC u hu).symm)
  have hlo (j : ℕ) : q j < d := by
    rw [← NNReal.coe_lt_coe]
    change (↑(((d : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal) : ℝ) < _
    rw [Real.coe_toNNReal']
    exact max_lt (sub_lt_self _ (by positivity)) (by exact_mod_cast hd)
  have htend : Tendsto (fun j => (q j : ℝ)) atTop (𝓝[<] (d : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall (fun n => show (q n : ℝ) < (d : ℝ) from by exact_mod_cast hlo n)⟩
    have H : Tendsto (fun n : ℕ => (1:ℝ)/((n : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have H' := ((tendsto_const_nhds (x := (d : ℝ))).sub H).max (tendsto_const_nhds (x := (0:ℝ)))
    simpa only [q,Real.coe_toNNReal',sub_zero,max_eq_left d.coe_nonneg] using H'
  rw [hc]
  simpa only [q,hU _ (hlo _),Function.comp_def] using ((A.mono.tendsto_leftLim (d : ℝ)).comp htend).limUnder_eq
