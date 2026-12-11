-- Prove2me | solution 1 for HuKim2026AlternatingSum.abel_tail
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:14:23.516253+00:00
-- url     : https://prove2.me/submissions/a24bcee9-a038-4c8a-9a70-acdf3255cf03

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Theorems.hex_fe.hex_81.Thm_HuKim2026AlternatingSum_abel_sum
import Theorems.hex_30.hex_e7.Thm_HuKim2026AlternatingSum_branches
import Mathlib

open Polynomial Filter Topology HuKim2026AlternatingSum

theorem solution (f : ℚ[X]) (m : ℕ) (hm : Odd m) :
    Tendsto (fun z : ℝ => ∑' k : ℕ, (-1 : ℝ) ^ (k + m) * ((f.eval ((k + m : ℕ) : ℚ) : ℚ) : ℝ) *
      z ^ (k + m)) (𝓝[Set.Ioo 0 1] 1) (𝓝 (-(((avgInv f).eval (m : ℚ) : ℚ) : ℝ) / 2)) := by
  obtain ⟨hsum, htend⟩ := abel_sum f
  have hz : Tendsto (fun z : ℝ => z) (𝓝[Set.Ioo 0 1] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hfin : Tendsto
      (fun z : ℝ => ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * ((f.eval (i : ℚ) : ℚ) : ℝ) * z ^ i)
      (𝓝[Set.Ioo 0 1] 1)
      (𝓝 (∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * ((f.eval (i : ℚ) : ℚ) : ℝ) * 1 ^ i)) :=
    tendsto_finsetSum _ fun i _ => (hz.pow i).const_mul _
  have hS : (∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * ((f.eval (i : ℚ) : ℚ) : ℝ) * 1 ^ i)
      = ((S m f : ℚ) : ℝ) := by
    unfold S
    push_cast
    simp
  have hb := (branches f m).2 hm
  have hlim : ((Lam f : ℚ) : ℝ) / 2 - ((S m f : ℚ) : ℝ)
      = -(((avgInv f).eval (m : ℚ) : ℚ) : ℝ) / 2 := by
    have hS' : S m f = (Lam f + (avgInv f).eval (m : ℚ)) / 2 := by linarith
    rw [hS']
    push_cast
    ring
  have h := htend.sub hfin
  rw [hS, hlim] at h
  refine h.congr' ?_
  refine eventually_nhdsWithin_of_forall fun z hz' => ?_
  have hs := hsum z hz'.1 hz'.2
  have key := hs.sum_add_tsum_nat_add m
  have hd : damped f z = ∑' k : ℕ, (-1 : ℝ) ^ k * ((f.eval (k : ℚ) : ℚ) : ℝ) * z ^ k := rfl
  beta_reduce
  rw [hd]
  linarith
