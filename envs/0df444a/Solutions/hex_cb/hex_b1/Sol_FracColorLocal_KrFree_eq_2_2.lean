-- Prove2me | solution 1 for FracColorLocal.KrFree.eq_2_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T15:01:37.865836+00:00
-- url     : https://prove2.me/submissions/1dea0e70-4069-47e7-8c77-477c3ecb8125

import Mathlib
import Definitions.hex_8c.hex_b3.Def_FracColorLocal_KrFree_Shearer

open FracColorLocal.KrFree

theorem solution (d : ℝ) (hd : 0 < d) :
    d * (d - 1) * deriv shearerF d + (d + 1) * shearerF d = 1 := by
  rcases eq_or_ne d 1 with h1 | h1
  · subst h1
    simp [shearerF]
    norm_num
  · have hne : d - 1 ≠ 0 := sub_ne_zero.mpr h1
    have heq : shearerF =ᶠ[nhds d] fun x => (x * Real.log x - x + 1) / (x - 1) ^ 2 := by
      have hopen : IsOpen ({x : ℝ | x ≠ 0} ∩ {x | x ≠ 1}) :=
        (isOpen_ne).inter isOpen_ne
      filter_upwards [hopen.mem_nhds ⟨hd.ne', h1⟩] with x hx
      have h0 : x ≠ 0 := hx.1
      have h1' : x ≠ 1 := hx.2
      simp only [shearerF, h0, h1', if_false]
    have hg : HasDerivAt (fun x => x * Real.log x - x + 1) (Real.log d) d := by
      have h := ((hasDerivAt_id d).mul (Real.hasDerivAt_log hd.ne')).sub (hasDerivAt_id d)
      have h2 := h.add_const 1
      refine h2.congr_deriv ?_
      simp only [id]
      field_simp
      ring
    have hh : HasDerivAt (fun x => (x - 1) ^ 2) (2 * (d - 1)) d := by
      have := ((hasDerivAt_id d).sub_const 1).pow 2
      refine this.congr_deriv ?_
      simp
    have hpow : (d - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hf : HasDerivAt (fun x => (x * Real.log x - x + 1) / (x - 1) ^ 2) _ d := hg.div hh hpow
    rw [heq.deriv_eq, hf.deriv]
    simp only [shearerF, hd.ne', h1, if_false]
    field_simp
    ring
