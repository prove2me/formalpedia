-- Prove2me | solution 1 for Noba2021.Bridges.densityCompactLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:24:37.080266+00:00
-- url     : https://prove2.me/submissions/1c6c9196-ff04-4df4-96fb-1f4b28ea6cf2

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d8.hex_dd.Thm_Noba2021_Bridges_compactLocalDensityBound
import Mathlib
open MeasureTheory Set Noba2021
set_option autoImplicit false

theorem solution (d e : ℝ → ℝ) (hd : DensityOn d e (Ioi 0))
    (l u : ℝ) (hl : 0 < l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc l u, ∀ y ∈ Icc l u,
      |d y-d x| ≤ C*|y-x| := by
  have hsub : Icc l u ⊆ Ioi 0 := fun _ hx => hl.trans_le hx.1
  obtain ⟨C,hC,hb⟩ := Noba2021.Bridges.compactLocalDensityBound e (Ioi 0) (Icc l u) isCompact_Icc hsub hd.2.1
  refine ⟨C,hC,?_⟩
  have H (x : ℝ) (hx : x∈Icc l u) (y : ℝ) (hy : y∈Icc l u) (hxy : x≤y) :
      |d y-d x|≤C*|y-x| := by
    rw [(hd.2.2 x (hsub hx) y (hsub hy) hxy).2]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C:=C) (f:=e)
      (a:=x) (b:=y) (fun z hz => by
        rw [uIoc_of_le hxy] at hz
        exact (Real.norm_eq_abs _).symm ▸ hb z ⟨hx.1.trans hz.1.le,hz.2.trans hy.2⟩)
    simpa only [Real.norm_eq_abs,mul_comm] using h
  intro x hx y hy
  rcases le_total x y with hxy|hyx
  · exact H x hx y hy hxy
  · simpa only [abs_sub_comm] using H y hy x hx hyx
