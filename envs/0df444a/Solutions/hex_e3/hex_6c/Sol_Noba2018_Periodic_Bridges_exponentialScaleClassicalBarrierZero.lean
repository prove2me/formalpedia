-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.exponentialScaleClassicalBarrierZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:06:50.361015+00:00
-- url     : https://prove2.me/submissions/5578b996-ffcf-4c44-8e32-ab8f329e3373

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction

open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (q c : ℝ) (hq : 0 < q) (hc : 0 < c) (W : ℝ → ℝ)
    (hW : ∀ x : ℝ, W x = if x < 0 then 0 else Real.exp (q*x/c)/c) :
    cstar W = 0 := by
  let G : ℝ → ℝ := fun x => Real.exp (q*x/c)/c
  let D : ℝ → ℝ := fun x => Real.exp (q*x/c) * (q/c) / c
  have hd (x : ℝ) : HasDerivAt G (D x) x := by
    have hh := (((hasDerivAt_id x).const_mul q).div_const c).exp.div_const c
    simpa [G, D] using hh
  have hD (x : ℝ) (hx : 0 < x) : deriv W x = D x := by
    have he : G =ᶠ[𝓝 x] W := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hy' : 0 < y := hy
      rw [hW y, if_neg hy'.not_gt]
    exact ((hd x).congr_of_eventuallyEq he.symm).deriv
  have hmono : StrictMono D := by
    intro x y hxy
    dsimp [D]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hq) hc))
      (div_pos hq hc)) hc
  have hne : ¬ (cstarSet W).Nonempty := by
    rintro ⟨x, hx, hmin⟩
    have hhalf : 0 < x / 2 := by linarith
    have hlt : deriv W (x/2) < deriv W x := by
      rw [hD _ hhalf, hD _ hx]
      exact hmono (by linarith)
    exact (not_lt_of_ge (hmin _ hhalf)) hlt
  have hd0 : derivZeroPlus W = (D 0 : EReal) := by
    have hcont : Continuous D := by fun_prop
    have ht : Tendsto (fun x => (D x : EReal)) (𝓝[>] (0:ℝ)) (𝓝 (D 0 : EReal)) :=
      (continuous_coe_real_ereal.comp hcont).continuousAt.continuousWithinAt
    have he : (fun x => (D x : EReal)) =ᶠ[𝓝[>] (0:ℝ)]
        (fun x => ((deriv W x : ℝ) : EReal)) :=
      mem_of_superset self_mem_nhdsWithin (fun x hx => congrArg (fun y : ℝ => (y : EReal)) (hD x hx).symm)
    exact (ht.congr' he).liminf_eq
  unfold cstar
  rw [if_neg hne, if_pos]
  intro x hx
  rw [hd0,hD x hx]
  exact_mod_cast (hmono hx).le
