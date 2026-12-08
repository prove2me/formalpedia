-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.laplaceReciprocalPair
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:24:55.929488+00:00
-- url     : https://prove2.me/submissions/23ab87fc-3d89-4dd6-857e-24df3f2a5c08

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (A D : ℝ → ℝ)
    (hD : ∀ᶠ θ : ℝ in atTop, 0 < D θ ∧ D (2*θ) ≤ 8*D θ)
    (hA : ∀ᶠ θ : ℝ in atTop, A θ = 1 / D θ) :
    ∀ᶠ θ : ℝ in atTop, (1/4096)*A θ ≤ A (16*θ) := by
  have shift (a : ℝ) (ha : 0 < a) :
      Tendsto (fun θ : ℝ => a*θ) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [eventually_ge_atTop (z/a)] with θ hθ
    simpa [mul_comm a θ] using (div_le_iff₀ ha).1 hθ
  have H2 := (shift 2 (by norm_num)).eventually hD
  have H4 := (shift 4 (by norm_num)).eventually hD
  have H8 := (shift 8 (by norm_num)).eventually hD
  have H16 := (shift 16 (by norm_num)).eventually hD
  have L16 := (shift 16 (by norm_num)).eventually hA
  filter_upwards [hD,H2,H4,H8,H16,hA,L16] with θ hd d2 d4 d8 d16 hl l16
  have e2 : 2*(2*θ) = 4*θ := by linarith
  have e4 : 2*(4*θ) = 8*θ := by linarith
  have e8 : 2*(8*θ) = 16*θ := by linarith
  change 0 < D (2*θ) ∧ D (2*(2*θ)) ≤ 8*D (2*θ) at d2
  change 0 < D (4*θ) ∧ D (2*(4*θ)) ≤ 8*D (4*θ) at d4
  change 0 < D (8*θ) ∧ D (2*(8*θ)) ≤ 8*D (8*θ) at d8
  rw [e2] at d2
  rw [e4] at d4
  rw [e8] at d8
  have hu : D (16*θ) ≤ 4096*D θ := by linarith [hd.2,d2.2,d4.2,d8.2]
  change A (16*θ) = 1 / D (16*θ) at l16
  rw [hl,l16]
  have hpos : 0 < D (16*θ) := d16.1
  have he : (1/4096 : ℝ)*(1/D θ) = 1/(4096*D θ) := by
    field_simp [hd.1.ne']
  rw [he]
  exact one_div_le_one_div_of_le hpos hu
