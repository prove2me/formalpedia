-- Prove2me | solution 1 for countable_resonant_radii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:34.209002+00:00
-- url     : https://prove2.me/submissions/bacb820f-5b1b-4125-88c6-d1ec1e89cde7

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_ca.hex_10.Thm_dirichletEigenvalue_image_ball_strictAntiOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    (k : ℝ) :
    {r ∈ Ioc (0 : ℝ) 1 | ∃ j : ℕ, 1 ≤ j ∧
      dirichletEigenvalue (F '' ball 0 r) j = ENNReal.ofReal (k ^ 2)}.Countable := by
  have hsub : {r ∈ Ioc (0 : ℝ) 1 | ∃ j : ℕ, 1 ≤ j ∧
      dirichletEigenvalue (F '' ball 0 r) j = ENNReal.ofReal (k ^ 2)} ⊆
      ⋃ j : ℕ, {r ∈ Ioc (0 : ℝ) 1 | 1 ≤ j ∧
        dirichletEigenvalue (F '' ball 0 r) j = ENNReal.ofReal (k ^ 2)} := by
    rintro r ⟨hr, j, hj, hv⟩
    exact mem_iUnion.2 ⟨j, hr, hj, hv⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun j => ?_)
  refine Set.Subsingleton.countable ?_
  rintro r ⟨hr, hj, hv⟩ r' ⟨hr', -, hv'⟩
  exact (dirichletEigenvalue_image_ball_strictAntiOn F U hDU hF hinj hj).injOn hr hr'
    (hv.trans hv'.symm)
