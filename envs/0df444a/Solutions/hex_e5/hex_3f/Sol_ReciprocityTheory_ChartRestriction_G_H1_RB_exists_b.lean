-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.RB.exists_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:41:18.633637+00:00
-- url     : https://prove2.me/submissions/4cb45096-4df2-4eda-bd0b-a285621c0933

import Definitions.hex_90.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_IndepOfFlag
import Definitions.hex_0b.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SpanFlag
import Theorems.hex_b6.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_finite_ball
import Theorems.hex_e8.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_mem_V_of_lt
import Theorems.hex_78.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_phi_self
import Theorems.hex_20.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_reduce


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.RB
open Finset InnerProductSpace Submodule Module ReciprocityTheory.ReducedBases.T2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace ReciprocityTheory.ChartRestriction.G.H1.RB
theorem _root_.solution [FiniteDimensional ℝ E] {d : ℕ} (u : Fin d → E) (hu : LinearIndependent ℝ u)
    (X : Submodule ℤ E) [DiscreteTopology X] (hX : ∀ l, u l ∈ X) (k : Fin d)
    (hmono : ∀ j : Fin d, j < k → ‖u j‖ ≤ ‖u k‖) :
    ∃ b : E, b ∈ X ∧ b ∈ V u (k.val + 1) ∧ 0 < phi u k b ∧ phi u k b ≤ 1 ∧
      (∀ x ∈ X, x ∈ V u (k.val + 1) → 0 < phi u k x → phi u k x ≤ 1 → phi u k b ≤ phi u k x) ∧
      (∀ x ∈ X, x ∈ V u (k.val + 1) → phi u k x = phi u k b → ‖b‖ ≤ ‖x‖) ∧
      ‖b‖ ^ 2 ≤ d * ‖u k‖ ^ 2 := by
  classical
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt k.pos
  have hR : 0 ≤ Real.sqrt d * ‖u k‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hBfin : {y : E | y ∈ X ∧ y ∈ V u (k.val + 1) ∧ 0 < phi u k y ∧ phi u k y ≤ 1 ∧
      ‖y‖ ^ 2 ≤ d * ‖u k‖ ^ 2}.Finite :=
    (finite_ball X (Real.sqrt d * ‖u k‖)).subset (by
      rintro y ⟨hyX, -, -, -, hy⟩
      refine ⟨mem_closedBall_zero_iff.mpr ?_, hyX⟩
      have h2 : ‖y‖ ^ 2 ≤ (Real.sqrt d * ‖u k‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        exact hy
      by_contra hc
      push_neg at hc
      nlinarith [norm_nonneg y])
  have hBne : ({y : E | y ∈ X ∧ y ∈ V u (k.val + 1) ∧ 0 < phi u k y ∧ phi u k y ≤ 1 ∧
      ‖y‖ ^ 2 ≤ d * ‖u k‖ ^ 2}).Nonempty :=
    ⟨u k, hX k, mem_V_of_lt u (Nat.lt_succ_self _), by rw [phi_self u k hu]; exact one_pos,
      (phi_self u k hu).le, le_mul_of_one_le_left (sq_nonneg _) hd⟩
  obtain ⟨b0, hb0B, hb0min⟩ := Set.exists_min_image _ (phi u k) hBfin hBne
  have hCfin : {y : E | (y ∈ X ∧ y ∈ V u (k.val + 1) ∧ 0 < phi u k y ∧ phi u k y ≤ 1 ∧
      ‖y‖ ^ 2 ≤ d * ‖u k‖ ^ 2) ∧ phi u k y = phi u k b0}.Finite :=
    hBfin.subset (fun y hy => hy.1)
  obtain ⟨b, ⟨⟨hbX, hbV, hb0, hb1, hbd⟩, hbphi⟩, hbmin⟩ :=
    Set.exists_min_image _ (fun y => ‖y‖) hCfin ⟨b0, hb0B, rfl⟩
  refine ⟨b, hbX, hbV, hb0, hb1, ?_, ?_, hbd⟩
  · intro x hxX hxV h0 h1
    obtain ⟨y, hyX, hyV, hyphi, hyd⟩ :=
      reduce u hu X hX k hmono hxX hxV (abs_le.mpr ⟨by linarith, h1⟩)
    have hy0 : 0 < phi u k y := by rw [hyphi]; exact h0
    have hy1 : phi u k y ≤ 1 := by rw [hyphi]; exact h1
    rw [hbphi, ← hyphi]
    exact hb0min y ⟨hyX, hyV, hy0, hy1, hyd⟩
  · intro x hxX hxV hx
    by_cases hxd : ‖x‖ ^ 2 ≤ d * ‖u k‖ ^ 2
    · have hx0 : 0 < phi u k x := by rw [hx]; exact hb0
      have hx1 : phi u k x ≤ 1 := by rw [hx]; exact hb1
      exact hbmin x ⟨⟨hxX, hxV, hx0, hx1, hxd⟩, hx.trans hbphi⟩
    · push_neg at hxd
      have hlt : ‖b‖ ^ 2 < ‖x‖ ^ 2 := lt_of_le_of_lt hbd hxd
      by_contra hc
      push_neg at hc
      nlinarith [norm_nonneg b, norm_nonneg x]
end ReciprocityTheory.ChartRestriction.G.H1.RB
