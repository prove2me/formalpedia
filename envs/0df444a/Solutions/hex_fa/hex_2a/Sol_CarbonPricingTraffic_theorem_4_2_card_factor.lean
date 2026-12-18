-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_2_card_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:25:23.784546+00:00
-- url     : https://prove2.me/submissions/e901f212-2ec6-488b-b603-2e33ecadfcbf

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_6e.hex_d1.Thm_CarbonPricingTraffic_theorem_4_2

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [Nonempty J]
    (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (Φ : N.Flow → ℝ) (Ψ : J → N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j))
    (α β : J → ℝ) (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j))
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects g B y) :
    ∑ j, Inst.totalExt g j y / B j < (Fintype.card J : ℝ) ∧
    N.StrictlyImplementable τ g (fun j => (Fintype.card J : ℝ) * (α j / (1 - β j)) * B j) := by
  have hG0 : ∀ j, 0 ≤ Inst.totalExt g j y := fun j =>
    Finset.sum_nonneg fun ip _ => mul_nonneg ((hsmooth j).2.2.2.1 y hy ip) (hy.1 ip)
  have hBpos : ∀ j, 0 < B j := fun j => lt_of_le_of_lt (hG0 j) (hyB j)
  have hlt : ∑ j, Inst.totalExt g j y / B j < (Fintype.card J : ℝ) := by
    have : ∑ j, Inst.totalExt g j y / B j < ∑ _j : J, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
        (div_lt_one (hBpos j)).2 (hyB j)
    simpa using this
  obtain ⟨h1, h2, h3, -⟩ := theorem_4_2 N τ g Φ Ψ hΦ hΨ α β hsmooth B hB y hy hyB _ hlt
  refine ⟨hlt, fun j => ?_, _, h1, ?_, h3⟩
  · have ha := (hsmooth j).1
    have hb := (hsmooth j).2.2.1
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg ha.le (by linarith))) (hB j)
  · obtain ⟨x, hx⟩ := h2
    exact ⟨x, hx, h3 x hx⟩
