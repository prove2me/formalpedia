-- Prove2me | solution 1 for GeneralSocialAgents.assumption_3_under_smoothing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:37:08.947101+00:00
-- url     : https://prove2.me/submissions/cc407e34-8c21-415e-9d8a-31ee9fd5021d

import Definitions.hex_47.hex_4e.Def_GeneralSocialAgents_Lambda
import Definitions.hex_17.hex_7f.Def_GeneralSocialAgents_smoothedPMF

open scoped ENNReal NNReal
open GeneralSocialAgents in
theorem solution
    {X Y : Type*} [Fintype X] (π : PMF X) (P : X → PMF Y) (F : X → Finset Y)
    (hF : ∀ x, (F x).Nonempty) (hPF : ∀ x y, 0 < P x y → y ∈ F x)
    (ε : ℝ≥0) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ (Q : X → PMF Y) x y, y ∈ F x →
      smoothedPMF ε hε1 (F x) (hF x) (Q x) y = (1 - ε) * Q x y + ε / (F x).card) ∧
    (∀ (Q : X → PMF Y) x y, y ∉ F x →
      smoothedPMF ε hε1 (F x) (hF x) (Q x) y = (1 - ε) * Q x y) ∧
    (∀ (Q : X → PMF Y) x y, y ∈ F x → 0 < smoothedPMF ε hε1 (F x) (hF x) (Q x) y) ∧
    (∀ R₁ R₂ : X → PMF Y, (∀ x y, y ∈ F x → 0 < R₁ x y ∧ 0 < R₂ x y) →
      Assumption3 π P R₁ R₂) ∧
    (∀ Q₁ Q₂ : X → PMF Y, Assumption3 π P
      (fun x => smoothedPMF ε hε1 (F x) (hF x) (Q₁ x))
      (fun x => smoothedPMF ε hε1 (F x) (hF x) (Q₂ x))) := by
  have hbind : ∀ (Q : X → PMF Y) x y, smoothedPMF ε hε1 (F x) (hF x) (Q x) y =
      (1 - (ε : ℝ≥0∞)) * Q x y + ε * PMF.uniformOfFinset (F x) (hF x) y := by
    intro Q x y
    simp only [smoothedPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, cond_true, cond_false,
      smoothingCoin, PMF.ofFintype_apply]
    ring
  have h1 : ∀ (Q : X → PMF Y) x y, y ∈ F x →
      smoothedPMF ε hε1 (F x) (hF x) (Q x) y = (1 - ε) * Q x y + ε / (F x).card := by
    intro Q x y hy
    rw [hbind, PMF.uniformOfFinset_apply_of_mem _ hy, div_eq_mul_inv]
  have h3 : ∀ (Q : X → PMF Y) x y, y ∈ F x → 0 < smoothedPMF ε hε1 (F x) (hF x) (Q x) y := by
    intro Q x y hy
    rw [h1 Q x y hy]
    refine lt_of_lt_of_le ?_ le_add_self
    exact ENNReal.div_pos (by exact_mod_cast hε0.ne') (ENNReal.natCast_ne_top _)
  have h4 : ∀ R₁ R₂ : X → PMF Y, (∀ x y, y ∈ F x → 0 < R₁ x y ∧ 0 < R₂ x y) →
      Assumption3 π P R₁ R₂ := by
    intro R₁ R₂ hR
    refine ⟨fun x y hy => hR x y (hPF x y hy), ?_⟩
    refine ENNReal.sum_lt_top.2 fun x _ => ENNReal.mul_lt_top (PMF.apply_lt_top _ _) ?_
    rw [tsum_eq_sum (s := F x)]
    · refine ENNReal.sum_lt_top.2 fun y _ => ENNReal.mul_lt_top (PMF.apply_lt_top _ _)
        ENNReal.ofReal_lt_top
    · intro y hy
      have : P x y = 0 := by
        by_contra h
        exact hy (hPF x y (pos_iff_ne_zero.2 h))
      simp [this]
  refine ⟨h1, ?_, h3, h4, fun Q₁ Q₂ => h4 _ _ fun x y hy => ⟨h3 Q₁ x y hy, h3 Q₂ x y hy⟩⟩
  intro Q x y hy
  rw [hbind, PMF.uniformOfFinset_apply_of_notMem _ hy, mul_zero, add_zero]
