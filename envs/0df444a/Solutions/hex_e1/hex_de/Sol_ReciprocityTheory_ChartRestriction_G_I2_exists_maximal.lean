-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.exists_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:18.256352+00:00
-- url     : https://prove2.me/submissions/82946eb1-9a85-4716-b2d8-071f612ebe3a

import Definitions.hex_6e.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitB
import Definitions.hex_c9.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ExistsMaximal
import Theorems.hex_b4.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_I2_greedy_step
import Theorems.hex_f4.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_I2_Good_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
open scoped InnerProductSpace
noncomputable section
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (X : PT E) {n : ℕ} (ω : Fin n → 𝓞 E) {Ω th : ℝ} (hΩ : 0 < Ω)
    (hth : 0 < th) (hΩth : Ω * th ^ 2 ≤ 1) (hω : ∀ j (σ : E →+* ℂ), ‖σ (ω j)‖ ≤ Ω)
    (hsp : ∀ α : 𝓞 E, (α : E) ∈ Submodule.span ℚ (Set.range fun j => (ω j : E))) :
    ∃ I, Good X (1 / (Ω * th)) I ∧ ∀ x ∈ X.L, x ∉ I → th ≤ Metric.infDist x (IR I) := by
  have key : ∀ k : ℕ, ∀ I : Submodule ℤ (Vsp X.dim), Good X (1 / (Ω * th)) I →
      Module.finrank ℝ (Vsp X.dim) - Module.finrank ℝ (IR I) ≤ k →
      ∃ J, Good X (1 / (Ω * th)) J ∧ ∀ x ∈ X.L, x ∉ J → th ≤ Metric.infDist x (IR J) := by
    intro k
    induction k with
    | zero =>
      intro I hI hk
      refine ⟨I, hI, fun x hx hxI => ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨J, -, hJ⟩ := greedy_step X ω hΩ hth hΩth hω hsp hI hx hxI hlt
      have := Submodule.finrank_le (IR J)
      omega
    | succ k ih =>
      intro I hI hk
      by_cases h : ∀ x ∈ X.L, x ∉ I → th ≤ Metric.infDist x (IR I)
      · exact ⟨I, hI, h⟩
      · push Not at h
        obtain ⟨x, hx, hxI, hlt⟩ := h
        obtain ⟨J, hJ, hJr⟩ := greedy_step X ω hΩ hth hΩth hω hsp hI hx hxI hlt
        have := Submodule.finrank_le (IR J)
        exact ih J hJ (by omega)
  exact key _ ⊥ (Good.bot X _) (Nat.sub_le _ _)
end ReciprocityTheory.ChartRestriction.G.I2
