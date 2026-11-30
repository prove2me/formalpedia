-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ChA.inv_build
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:00.63121+00:00
-- url     : https://prove2.me/submissions/2aba333f-11e4-41b8-a5aa-8e115ed5223b

import Definitions.hex_fe.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PrjMemSpanC
import Definitions.hex_8c.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_InvBuild
import Theorems.hex_2c.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_I2_ChA_inv_step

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
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ChA
namespace ReciprocityTheory.ChartRestriction.G.I2.ChA
theorem _root_.solution [IsCMField E] (hNP : Ext.NearestPlane) {dim : (E →+* ℂ) → ℕ}
    {L I : Submodule ℤ (Vsp dim)}
    (hLs : ∀ (α : 𝓞 E) x, x ∈ L → act α x ∈ L) (hIs : ∀ (α : 𝓞 E) x, x ∈ I → act α x ∈ I)
    (hiso : ∀ x ∈ I, ∀ y ∈ I, (Hf x y).im = 0) (hsep : ∀ g ∈ Xg L I, g ≠ 0 → 1 ≤ ‖g‖)
    (ω : Fin (Module.finrank ℚ E) → 𝓞 E) (hω : LinearIndependent ℚ (fun j => (ω j : E)))
    (B : ℝ) (hωB : ∀ j (τ : E →+* ℂ), ‖τ (ω j : E)‖ ≤ B)
    (D : ℕ) (hD : Module.finrank ℝ (IR I) ≤ D) (σ : E →+* ℂ) (ρ : ℕ) (K0 Bu : ℝ) (hK0 : 0 < K0)
    (hK : (D : ℝ) * B ^ 2 / 4 ≤ K0 ^ 2)
    (hex : ∀ W : Submodule ℂ (Vsp dim), Module.finrank ℂ W < ρ →
      ∃ y ∈ Xg L I, prj σ y ∉ W ∧ ‖y‖ ^ 2 ≤ Bu) :
    ∀ k ≤ ρ, ∃ (χ w : ℕ → Vsp dim) (R μ : ℕ → ℝ) (ε : ℕ → ℕ → ℂ), Inv L I σ ρ K0 Bu k χ w R μ ε := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0, ?_⟩
    unfold Inv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro s hs <;> exact absurd hs (Nat.not_lt_zero _)
  | succ k ih =>
    intro hk
    obtain ⟨χ, w, R, μ, ε, h⟩ := ih (Nat.le_of_succ_le hk)
    exact inv_step hNP hLs hIs hiso hsep ω hω B hωB D hD σ ρ K0 Bu hK0 hK hex (Nat.lt_of_succ_le hk) h
end ReciprocityTheory.ChartRestriction.G.I2.ChA
