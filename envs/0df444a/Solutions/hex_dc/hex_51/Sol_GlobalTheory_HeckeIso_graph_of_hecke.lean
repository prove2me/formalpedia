-- Prove2me | solution 1 for GlobalTheory.HeckeIso.graph_of_hecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:08:00.009302+00:00
-- url     : https://prove2.me/submissions/ca85db26-d430-4549-b16b-2f4d89e891cf

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Theorems.hex_40.hex_82.Thm_GlobalTheory_HeckeIso_exists_avg
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_HeckeIso_rho_mul
import Theorems.hex_cd.hex_a2.Thm_GlobalTheory_HeckeIso_graph_of_spherical
import Theorems.hex_e9.hex_90.Thm_GlobalTheory_HeckeIso_IsGraph_of_res
import Theorems.hex_86.hex_80.Thm_GlobalTheory_HeckeIso_sup_stab
import Theorems.hex_cc.hex_ee.Thm_GlobalTheory_HeckeIso_orbit_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : G →* Module.End ℂ V}
variable {C : Submodule ℂ V} {hC : ∀ h, ∀ x ∈ C, ρ h x ∈ C}
namespace GlobalTheory.HeckeIso
theorem _root_.solution {A B K : Subgroup G} (hc : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (hd : ∀ g, ∃ x ∈ A, ∃ y ∈ B, g = x * y) (hK : K ≤ A)
    {S₁ S₂ : Submodule ℂ V} (h₁ : Irr ρ S₁) (h₂ : Irr ρ S₂)
    (horb : ∀ x ∈ S₁ ⊔ S₂, ((fun k => ρ k x) '' (K : Set G)).Finite) {f₁ f₂ : V} (hf₁ : f₁ ∈ S₁) (hf₂ : f₂ ∈ S₂)
    (n₁ : f₁ ≠ 0) (n₂ : f₂ ≠ 0) (k₁ : ∀ k ∈ K, ρ k f₁ = f₁) (k₂ : ∀ k ∈ K, ρ k f₂ = f₂)
    (hχ : ∀ x ∈ A, ∃ (R : Finset G) (c : ℂ), R.Nonempty ∧ (∀ γ ∈ R, ∃ a ∈ K, ∃ b ∈ K, γ = a * x * b) ∧
      ∑ γ ∈ R, ρ γ f₁ = c • f₁ ∧ ∑ γ ∈ R, ρ γ f₂ = c • f₂) : ∃ X, IsGraph ρ A S₁ S₂ X := by
  obtain ⟨P, hP⟩ := exists_avg (res ρ _ (sup_stab h₁ h₂)) K (orbit_res horb)
  have key : ∀ (x : G) (R : Finset G) (c : ℂ), R.Nonempty → (∀ γ ∈ R, ∃ a ∈ K, ∃ b ∈ K, γ = a * x * b) →
      ∀ f : ↥(S₁ ⊔ S₂), (∀ k ∈ K, ρ k f = f) → ∑ γ ∈ R, ρ γ f = c • (f : V) →
      P (res ρ _ (sup_stab h₁ h₂) x f) = ((R.card : ℂ)⁻¹ * c) • f := by
    intro x R c hR hγ f hf e
    have hf' : ∀ k ∈ K, res ρ _ (sup_stab h₁ h₂) k f = f := fun k hk => Subtype.ext (hf k hk)
    have e' : ∑ γ ∈ R, res ρ _ (sup_stab h₁ h₂) γ f = c • f := Subtype.ext (by
      rw [Submodule.coe_sum]; exact e)
    have e2 := congrArg P e'
    rw [map_sum, map_smul, hP.self f hf', Finset.sum_congr rfl (g := fun _ => P (res ρ _ (sup_stab h₁ h₂) x f))
      (fun γ hγ' => by
        obtain ⟨a, ha, b, hb, rfl⟩ := hγ γ hγ'
        rw [rho_mul, rho_mul, hf' b hb, hP.tr _ a ha]), Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ] at e2
    have hc : (R.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.card_pos.ne'
    rw [mul_smul, ← e2, smul_smul, inv_mul_cancel₀ hc, one_smul]
  obtain ⟨X, hX⟩ := graph_of_spherical hc hd hK hP (h₁.res le_sup_left) (h₂.res le_sup_right)
    (f₁ := ⟨f₁, Submodule.mem_sup_left hf₁⟩) (f₂ := ⟨f₂, Submodule.mem_sup_right hf₂⟩) hf₁ hf₂
    (fun e => n₁ (congrArg Subtype.val e)) (fun e => n₂ (congrArg Subtype.val e))
    (fun k hk => Subtype.ext (k₁ k hk)) (fun k hk => Subtype.ext (k₂ k hk)) (fun x hx => by
      obtain ⟨R, c, hR, hγ, e1, e2⟩ := hχ x hx
      exact ⟨_, key x R c hR hγ _ k₁ e1, key x R c hR hγ _ k₂ e2⟩)
  exact ⟨_, hX.of_res⟩
end GlobalTheory.HeckeIso
