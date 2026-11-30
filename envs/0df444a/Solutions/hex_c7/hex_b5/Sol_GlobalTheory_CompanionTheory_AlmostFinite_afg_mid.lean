-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.afg_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:37.196497+00:00
-- url     : https://prove2.me/submissions/323f5f00-0bda-4f8f-ac26-fee3f99a901d

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_35.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClass
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_AlmostFinite_af_of_afg
import Theorems.hex_e3.hex_23.Thm_GlobalTheory_CompanionTheory_AlmostFinite_exists_fg_map_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
variable {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace GlobalTheory.CompanionTheory.AlmostFinite
theorem _root_.solution {I : Ideal R} {c : R} (hI : I.FG) (hnil : IsNilpotent I)
    (hc : ∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hfg : Function.Exact f g) (h₁ : AFG c M₁) (h₃ : AFG c M₃) : AFG c M₂ := by
  obtain ⟨a, G₃, hG₃, hG₃le, ha⟩ := af_of_afg hI hnil hc h₃ (LinearMap.range g)
  obtain ⟨G', hG', rfl⟩ := exists_fg_map_eq g hG₃ hG₃le
  obtain ⟨b, N₁, hN₁, hb⟩ := h₁
  refine ⟨b + a, G' ⊔ N₁.map f, hG'.sup (hN₁.map f), fun x => ?_⟩
  obtain ⟨y, hy, hyx⟩ := (Submodule.mem_map).1 (ha (g x) ⟨x, rfl⟩)
  obtain ⟨z, hz⟩ := (hfg (c ^ a • x - y)).1 (by rw [map_sub, map_smul, hyx, sub_self])
  have e : c ^ (b + a) • x = c ^ b • y + f (c ^ b • z) := by
    rw [map_smul, hz, pow_add, mul_smul, smul_sub]; abel
  rw [e]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (G'.smul_mem _ hy))
    (Submodule.mem_sup_right (Submodule.mem_map_of_mem (hb z)))
end GlobalTheory.CompanionTheory.AlmostFinite
