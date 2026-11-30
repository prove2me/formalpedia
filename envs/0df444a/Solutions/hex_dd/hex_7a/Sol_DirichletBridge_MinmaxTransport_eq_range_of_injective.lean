-- Prove2me | solution 1 for DirichletBridge.MinmaxTransport.eq_range_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:35.329134+00:00
-- url     : https://prove2.me/submissions/8cab03b4-97a9-4f6b-a29e-a44840f96a64

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_95.hex_f1.Thm_DirichletBridge_MinmaxTransport_le_of_map

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
open DirichletBridge DirichletBridge.MinmaxTransport
variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
namespace DirichletBridge.MinmaxTransport
theorem _root_.solution (P : U →ₗ[ℝ] W) (hP : Function.Injective P)
    (R : U → ENNReal) (Q : W → ENNReal) (hR : ∀ u, Q (P u) = R u) (j : ℕ) :
    minmax P.range Q j = minmax ⊤ R j := by
  obtain ⟨L, hL⟩ := P.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hP)
  have hLP : ∀ u, L (P u) = u := by
    intro u
    exact congrArg (fun f : U →ₗ[ℝ] U => f u) hL
  apply le_antisymm
  · exact le_of_map (S := ⊤) (T := P.range) P (fun u _ => ⟨u, rfl⟩)
      (fun u _ hu => hP (by simpa using hu)) (fun u _ _ => (hR u).le) j
  · apply le_of_map (S := P.range) (T := ⊤) L (fun _ _ => Submodule.mem_top)
    · rintro v ⟨u, rfl⟩ hu
      rw [hLP] at hu
      rw [hu, map_zero]
    · rintro v ⟨u, rfl⟩ _
      rw [hLP, hR]
end DirichletBridge.MinmaxTransport
