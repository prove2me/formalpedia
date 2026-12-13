-- Prove2me | solution 1 for Erdos910.Rudin.split_preimage
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:30:42.875845+00:00
-- url     : https://prove2.me/submissions/4f8fd4ea-1afb-4c11-85e6-25ddf3aec981

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
variable {Z : Type*} [TopologicalSpace Z]
theorem solution [T2Space Z] {K : Set (ℝ × ℝ)} {φ : ℝ × ℝ → Z} (hK : IsCompact K)
    (hφ : ContinuousOn φ K) (hinj : InjOn φ K) {X : Set Z} (hXp : IsPreconnected X)
    (hXc : IsClosed X) (hXK : X ⊆ φ '' K) {A B : Set (ℝ × ℝ)} (hA : IsClosed A)
    (hB : IsClosed B) (hcov : ∀ p ∈ K, φ p ∈ X → p ∈ A ∨ p ∈ B)
    (hdis : ∀ p ∈ K, φ p ∈ X → p ∈ A → p ∉ B) :
    (∀ p ∈ K, φ p ∈ X → p ∈ A) ∨ (∀ p ∈ K, φ p ∈ X → p ∈ B) := by
  set P := K ∩ φ ⁻¹' X with hP
  have hPc : IsCompact P :=
    hK.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed hK.isClosed hXc) inter_subset_left
  have himg : ∀ C : Set (ℝ × ℝ), IsClosed C → IsClosed (φ '' (P ∩ C)) := fun C hC =>
    ((hPc.inter_right hC).image_of_continuousOn
      (hφ.mono (inter_subset_left.trans inter_subset_left))).isClosed
  have hXsub : X ⊆ φ '' (P ∩ A) ∪ φ '' (P ∩ B) := by
    intro x hx
    obtain ⟨p, hpK, rfl⟩ := hXK hx
    rcases hcov p hpK hx with h | h
    · exact Or.inl ⟨p, ⟨⟨hpK, hx⟩, h⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨⟨hpK, hx⟩, h⟩, rfl⟩
  have hempty : X ∩ (φ '' (P ∩ A) ∩ φ '' (P ∩ B)) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨-, ⟨a, ⟨⟨haK, haX⟩, haA⟩, rfl⟩, ⟨b, ⟨⟨hbK, -⟩, hbB⟩, hab⟩⟩
    refine hdis a haK haX haA ?_
    rw [← hinj hbK haK hab]
    exact hbB
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hXp _ _ (himg A hA) (himg B hB) hXsub
      hempty with h | h
  · left
    intro p hpK hpX
    obtain ⟨a, ⟨⟨haK, -⟩, haA⟩, hap⟩ := h hpX
    rwa [hinj haK hpK hap] at haA
  · right
    intro p hpK hpX
    obtain ⟨a, ⟨⟨haK, -⟩, haB⟩, hap⟩ := h hpX
    rwa [hinj haK hpK hap] at haB
