-- Prove2me | solution 1 for Erdos910.Rudin.Plane.exists_lane_link
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:30:42.843886+00:00
-- url     : https://prove2.me/submissions/6a180034-3461-4974-bb0a-9e8c81c885be

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

theorem link_eq (k l : ℕ) : (Q.Γ k).link l = (stage k).φ '' slink l := rfl

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution (n ℓ : ℕ) (hℓ : ℓ < (stage n).L) :
    ∃ A, (stage (n + 1)).m + 1 ≤ A ∧ A < (stage (n + 1)).L ∧
      (Q.Γ (n + 1)).link A ⊆ (Q.Γ n).link ℓ ∧
      numU (base planeHomeomorph) (n + 1) + 2 * numK (base planeHomeomorph) (n + 1) ≤
        A + ℓ * numN (base planeHomeomorph) (n + 1) + 1 ∧
      A + ℓ * numN (base planeHomeomorph) (n + 1) ≤
        numU (base planeHomeomorph) (n + 1) + 2 * numK (base planeHomeomorph) (n + 1) := by
  obtain ⟨hn, hM⟩ := nums_spec (base planeHomeomorph) (n + 1)
  have hL' : (stage (n + 1)).L = numU (base planeHomeomorph) (n + 1) +
      2 * numK (base planeHomeomorph) (n + 1) := hn.hL'
  have hm' : (stage (n + 1)).m = numK (base planeHomeomorph) (n + 1) := hn.hm'
  have hφ : (stage (n + 1)).φ = (stage n).φ ∘ stepOf (base planeHomeomorph) (n + 1) :=
    phi_succ _ (n + 1)
  simp only [hL', hm', link_eq, hφ, image_comp]
  have hmL : (stage n).m + 2 ≤ (stage n).L := (stage n).lt
  have hℓ' : ℓ < (stages (base planeHomeomorph) (n + 1)).L := hℓ
  have hmL' : (stages (base planeHomeomorph) (n + 1)).m + 2 ≤
      (stages (base planeHomeomorph) (n + 1)).L := hmL
  generalize numN (base planeHomeomorph) (n + 1) = N at hn hM ⊢
  generalize numU (base planeHomeomorph) (n + 1) = u at hn hM ⊢
  generalize numK (base planeHomeomorph) (n + 1) = k at hn hM ⊢
  generalize (stages (base planeHomeomorph) (n + 1)).L = L at hn hℓ' hmL' ⊢
  generalize (stages (base planeHomeomorph) (n + 1)).m = m at hn hmL' ⊢
  obtain ⟨hu, hk⟩ := hn.nat
  have hN := hn.six_le
  have hN0 : (0 : ℝ) < N := hn.N_pos
  have huR : (u : ℝ) = m * N + 1 := hn.hu
  have hkR : (k : ℝ) = ((L : ℝ) - 1 - m) * N := hn.hk
  have hm3 := Nat.mul_le_mul_right N (show ℓ + 1 ≤ L by omega)
  simp only [Nat.succ_mul] at hm3
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum : (u : ℝ) + k = L * N - N + 1 := by rw [huR, hkR]; ring
  have hm5 := Nat.mul_le_mul_right N hmL'
  simp only [Nat.add_mul] at hm5
  -- the image of a link of the lane is in link `ℓ`, given its first coordinates
  have key : ∀ A : ℕ, (k : ℝ) + 1 ≤ A → (ℓ : ℝ) * N ≤ u + 2 * k - A →
      (u : ℝ) + 2 * k + 1 - A ≤ (ℓ + 1) * N →
      stepOf (base planeHomeomorph) (n + 1) '' slink A ⊆ slink ℓ := by
    rintro A hA h1 h2 _ ⟨p, hp, rfl⟩
    rw [hM, stepMap_of_ge (by linarith [hp.1.1])]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hN0]; linarith [hp.1.2]
    · rw [div_le_iff₀ hN0]; linarith [hp.1.1]
    · exact div_nonneg (by linarith [hp.2.2]) hN0.le
    · rw [div_le_iff₀ hN0]
      have : (6 : ℝ) ≤ N := by exact_mod_cast hN
      linarith [hp.2.1]
  by_cases hlast : ℓ + 1 = L
  · have hlN : ℓ * N + N = L * N := by rw [← hlast, Nat.succ_mul]
    have hlNR : (ℓ : ℝ) * N + N = L * N := by exact_mod_cast hlN
    refine ⟨k + 1, le_rfl, by omega, image_mono (key _ (by push_cast; linarith) ?_ ?_), by omega,
      by omega⟩
    · push_cast; linarith
    · push_cast; linarith
  · have hle : ℓ * N + 1 ≤ u + 2 * k := by omega
    have hcast : ((u + 2 * k - ℓ * N - 1 : ℕ) : ℝ) = u + 2 * k - ℓ * N - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hm4 := Nat.mul_le_mul_right N (show ℓ + 2 ≤ L by omega)
    simp only [Nat.succ_mul] at hm4
    have hm4R : (ℓ : ℝ) * N + N + N ≤ L * N := by exact_mod_cast hm4
    refine ⟨u + 2 * k - ℓ * N - 1, by omega, by omega, image_mono (key _ ?_ ?_ ?_), by omega,
      by omega⟩
    · rw [hcast]; linarith
    · rw [hcast]; linarith
    · rw [hcast]; linarith
