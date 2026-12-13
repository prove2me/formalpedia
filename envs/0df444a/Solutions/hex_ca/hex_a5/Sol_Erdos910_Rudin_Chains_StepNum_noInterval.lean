-- Prove2me | solution 1 for Erdos910.Rudin.Chains.StepNum.noInterval
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:33:17.479219+00:00
-- url     : https://prove2.me/submissions/56f2cba7-0de9-43ac-a83f-e97e8543c2c7

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product
import Theorems.hex_6b.hex_dc.Thm_Erdos910_Rudin_Chains_StepNum_decode
import Theorems.hex_50.hex_ea.Thm_Erdos910_Rudin_Chains_StepNum_run1
import Theorems.hex_48.hex_5b.Thm_Erdos910_Rudin_Chains_StepNum_run2

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

theorem Good.bounds {L m : ℕ} {x : ℝ} (hmL : m + 2 ≤ L) (h : Good L m x) :
    1 ≤ x ∧ x ≤ (L : ℝ) - 1 := by
  have : (m : ℝ) + 2 ≤ L := by exact_mod_cast hmL
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

end heights

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn
theorem solution {A : Set (ℝ × ℝ)} (hA : A ⊆ rect L') {δ : ℝ} (hδ : 0 ≤ δ)
    (hind : ∀ x y₁ y₂, Good L' m' x → (∀ y ∈ Icc y₁ y₂, (x, y) ∈ A) → y₂ - y₁ ≤ δ)
    {x y₁ y₂ : ℝ} (hx : Good L m x) (h : ∀ y ∈ Icc y₁ y₂, (x, y) ∈ stepMap N u k '' A) :
    y₂ - y₁ ≤ δ / N := by
  have hN0 := hn.N_pos
  rcases lt_or_ge y₂ y₁ with hy | hy
  · have : 0 ≤ δ / N := div_nonneg hδ hN0.le
    linarith
  have dec : ∀ y ∈ Icc y₁ y₂, ∃ p ∈ A, ((m : ℝ) + 1 ≤ x ∧ p = (x * N - u, N * y - 1) ∧ y ≤ 2 / N) ∨
      (p = (u + 2 * k + 1 - x * N, 5 - N * y) ∧ 4 / N ≤ y) := by
    intro y hy
    obtain ⟨p, hpA, hMp⟩ := h y hy
    exact ⟨p, hpA, hn.decode hx (hA hpA) hMp⟩
  have h24 : 2 / (N : ℝ) < 4 / N := div_lt_div_of_pos_right (by norm_num) hN0
  rw [le_div_iff₀ hN0]
  obtain ⟨p₁, -, h₁⟩ := dec y₁ ⟨le_rfl, hy⟩
  obtain ⟨p₂, -, h₂⟩ := dec y₂ ⟨hy, le_rfl⟩
  rcases h₁ with ⟨hxm, -, hy₁⟩ | ⟨-, hy₁⟩
  · rcases h₂ with ⟨-, -, hy₂⟩ | ⟨-, hy₂⟩
    · -- everything in the outgoing lane
      have hr : x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1) := ⟨hxm, (hx.bounds hn.hmL).2⟩
      have := hind (x * N - u) (N * y₁ - 1) (N * y₂ - 1) (Or.inl (hn.run1 hr)) ?_
      · linarith
      intro w hw
      have hwy : (w + 1) / N ∈ Icc y₁ y₂ := by
        constructor
        · rw [le_div_iff₀ hN0]; linarith [hw.1]
        · rw [div_le_iff₀ hN0]; linarith [hw.2]
      obtain ⟨p, hpA, H⟩ := dec _ hwy
      rcases H with ⟨-, rfl, -⟩ | ⟨-, H⟩
      · convert hpA using 2
        field_simp
        ring
      · exfalso; linarith [hwy.2]
    · -- a height between the lanes would have no preimage
      exfalso
      have h3 : 3 / (N : ℝ) ∈ Icc y₁ y₂ := by
        constructor
        · exact hy₁.trans (div_le_div_of_nonneg_right (by norm_num) hN0.le)
        · exact (div_le_div_of_nonneg_right (by norm_num) hN0.le).trans hy₂
      obtain ⟨p, -, H⟩ := dec _ h3
      rcases H with ⟨-, -, H⟩ | ⟨-, H⟩
      · have := div_lt_div_of_pos_right (show (2 : ℝ) < 3 by norm_num) hN0
        linarith
      · have := div_lt_div_of_pos_right (show (3 : ℝ) < 4 by norm_num) hN0
        linarith
  · -- everything in the returning lane
    have := hind (u + 2 * k + 1 - x * N) (5 - N * y₂) (5 - N * y₁) (Or.inr (hn.run2 hx)) ?_
    · linarith
    intro w hw
    have hwy : (5 - w) / N ∈ Icc y₁ y₂ := by
      constructor
      · rw [le_div_iff₀ hN0]; linarith [hw.2]
      · rw [div_le_iff₀ hN0]; linarith [hw.1]
    obtain ⟨p, hpA, H⟩ := dec _ hwy
    rcases H with ⟨-, -, H⟩ | ⟨rfl, -⟩
    · exfalso; linarith [hwy.1]
    · convert hpA using 2
      field_simp
      ring
