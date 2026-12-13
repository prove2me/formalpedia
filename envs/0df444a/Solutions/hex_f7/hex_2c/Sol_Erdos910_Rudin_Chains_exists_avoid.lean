-- Prove2me | solution 1 for Erdos910.Rudin.Chains.exists_avoid
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:33:17.43312+00:00
-- url     : https://prove2.me/submissions/2a72b747-783c-4951-8775-24c5640c20ae

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart
import Theorems.hex_06.hex_5c.Thm_Erdos910_Rudin_Chains_J_child_subset
import Theorems.hex_75.hex_ee.Thm_Erdos910_Rudin_Chains_IsPiece_lane2_c

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Nat

variable {N u k L m L' m' : ℕ}

end Nat

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

namespace Piece

end Piece

open Piece

variable {S₀}

theorem child_mem {s a b d : ℕ} {pc ch : Piece} (hpc : pc ∈ pieces S₀ s a b d)
    (hch : ch ∈ children S₀ (s + d) pc) : ch ∈ pieces S₀ s a b (d + 1) :=
  List.mem_flatMap.2 ⟨pc, hpc, hch⟩

namespace Piece

theorem hgt_lane1 (N u : ℕ) (pc : Piece) (y : ℝ) :
    (lane1 N u pc).hgt y = pc.hgt ((1 + y) / N) := by
  simp only [hgt, lane1]; ring

theorem hgt_lane2 (N u k : ℕ) (pc : Piece) (y : ℝ) :
    (lane2 N u k pc).hgt y = pc.hgt ((5 - y) / N) := by
  simp only [hgt, lane2]; ring

theorem hgt_injective {pc : Piece} (hσ : pc.σ ≠ 0) (hP : pc.P ≠ 0) : Function.Injective pc.hgt := by
  intro y y' h
  have : pc.σ * (y - y') / pc.P = 0 := by simp only [hgt] at h; linear_combination h
  rcases div_eq_zero_iff.1 this with h' | h'
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' hσ
    · linarith
  · exact absurd h' hP

theorem disjoint_J_lanes {N : ℕ} (hN : 1 ≤ N) (u k : ℕ) {pc : Piece} (hσ : pc.σ ≠ 0)
    (hP : pc.P ≠ 0) : Disjoint (lane1 N u pc).J (lane2 N u k pc).J := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
  rw [hgt_lane1, hgt_lane2] at he
  have := hgt_injective hσ hP he
  rw [div_left_inj' hN'.ne'] at this
  linarith [hy.2, hy'.2]

end Piece

theorem IsPiece.sigma_ne {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) : pc.σ ≠ 0 := by
  rcases h.sign with h | h <;> rw [h] <;> norm_num

theorem lane1_mem_children (n : ℕ) (pc : Piece) (hc : (stages S₀ n).m + 1 ≤ pc.c) :
    lane1 (numN S₀ n) (numU S₀ n) pc ∈ children S₀ n pc := by
  unfold children; rw [if_pos hc]; simp

theorem lane2_mem_children (n : ℕ) (pc : Piece) :
    lane2 (numN S₀ n) (numU S₀ n) (numK S₀ n) pc ∈ children S₀ n pc := by
  unfold children; split_ifs <;> simp

theorem exists_two {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) {d : ℕ}
    {pc : Piece} (hpc : pc ∈ pieces S₀ s a b d) :
    ∃ g₁ ∈ pieces S₀ s a b (d + 1 + 1), ∃ g₂ ∈ pieces S₀ s a b (d + 1 + 1),
      g₁.J ⊆ pc.J ∧ g₂.J ⊆ pc.J ∧ Disjoint g₁.J g₂.J := by
  have hpi := isPiece_of_mem hab d pc hpc
  have hN := (nums_spec S₀ (s + d)).1.six_le
  by_cases hc : (stages S₀ (s + d)).m + 1 ≤ pc.c
  · have h1 := child_mem hpc (lane1_mem_children (s + d) pc hc)
    have h2 := child_mem hpc (lane2_mem_children (s + d) pc)
    have g1 := child_mem h1 (lane2_mem_children (s + (d + 1)) _)
    have g2 := child_mem h2 (lane2_mem_children (s + (d + 1)) _)
    refine ⟨_, g1, _, g2, (J_child_subset _ (lane2_mem_children _ _)).trans
      (J_child_subset _ (lane1_mem_children _ _ hc)),
      (J_child_subset _ (lane2_mem_children _ _)).trans
      (J_child_subset _ (lane2_mem_children _ _)), ?_⟩
    exact (disjoint_J_lanes (by omega) _ _ hpi.sigma_ne hpi.P_pos.ne').mono
      (J_child_subset _ (lane2_mem_children _ _)) (J_child_subset _ (lane2_mem_children _ _))
  · have h2 := child_mem hpc (lane2_mem_children (s + d) pc)
    have hc' := hpi.lane2_c
    have hpi2 := isPiece_of_mem hab _ _ h2
    have hN' := (nums_spec S₀ (s + (d + 1))).1.six_le
    have g1 := child_mem h2 (lane1_mem_children (s + (d + 1)) _ hc')
    have g2 := child_mem h2 (lane2_mem_children (s + (d + 1)) _)
    refine ⟨_, g1, _, g2, (J_child_subset _ (lane1_mem_children _ _ hc')).trans
      (J_child_subset _ (lane2_mem_children _ _)),
      (J_child_subset _ (lane2_mem_children _ _)).trans
      (J_child_subset _ (lane2_mem_children _ _)), ?_⟩
    exact disjoint_J_lanes (by omega) _ _ hpi2.sigma_ne hpi2.P_pos.ne'

end Chains

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}
theorem solution {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) (F : Finset ℝ) :
    ∀ d, ∀ pc ∈ pieces S₀ s a b d, ∃ D, ∃ pc' ∈ pieces S₀ s a b D,
      pc'.J ⊆ pc.J ∧ Disjoint pc'.J (F : Set ℝ) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact fun d pc hpc => ⟨d, pc, hpc, subset_rfl, by simp⟩
  | insert f F hf ih =>
    intro d pc hpc
    obtain ⟨D, pc', hpc', hJ, hF⟩ := ih d pc hpc
    obtain ⟨g₁, hg₁, g₂, hg₂, h1, h2, h12⟩ := exists_two hab hpc'
    rw [Finset.coe_insert]
    by_cases hf1 : f ∈ g₁.J
    · exact ⟨_, g₂, hg₂, h2.trans hJ, disjoint_insert_right.2
        ⟨fun h => Set.disjoint_left.1 h12 hf1 h, hF.mono_left h2⟩⟩
    · exact ⟨_, g₁, hg₁, h1.trans hJ, disjoint_insert_right.2 ⟨hf1, hF.mono_left h1⟩⟩
