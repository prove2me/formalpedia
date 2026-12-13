-- Prove2me | solution 1 for Erdos910.Rudin.Plane.end0_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:40:02.384215+00:00
-- url     : https://prove2.me/submissions/5229fad1-89cd-4c0b-818e-3ff770e3f1c4

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product
import Theorems.hex_1b.hex_e3.Thm_Erdos910_Rudin_Plane_frontier_carrier

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem approx_succ_subset_orect (s d : ℕ) (h : approx S₀ (s + 1) d ⊆ rect (stages S₀ (s + 1)).L) :
    approx S₀ s (d + 1) ⊆ orect (stages S₀ s).L := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
  exact (image_mono h).trans hs.mapsTo.image_subset

theorem approx_subset_rect (s d : ℕ) : approx S₀ s d ⊆ rect (stages S₀ s).L := by
  induction d generalizing s with
  | zero => exact subset_rfl
  | succ d ih => exact (approx_succ_subset_orect S₀ s d (ih _)).trans (orect_subset_rect _)

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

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

theorem Section.bounds : (1 : ℝ) ≤ U.i ∧ (U.i : ℝ) ≤ U.j ∧ (U.j : ℝ) + 2 ≤ (stage U.k).L :=
  ⟨by exact_mod_cast U.one_le_i, by exact_mod_cast U.i_le_j,
    by exact_mod_cast (U.j_lt : U.j + 1 < (stage U.k).L)⟩

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

end heights

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (U : Section Q)
theorem solution : U.end0 = (stage U.k).φ '' ({(U.i : ℝ)} ×ˢ heights U) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hinj := (stage U.k).emb.inj
  have hsub := box_subset_rect U subset_rfl (heights_subset_Icc U)
  have hc : ((U.i - 1 : ℕ) : ℝ) = U.i - 1 := by rw [Nat.cast_sub U.one_le_i]; simp
  have hlr : slink (U.i - 1) ⊆ rect (stage U.k).L :=
    slink_subset_rect (by have := U.i_le_j; have : U.j + 1 < (stage U.k).L := U.j_lt; omega)
  ext p
  simp only [RudinSeq.Section.end0, mem_inter_iff, frontier_carrier]
  constructor
  · rintro ⟨⟨x, y, hx, hy, rfl⟩, ⟨q, hq, he⟩⟩
    have hxI : x ∈ Icc (U.i : ℝ) (U.j + 1) := by
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩
    have := hinj (hlr hq) (hsub ⟨hxI, hy⟩) he
    subst this
    obtain ⟨⟨-, hq2⟩, -⟩ := hq
    rw [hc] at hq2
    rcases hx with rfl | rfl
    · exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
    · simp only at hq2; exfalso; linarith
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hx
    subst hx
    refine ⟨⟨_, y, Or.inl rfl, hy, rfl⟩, ⟨(U.i, y), ⟨⟨?_, ?_⟩, heights_subset_Icc U hy⟩, rfl⟩⟩
    · rw [hc]; linarith
    · rw [hc]; linarith
