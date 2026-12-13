-- Prove2me | solution 1 for Erdos910.Rudin.Plane.GB.mono
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:40:02.530804+00:00
-- url     : https://prove2.me/submissions/548ad130-cc54-4e76-a651-096f0f0712ed

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools
import Theorems.hex_12.hex_e9.Thm_Erdos910_Rudin_Plane_Box_Ok_reg_eq
import Theorems.hex_bf.hex_dd.Thm_Erdos910_Rudin_Plane_near_e0
import Theorems.hex_48.hex_c4.Thm_Erdos910_Rudin_Plane_near_e1
import Theorems.hex_3b.hex_5e.Thm_Erdos910_Rudin_Plane_mem_closure_of_seg
import Theorems.hex_a4.hex_e3.Thm_Erdos910_Rudin_Plane_mem_closure_of_seg_prime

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

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

end heights

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

namespace RudinSeq.Section

variable {E : Type} [MetricSpace E] {Q : RudinSeq E}

theorem IsStrip.trans {U V W : Section Q} (hWV : W.IsStrip V) (hVU : V.IsStrip U) :
    W.IsStrip U :=
  ⟨hWV.1.trans hVU.1, hWV.2.trans hVU.2⟩

end RudinSeq.Section

namespace Plane

open Chains
open RudinSeq (Section)

end Plane

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section helpers

variable (U : Section Q)

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

theorem Ok.a_mem (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Icc (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

theorem Ok.y_mem (h : β.Ok U) {y : ℝ} (hy : y ∈ β.C) : y ∈ Icc (0 : ℝ) 1 :=
  heights_subset_Icc U (h.2.2.2.1 hy)

end Box

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

end sides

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
variable {U : Section Q}
theorem solution {S : Set E} {β : Box} (hSc : IsClosed S) (hβ : β.Ok U) (hG : GB U S β)
    {C' : Set ℝ} (hC' : RelOpen U C') (hCC : C' ⊆ β.C) : GB U S ⟨β.a, β.b, C'⟩ := by
  obtain ⟨hSe, A', B', hsp⟩ := hG
  have hsp' := hsp
  obtain ⟨hAB, hd, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, -, -⟩ := hsp'
  set β' : Box := ⟨β.a, β.b, C'⟩ with hβ'def
  have hβ' : β'.Ok U := ⟨hβ.1, hβ.2.1, hβ.2.2.1, hC'⟩
  obtain ⟨O', hO', hreg'⟩ := hβ'.reg_eq
  have hsub : β'.reg U ⊆ β.reg U := image_mono (prod_mono subset_rfl hCC)
  have he0 : β'.e0 U ⊆ β.e0 U := image_mono (prod_mono subset_rfl hCC)
  have he1 : β'.e1 U ⊆ β.e1 U := image_mono (prod_mono subset_rfl hCC)
  refine ⟨hSe.mono_right (union_subset_union he0 he1), A' ∩ β'.reg U, B' ∩ β'.reg U,
    ?_, hd.mono inter_subset_left inter_subset_left,
    ⟨OA ∩ O', hOA.inter hO', by rw [hA, hreg']; ext; simp only [mem_inter_iff]; tauto⟩,
    ⟨OB ∩ O', hOB.inter hO', by rw [hB, hreg']; ext; simp only [mem_inter_iff]; tauto⟩, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨hw, hwS⟩
      have : w ∈ A' ∪ B' := by rw [← hAB]; exact ⟨hsub hw, hwS⟩
      rcases this with h | h
      exacts [Or.inl ⟨h, hw⟩, Or.inr ⟨h, hw⟩]
    · rintro (⟨h, hw⟩ | ⟨h, hw⟩)
      · have : w ∈ A' ∪ B' := Or.inl h
        rw [← hAB] at this; exact ⟨hw, this.2⟩
      · have : w ∈ A' ∪ B' := Or.inr h
        rw [← hAB] at this; exact ⟨hw, this.2⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    obtain ⟨η, hη, hnear⟩ := near_e0 hSc hβ hSe hsp (hCC hy)
    set s := min (β.a + η) β.b with hsdef
    have hs : β.a < s := lt_min (by linarith) hβ.2.1
    refine mem_closure_of_seg hs (fun t ht => hβ.a_mem ⟨ht.1, ht.2.trans (min_le_right _ _)⟩)
      (hβ.y_mem (hCC hy)) fun x hx => ⟨hnear x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩ y (hCC hy)
        (by simpa using hη), ⟨(x, y), ⟨⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩, hy⟩, rfl⟩⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    obtain ⟨η, hη, hnear⟩ := near_e1 hSc hβ hSe hsp (hCC hy)
    set s := max (β.b - η) β.a with hsdef
    have hs : s < β.b := max_lt (by linarith) hβ.2.1
    refine mem_closure_of_seg_prime hs (fun t ht => hβ.a_mem ⟨(le_max_right _ _).trans ht.1, ht.2⟩)
      (hβ.y_mem (hCC hy)) fun x hx => ⟨hnear x ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩ y (hCC hy)
        (by simpa using hη), ⟨(x, y), ⟨⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩, hy⟩, rfl⟩⟩
