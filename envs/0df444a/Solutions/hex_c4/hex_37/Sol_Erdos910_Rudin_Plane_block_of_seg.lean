-- Prove2me | solution 1 for Erdos910.Rudin.Plane.block_of_seg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:45:00.323094+00:00
-- url     : https://prove2.me/submissions/0027e802-a85e-47cd-88ff-c734ef66e48a

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_db.hex_c8.Thm_Erdos910_Rudin_Plane_end0_eq
import Theorems.hex_c4.hex_a1.Thm_Erdos910_Rudin_Plane_end1_eq
import Theorems.hex_37.hex_0e.Thm_Erdos910_Rudin_Plane_exists_block_strip
import Theorems.hex_84.hex_04.Thm_Erdos910_Rudin_Plane_tube
import Theorems.hex_d4.hex_97.Thm_Erdos910_Rudin_Plane_near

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

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem Islice_indep {s : ℕ} {x x' y : ℝ} (hxx : InRun (stages S₀ s).L (stages S₀ s).m x x')
    (h : (x, y) ∈ Islice S₀ s) : (x', y) ∈ Islice S₀ s :=
  mem_iInter.2 fun d => approx_indep S₀ d s x x' y hxx (mem_iInter.1 h d)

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

theorem mem_Islice_iff {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) :
    (x, y) ∈ Islice (base planeHomeomorph) (U.k + 1) ↔ y ∈ heights U := by
  obtain ⟨-, hij, -⟩ := Section.bounds U
  have hiX : (U.i : ℝ) ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨le_rfl, by linarith⟩
  exact ⟨fun h => Islice_indep _ (Section.inRun U hx hiX) h,
    fun h => Islice_indep _ (Section.inRun U hiX hx) h⟩

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

theorem I_inter_links :
    Q.I ∩ U.links = (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U) := by
  rw [I_eq U.k, Section.links_eq, ← (stage U.k).emb.inj.image_inter (Islice_subset_rect _ _)
    (box_subset_rect U subset_rfl subset_rfl)]
  congr 1
  ext ⟨x, y⟩
  exact ⟨fun h => ⟨h.2.1, (mem_Islice_iff U h.2.1).1 h.1⟩,
    fun h => ⟨(mem_Islice_iff U h.1).2 h.2, h.1, heights_subset_Icc U h.2⟩⟩

end heights

end Plane

end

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

theorem mem_I_of_heights {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ Q.I := by
  have : (stage U.k).φ (x, y) ∈ Q.I ∩ U.links := by
    rw [I_inter_links]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  exact this.1

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

end Box

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

end sides

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

section exit

variable {X : Type} [TopologicalSpace X]

end exit

section sep

variable {X : Type} [TopologicalSpace X]

end sep

namespace Plane

open Chains
open RudinSeq (Section)

theorem carrier_open (U : Section Q) : U.carrier = Q.I ∩ interior U.links := rfl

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
theorem solution {P₁ P₂ O₁ O₂ : Set E} (hO₁ : IsOpen O₁) (hP₁ : P₁ = Q.I ∩ O₁)
    (hO₂ : IsOpen O₂) (hP₂ : P₂ = Q.I ∩ O₂) {Y U : Section Q} {t x₁ x₂ : ℝ}
    (ht : t ∈ heights Y) (h1 : (Y.i : ℝ) < x₁) (h12 : x₁ < x₂) (h2 : x₂ < Y.j + 1)
    (hc1 : (stage Y.k).φ (x₁, t) ∈ P₁) (hc2 : (stage Y.k).φ (x₂, t) ∈ P₂)
    (hseg : ∀ x ∈ Icc x₁ x₂, (stage Y.k).φ (x, t) ∈ U.carrier) :
    ∃ V Z : Section Q, Z.IsStrip Y ∧ V.IsBlock Z ∧ V.carrier ⊆ U.carrier ∧
      ((V.end0 ⊆ P₁ ∧ V.end1 ⊆ P₂) ∨ (V.end0 ⊆ P₂ ∧ V.end1 ⊆ P₁)) := by
  set φ := (stage Y.k).φ with hφ
  have hx1I : x₁ ∈ Icc (Y.i : ℝ) (Y.j + 1) := ⟨h1.le, by linarith⟩
  have hx2I : x₂ ∈ Icc (Y.i : ℝ) (Y.j + 1) := ⟨by linarith, h2.le⟩
  obtain ⟨δT, hδT, hT⟩ := tube Y (a := x₁) (b := x₂) h1.le h2.le (heights_subset_Icc Y ht)
    isOpen_interior (fun x hx => (hseg x hx).2)
  obtain ⟨δ₁, hδ₁, hn₁⟩ := near Y hO₁ hP₁ hx1I ht hc1
  obtain ⟨δ₂, hδ₂, hn₂⟩ := near Y hO₂ hP₂ hx2I ht hc2
  obtain ⟨δU₁, hδU₁, hnU₁⟩ := near Y isOpen_interior (carrier_open U) hx1I ht
    (hseg x₁ ⟨le_rfl, h12.le⟩)
  obtain ⟨δU₂, hδU₂, hnU₂⟩ := near Y isOpen_interior (carrier_open U) hx2I ht
    (hseg x₂ ⟨h12.le, le_rfl⟩)
  set m := min (min (min δT δ₁) (min δ₂ δU₁)) (min δU₂ (min (x₁ - Y.i) (Y.j + 1 - x₂)))
    with hm
  have hm0 : 0 < m := lt_min (lt_min (lt_min hδT hδ₁) (lt_min hδ₂ hδU₁))
    (lt_min hδU₂ (lt_min (by linarith) (by linarith)))
  set ε := m / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hmle : ∀ z, m ≤ z → ε < z := fun z hz => by linarith
  have e1 : ε < δT := hmle _ (by simp only [hm, min_le_iff, le_refl, true_or])
  have e2 : ε < δ₁ := hmle _ (by simp only [hm, min_le_iff, le_refl, true_or, or_true])
  have e3 : ε < δ₂ := hmle _ (by simp only [hm, min_le_iff, le_refl, true_or, or_true])
  have e4 : ε < δU₁ := hmle _ (by simp only [hm, min_le_iff, le_refl, true_or, or_true])
  have e5 : ε < δU₂ := hmle _ (by simp only [hm, min_le_iff, le_refl, true_or, or_true])
  have e6 : ε < x₁ - Y.i := hmle _ (by simp only [hm, min_le_iff, le_refl, true_or, or_true])
  have e7 : ε < Y.j + 1 - x₂ := hmle _ (by simp only [hm, min_le_iff, le_refl, or_true])
  obtain ⟨V, u, v, g, hor, -, -, hsub, himg, hend, Z, hZ, hVZ⟩ :=
    exists_block_strip Y ht h1 h12 h2 hε0
  have huv : x₁ - ε < min u v ∧ max u v < x₂ + ε := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at h1 h2 <;>
      exact ⟨lt_min (by linarith) (by linarith), max_lt (by linarith) (by linarith)⟩
  have hgt : ∀ τ ∈ heights V, g τ ∈ heights Y ∧ |g τ - t| < ε := fun τ hτ => by
    obtain ⟨h1, h2⟩ := hsub ⟨τ, hτ, rfl⟩
    exact ⟨h1, by rw [abs_lt]; constructor <;> linarith [h2.1, h2.2]⟩
  refine ⟨V, Z, hZ, hVZ, ?_, ?_⟩
  · rw [carrier_eq, himg _ subset_rfl]
    rintro _ ⟨⟨x, _⟩, ⟨hx, ⟨τ, hτ, rfl⟩⟩, rfl⟩
    obtain ⟨hτY, hτt⟩ := hgt τ hτ
    have hxa : x₁ - ε < x := lt_trans huv.1 hx.1
    have hxb : x < x₂ + ε := lt_trans hx.2 huv.2
    have hxY : x ∈ Icc (Y.i : ℝ) (Y.j + 1) := ⟨by linarith, by linarith⟩
    rcases lt_or_ge x x₁ with hx1 | hx1
    · exact hnU₁ x hxY _ hτY (by rw [abs_lt]; constructor <;> linarith) (by linarith)
    rcases le_or_gt x x₂ with hx2 | hx2
    · exact ⟨mem_I_of_heights Y hxY hτY,
        hT x ⟨hx1, hx2⟩ _ (heights_subset_Icc Y hτY) (by linarith)⟩
    · exact hnU₂ x hxY _ hτY (by rw [abs_lt]; constructor <;> linarith) (by linarith)
  · have pt1 : ∀ w, |w - x₁| < ε → ∀ τ ∈ heights V, φ (w, g τ) ∈ P₁ := fun w hw τ hτ =>
      hn₁ w ⟨by rw [abs_lt] at hw; linarith [hw.1], by rw [abs_lt] at hw; linarith [hw.2]⟩ _
        (hgt τ hτ).1 (by linarith) (by linarith [(hgt τ hτ).2])
    have pt2 : ∀ w, |w - x₂| < ε → ∀ τ ∈ heights V, φ (w, g τ) ∈ P₂ := fun w hw τ hτ =>
      hn₂ w ⟨by rw [abs_lt] at hw; linarith [hw.1], by rw [abs_lt] at hw; linarith [hw.2]⟩ _
        (hgt τ hτ).1 (by linarith) (by linarith [(hgt τ hτ).2])
    have hE0 : ∀ P : Set E, (∀ τ ∈ heights V, φ (u, g τ) ∈ P) → V.end0 ⊆ P := by
      intro P hP
      rw [end0_eq]
      rintro _ ⟨⟨a, τ⟩, ⟨ha, hτ⟩, rfl⟩
      rw [mem_singleton_iff] at ha
      simp only at ha; subst ha
      rw [(hend τ hτ).1]; exact hP τ hτ
    have hE1 : ∀ P : Set E, (∀ τ ∈ heights V, φ (v, g τ) ∈ P) → V.end1 ⊆ P := by
      intro P hP
      rw [end1_eq]
      rintro _ ⟨⟨a, τ⟩, ⟨ha, hτ⟩, rfl⟩
      rw [mem_singleton_iff] at ha
      simp only at ha; subst ha
      rw [(hend τ hτ).2]; exact hP τ hτ
    rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hE0 _ (pt1 u hu), hE1 _ (pt2 v hv)⟩
    · exact Or.inr ⟨hE0 _ (pt2 u hu), hE1 _ (pt1 v hv)⟩
