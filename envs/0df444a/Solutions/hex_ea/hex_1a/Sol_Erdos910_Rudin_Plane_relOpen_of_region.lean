-- Prove2me | solution 1 for Erdos910.Rudin.Plane.relOpen_of_region
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:36:09.192781+00:00
-- url     : https://prove2.me/submissions/e6e3af92-92c6-4ad5-80a5-14c663b639b6

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun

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

theorem mem_rect_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) :
    (x, y) ∈ rect (stage U.k).L :=
  box_subset_rect U (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy)
    ⟨mem_singleton _, mem_singleton _⟩

theorem phi_inj_U {x y x' y' : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (U.i : ℝ) (U.j + 1)) (hy' : y' ∈ Icc (0 : ℝ) 1)
    (h : (stage U.k).φ (x, y) = (stage U.k).φ (x', y')) : x = x' ∧ y = y' := by
  have := (stage U.k).emb.inj (mem_rect_U U hx hy) (mem_rect_U U hx' hy') h
  simpa only [Prod.mk.injEq] using this

theorem mem_I_of_heights {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ Q.I := by
  have : (stage U.k).φ (x, y) ∈ Q.I ∩ U.links := by
    rw [I_inter_links]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  exact this.1

/-- Continuity of the chart of `U`, in the form used below. -/
theorem cont_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ δ > 0, ∀ x' y', x' ∈ Icc (U.i : ℝ) (U.j + 1) → y' ∈ Icc (0 : ℝ) 1 →
      |x' - x| < δ → |y' - y| < δ →
      dist ((stage U.k).φ (x', y')) ((stage U.k).φ (x, y)) < ρ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 (stage U.k).emb.cont _ (mem_rect_U U hx hy) ρ hρ
  refine ⟨δ, hδ, fun x' y' hx' hy' h1 h2 => h _ (mem_rect_U U hx' hy') ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt h1 h2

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

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}
theorem solution {C : Set ℝ} (hCH : C ⊆ heights U) {x₁ x₂ : ℝ}
    (h1 : (U.i : ℝ) ≤ x₁) (h12 : x₁ < x₂) (h2 : x₂ ≤ U.j + 1) {O : Set E} (hO : IsOpen O)
    (hR : Q.I ∩ O = (stage U.k).φ '' (Ioo x₁ x₂ ×ˢ C)) : RelOpen U C := by
  refine ⟨hCH, fun y hy => ?_⟩
  set xm := (x₁ + x₂) / 2 with hxm
  have hxmI : xm ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨by linarith, by linarith⟩
  have hz : (stage U.k).φ (xm, y) ∈ O := by
    have : (stage U.k).φ (xm, y) ∈ Q.I ∩ O := by
      rw [hR]; exact ⟨(xm, y), ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩
    exact this.2
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO _ hz
  obtain ⟨δ, hδ, hc⟩ := cont_U U hxmI (heights_subset_Icc U (hCH hy)) hρ
  refine ⟨δ, hδ, fun y' hy' hyy => ?_⟩
  have hmem : (stage U.k).φ (xm, y') ∈ Q.I ∩ O :=
    ⟨mem_I_of_heights U hxmI hy', hball (hc xm y' hxmI (heights_subset_Icc U hy')
      (by simpa using hδ) hyy)⟩
  rw [hR] at hmem
  obtain ⟨⟨x'', y''⟩, ⟨hx'', hy''⟩, he⟩ := hmem
  have := phi_inj_U U ⟨by linarith [hx''.1], by linarith [hx''.2]⟩
    (heights_subset_Icc U (hCH hy'')) hxmI (heights_subset_Icc U hy') he
  rw [← this.2]; exact hy''
