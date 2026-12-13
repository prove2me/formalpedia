-- Prove2me | solution 1 for Erdos910.Rudin.Plane.cross_of_seg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:46:02.669202+00:00
-- url     : https://prove2.me/submissions/3ab29cea-e0a6-4074-a106-1d18ba90a50c

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_54.hex_dc.Thm_Erdos910_Rudin_Plane_exists_block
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

theorem seg_cases {xs xp xf x ε : ℝ} (hf1 : xs - 2 * ε < xf) (hf2 : xf < xs + 2 * ε)
    (hx : x ∈ uIcc xf xp) : x ∈ uIcc xs xp ∨ |x - xs| < 2 * ε := by
  rw [mem_uIcc] at hx ⊢
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases le_total xs x with h | h <;>
    rcases le_total x xp with h' | h' <;>
    first
    | (left; left; constructor <;> linarith)
    | (left; right; constructor <;> linarith)
    | (right; rw [abs_sub_lt_iff]; constructor <;> linarith)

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
theorem solution {S P P' OP : Set E} (hOP : IsOpen OP) (hP : P = Q.I ∩ OP)
    (hPP' : Disjoint P P')
    (hsplit : ∀ R : Section Q, (R.carrier ∩ S).Nonempty → (P' ∩ R.carrier).Nonempty)
    (U Y : Section Q) {t xs xp : ℝ} (ht : t ∈ heights Y) (hxs : xs ∈ Ioo (Y.i : ℝ) (Y.j + 1))
    (hxp : xp ∈ Ioo (Y.i : ℝ) (Y.j + 1)) (hs : (stage Y.k).φ (xs, t) ∈ S)
    (hp : (stage Y.k).φ (xp, t) ∈ P) (hseg : ∀ x ∈ uIcc xs xp, (stage Y.k).φ (x, t) ∈ U.carrier) :
    Cross Y U P P' := by
  set φ := (stage Y.k).φ with hφ
  have hxsI : xs ∈ Icc (Y.i : ℝ) (Y.j + 1) := Ioo_subset_Icc_self hxs
  have hxpI : xp ∈ Icc (Y.i : ℝ) (Y.j + 1) := Ioo_subset_Icc_self hxp
  obtain ⟨δT, hδT, hT⟩ := tube Y (a := min xs xp) (b := max xs xp) (le_min hxsI.1 hxpI.1)
    (max_le hxsI.2 hxpI.2) (heights_subset_Icc Y ht) isOpen_interior
    (fun x hx => interior_mono subset_rfl (hseg x (by rw [uIcc]; exact hx)).2)
  obtain ⟨δP, hδP, hnP⟩ := near Y hOP hP hxpI ht hp
  obtain ⟨δU, hδU, hnU⟩ := near Y isOpen_interior (carrier_open U) hxsI ht
    (hseg xs left_mem_uIcc)
  set ε := min (min (min δT δP) δU) (min (xs - Y.i) (Y.j + 1 - xs)) / 4 with hε
  have hε0 : 0 < ε := by
    have : 0 < min (min (min δT δP) δU) (min (xs - Y.i) (Y.j + 1 - xs)) :=
      lt_min (lt_min (lt_min hδT hδP) hδU) (lt_min (by linarith [hxs.1]) (by linarith [hxs.2]))
    positivity
  have hm := min_le_left (min (min δT δP) δU) (min (xs - Y.i) (Y.j + 1 - xs))
  have hm' := min_le_right (min (min δT δP) δU) (min (xs - Y.i) (Y.j + 1 - xs))
  have e1 : 4 * ε ≤ δT := by
    linarith [min_le_left (min δT δP) δU, min_le_left δT δP]
  have e2 : 4 * ε ≤ δP := by
    linarith [min_le_left (min δT δP) δU, min_le_right δT δP]
  have e3 : 4 * ε ≤ δU := by linarith [min_le_right (min δT δP) δU]
  have e4 : 4 * ε ≤ xs - Y.i := by linarith [min_le_left (xs - Y.i) (Y.j + 1 - xs)]
  have e5 : 4 * ε ≤ Y.j + 1 - xs := by linarith [min_le_right (xs - Y.i) (Y.j + 1 - xs)]
  obtain ⟨R, u, v, g, hor, -, hy, hsub, himg, -⟩ := exists_block Y ht (x₁ := xs - ε)
    (x₂ := xs + ε) (by linarith) (by linarith) (by linarith) hε0
  have huv : xs - 2 * ε < min u v ∧ max u v < xs + 2 * ε ∧ min u v < xs ∧ xs < max u v := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at h1 h2 <;>
      refine ⟨lt_min (by linarith) (by linarith), max_lt (by linarith) (by linarith), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRc : R.carrier = φ '' (Ioo (min u v) (max u v) ×ˢ (g '' heights R)) := by
    rw [carrier_eq]; exact himg _ subset_rfl
  have hsR : φ (xs, t) ∈ R.carrier := by
    rw [hRc]; exact ⟨(xs, t), ⟨⟨huv.2.2.1, huv.2.2.2⟩, hy⟩, rfl⟩
  obtain ⟨f, hfP', hfR⟩ := hsplit R ⟨_, hsR, hs⟩
  rw [hRc] at hfR
  obtain ⟨⟨xf, tf⟩, ⟨hxf, htf⟩, rfl⟩ := hfR
  obtain ⟨htfY, htf'⟩ := hsub htf
  have htft : |tf - t| < ε := by rw [abs_lt]; constructor <;> linarith [htf'.1, htf'.2]
  have hf1 : xs - 2 * ε < xf := lt_trans huv.1 hxf.1
  have hf2 : xf < xs + 2 * ε := lt_trans hxf.2 huv.2.1
  have hxfY : xf ∈ Ioo (Y.i : ℝ) (Y.j + 1) := ⟨by linarith, by linarith⟩
  have hpf : φ (xp, tf) ∈ P := hnP xp hxpI tf htfY (by simp [hδP]) (by linarith)
  have hne : xf ≠ xp := by
    rintro rfl; exact disjoint_left.1 hPP' hpf hfP'
  have hseg' : ∀ x ∈ uIcc xf xp, φ (x, tf) ∈ U.carrier := by
    intro x hx
    have hxY : x ∈ Icc (Y.i : ℝ) (Y.j + 1) :=
      (ordConnected_Icc.uIcc_subset (Ioo_subset_Icc_self hxfY) hxpI) hx
    rcases seg_cases hf1 hf2 hx with h | h
    · refine ⟨mem_I_of_heights Y hxY htfY, ?_⟩
      exact hT x (by rw [uIcc] at h; exact h) tf (heights_subset_Icc Y htfY) (by linarith)
    · exact hnU x hxY tf htfY (by linarith) (by linarith)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨tf, htfY, xf, xp, hxfY.1, h, hxp.2, Or.inr ⟨hfP', hpf⟩, fun x hx => hseg' x ?_⟩
    rw [uIcc_of_le h.le]; exact hx
  · refine ⟨tf, htfY, xp, xf, hxp.1, h, hxfY.2, Or.inl ⟨hpf, hfP'⟩, fun x hx => hseg' x ?_⟩
    rw [uIcc_of_ge h.le]; exact hx
