-- Prove2me | solution 1 for Erdos910.Rudin.Plane.isSeparator_inter
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:42:40.372383+00:00
-- url     : https://prove2.me/submissions/e4e0cd74-40bc-465d-936e-1716aaf76510

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools
import Theorems.hex_ed.hex_0c.Thm_Erdos910_Rudin_isSeparator_iff
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_d2.hex_fe.Thm_Erdos910_Rudin_RudinSeq_I_inter_link_nonempty
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_db.hex_c8.Thm_Erdos910_Rudin_Plane_end0_eq
import Theorems.hex_c4.hex_a1.Thm_Erdos910_Rudin_Plane_end1_eq
import Theorems.hex_98.hex_4c.Thm_Erdos910_Rudin_Plane_closure_diff_carrier
import Theorems.hex_be.hex_b4.Thm_Erdos910_Rudin_not_isPreconnected_of_sep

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

theorem isCompact_approx (s d : ℕ) : IsCompact (approx S₀ s d) := by
  induction d generalizing s with
  | zero => exact isCompact_rect _
  | succ d ih =>
    obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
    exact (ih (s + 1)).image hs.cont

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem isClosed_Islice (s : ℕ) : IsClosed (Islice S₀ s) :=
  isClosed_iInter fun d => (isCompact_approx S₀ s d).isClosed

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

theorem heights_nonempty : (heights U).Nonempty := by
  obtain ⟨q, hqI, hql⟩ := Q.I_inter_link_nonempty U.k (i := U.i) (by
    show U.i < (stage U.k).L; have := U.i_le_j; have : U.j + 1 < (stage U.k).L := U.j_lt; omega)
  have hql' : q ∈ U.links := mem_iUnion₂.2 ⟨U.i, ⟨le_rfl, U.i_le_j⟩, hql⟩
  obtain ⟨⟨x, y⟩, hp, -⟩ := (I_inter_links U ▸ ⟨hqI, hql'⟩ :
    q ∈ (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U))
  exact ⟨y, hp.2⟩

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

theorem mem_carrier_of {x y : ℝ} (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ U.carrier := by
  rw [carrier_eq]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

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

theorem sep_aux {L R V e₀ e₁ D F : Set X} (hL : IsClosed L) (hLR : Disjoint L R)
    (hLV : Disjoint L V) (hVR : Disjoint V R) (h0R : Disjoint e₀ R) (h1 : e₁ ⊆ F)
    (hDF : Disjoint (closure D) F) (hV : closure V ⊆ V ∪ e₀ ∪ e₁) :
    Disjoint (closure (L ∪ (V ∩ D))) (R ∪ (V ∩ F)) := by
  rw [closure_union, hL.closure_eq]
  rw [disjoint_left]
  rintro x (hxL | hxc) (hxR | hxF)
  · exact disjoint_left.1 hLR hxL hxR
  · exact disjoint_left.1 hLV hxL hxF.1
  · have hcV := closure_mono inter_subset_left hxc
    have hcD := closure_mono inter_subset_right hxc
    rcases hV hcV with (h | h) | h
    · exact disjoint_left.1 hVR h hxR
    · exact disjoint_left.1 h0R h hxR
    · exact disjoint_left.1 hDF hcD (h1 h)
  · exact disjoint_left.1 hDF (closure_mono inter_subset_right hxc) hxF.2

end sep

namespace Plane

open Chains
open RudinSeq (Section)

theorem closure_carrier_subset (V : Section Q) :
    closure V.carrier ⊆ V.carrier ∪ V.end0 ∪ V.end1 := by
  intro z hz
  by_cases h : z ∈ V.carrier
  · exact Or.inl (Or.inl h)
  · have : z ∈ V.ends := by rw [← closure_diff_carrier]; exact ⟨hz, h⟩
    rcases this with h0 | h1
    exacts [Or.inl (Or.inr h0), Or.inr h1]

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
theorem solution {S D F : Set E} (hSc : IsClosed S) (V : Section Q)
    (hDF : Disjoint (closure D) F) (hDF' : Disjoint D (closure F)) (hDS : Disjoint D S)
    (hFS : Disjoint F S) (hcov : V.carrier \ S ⊆ D ∪ F) (h0 : V.end0 ⊆ D) (h1 : V.end1 ⊆ F) :
    IsSeparator Q.I (S ∩ V.carrier) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds V
  set φ := (stage V.k).φ with hφ
  set IS := Islice (base planeHomeomorph) (V.k + 1) with hIS
  have hI : Q.I = φ '' IS := I_eq V.k
  have hISr : IS ⊆ rect (stage V.k).L := Islice_subset_rect _ _
  set Lf := IS ∩ {p : ℝ × ℝ | p.1 ≤ V.i} with hLf
  set Rt := IS ∩ {p : ℝ × ℝ | (V.j : ℝ) + 1 ≤ p.1} with hRt
  have hcpt : ∀ {C : Set (ℝ × ℝ)}, IsClosed C → IsClosed (φ '' (IS ∩ C)) := fun hC =>
    ((isCompact_rect _).of_isClosed_subset ((isClosed_Islice _ _).inter hC)
      (inter_subset_left.trans hISr)).image_of_continuousOn
      ((stage V.k).emb.cont.mono (inter_subset_left.trans hISr)) |>.isClosed
  have hLc : IsClosed (φ '' Lf) := hcpt (isClosed_le continuous_fst continuous_const)
  have hRc : IsClosed (φ '' Rt) := hcpt (isClosed_le continuous_const continuous_fst)
  have hdisj : ∀ {A B : Set (ℝ × ℝ)}, A ⊆ rect (stage V.k).L → B ⊆ rect (stage V.k).L →
      (∀ p ∈ A, ∀ q ∈ B, p.1 ≠ q.1) → Disjoint (φ '' A) (φ '' B) := by
    intro A B hA hB hAB
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    exact hAB p hp q hq (by rw [(stage V.k).emb.inj (hA hp) (hB hq) he.symm])
  have hHr : ∀ {s : Set ℝ}, s ⊆ Icc (V.i : ℝ) (V.j + 1) → s ×ˢ heights V ⊆ rect (stage V.k).L :=
    fun hs => box_subset_rect V hs (heights_subset_Icc V)
  have hLr : Lf ⊆ rect (stage V.k).L := inter_subset_left.trans hISr
  have hRr : Rt ⊆ rect (stage V.k).L := inter_subset_left.trans hISr
  have hCr := hHr (s := Ioo (V.i : ℝ) (V.j + 1)) Ioo_subset_Icc_self
  have hE0r := hHr (s := {(V.i : ℝ)}) (singleton_subset_iff.2 ⟨le_rfl, by linarith⟩)
  have hE1r := hHr (s := {(V.j : ℝ) + 1}) (singleton_subset_iff.2 ⟨by linarith, le_rfl⟩)
  have hVc : V.carrier = φ '' (Ioo (V.i : ℝ) (V.j + 1) ×ˢ heights V) := carrier_eq V
  have hV0 : V.end0 = φ '' ({(V.i : ℝ)} ×ˢ heights V) := end0_eq V
  have hV1 : V.end1 = φ '' ({(V.j : ℝ) + 1} ×ˢ heights V) := end1_eq V
  have dLR : Disjoint (φ '' Lf) (φ '' Rt) := hdisj hLr hRr (fun p hp q hq h => by
    have := hp.2; have := hq.2; simp only [mem_ofPred_eq] at *; linarith)
  have dLV : Disjoint (φ '' Lf) V.carrier := by
    rw [hVc]; exact hdisj hLr hCr (fun p hp q hq h => by
      have := hp.2; have := hq.1.1; simp only [mem_ofPred_eq] at *; linarith)
  have dVR : Disjoint V.carrier (φ '' Rt) := by
    rw [hVc]; exact hdisj hCr hRr (fun p hp q hq h => by
      have := hp.1.2; have := hq.2; simp only [mem_ofPred_eq] at *; linarith)
  have d0R : Disjoint V.end0 (φ '' Rt) := by
    rw [hV0]; exact hdisj hE0r hRr (fun p hp q hq h => by
      have := hp.1; have := hq.2; simp only [mem_ofPred_eq, mem_singleton_iff] at *; linarith)
  have d1L : Disjoint V.end1 (φ '' Lf) := by
    rw [hV1]; exact hdisj hE1r hLr (fun p hp q hq h => by
      have := hp.1; have := hq.2; simp only [mem_ofPred_eq, mem_singleton_iff] at *; linarith)
  have hcl := closure_carrier_subset V
  have hcl' : closure V.carrier ⊆ V.carrier ∪ V.end1 ∪ V.end0 := fun z hz => by
    rcases hcl hz with (h | h) | h
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
  set P₁ := φ '' Lf ∪ (V.carrier ∩ D) with hP₁
  set P₂ := φ '' Rt ∪ (V.carrier ∩ F) with hP₂
  have s1 : Disjoint (closure P₁) P₂ := sep_aux hLc dLR dLV dVR d0R h1 hDF hcl
  have s2 : Disjoint (closure P₂) P₁ :=
    sep_aux hRc dLR.symm dVR.symm dLV.symm d1L h0 (disjoint_comm.1 hDF') hcl'
  -- `S ∩ V` is closed
  have hSV : S ∩ V.carrier = S ∩ closure V.carrier := by
    apply Subset.antisymm (inter_subset_inter_right _ subset_closure)
    rintro z ⟨hzS, hz⟩
    refine ⟨hzS, ?_⟩
    rcases hcl hz with (h | h) | h
    · exact h
    · exact absurd hzS (disjoint_left.1 hDS (h0 h))
    · exact absurd hzS (disjoint_left.1 hFS (h1 h))
  have hVI : V.carrier ⊆ Q.I := inter_subset_left
  have hLI : φ '' Lf ⊆ Q.I := by rw [hI]; exact image_mono inter_subset_left
  have hRI : φ '' Rt ⊆ Q.I := by rw [hI]; exact image_mono inter_subset_left
  rw [isSeparator_iff]
  refine ⟨by rw [hSV]; exact hSc.inter isClosed_closure, inter_subset_right.trans hVI, ?_⟩
  refine not_isPreconnected_of_sep (P₁ := P₁) (P₂ := P₂) ?_ s1 (disjoint_comm.1 s2) ?_ ?_
  · apply Subset.antisymm
    · rintro z ⟨hzI, hzSV⟩
      rw [hI] at hzI
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hzI
      rcases le_or_gt x V.i with hx | hx
      · exact Or.inl (Or.inl ⟨(x, y), ⟨hxy, hx⟩, rfl⟩)
      rcases le_or_gt ((V.j : ℝ) + 1) x with hx' | hx'
      · exact Or.inr (Or.inl ⟨(x, y), ⟨hxy, hx'⟩, rfl⟩)
      have hy : y ∈ heights V := (mem_Islice_iff V ⟨hx.le, hx'.le⟩).1 hxy
      have hzV : φ (x, y) ∈ V.carrier := mem_carrier_of V ⟨hx, hx'⟩ hy
      rcases hcov ⟨hzV, fun h => hzSV ⟨h, hzV⟩⟩ with h | h
      · exact Or.inl (Or.inr ⟨hzV, h⟩)
      · exact Or.inr (Or.inr ⟨hzV, h⟩)
    · rintro z ((hz | hz) | (hz | hz))
      · exact ⟨hLI hz, fun h => disjoint_left.1 dLV hz h.2⟩
      · exact ⟨hVI hz.1, fun h => disjoint_left.1 hDS hz.2 h.1⟩
      · exact ⟨hRI hz, fun h => disjoint_left.1 dVR h.2 hz⟩
      · exact ⟨hVI hz.1, fun h => disjoint_left.1 hFS hz.2 h.1⟩
  · obtain ⟨y, hy⟩ := heights_nonempty V
    exact ⟨_, Or.inl ⟨((V.i : ℝ), y),
      ⟨(mem_Islice_iff V ⟨le_rfl, by linarith⟩).2 hy, le_refl (V.i : ℝ)⟩, rfl⟩⟩
  · obtain ⟨y, hy⟩ := heights_nonempty V
    exact ⟨_, Or.inl ⟨((V.j : ℝ) + 1, y),
      ⟨(mem_Islice_iff V ⟨by linarith, le_rfl⟩).2 hy, le_refl ((V.j : ℝ) + 1)⟩, rfl⟩⟩
