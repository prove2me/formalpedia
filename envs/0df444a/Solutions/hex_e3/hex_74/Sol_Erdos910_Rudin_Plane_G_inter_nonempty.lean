-- Prove2me | solution 1 for Erdos910.Rudin.Plane.G_inter_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:41:22.401472+00:00
-- url     : https://prove2.me/submissions/fd2c1e69-7ea5-4048-baf4-fcb0e52ddcc8

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_d2.hex_fe.Thm_Erdos910_Rudin_RudinSeq_I_inter_link_nonempty
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_db.hex_c8.Thm_Erdos910_Rudin_Plane_end0_eq
import Theorems.hex_c4.hex_a1.Thm_Erdos910_Rudin_Plane_end1_eq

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

theorem isCompact_heights : IsCompact (heights U) :=
  isCompact_Icc.of_isClosed_subset ((isClosed_Islice _ _).preimage (by fun_prop))
    (heights_subset_Icc U)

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

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {S : Set E} {U : Section Q} (hU : U ∈ Q.G S) :
    (S ∩ U.carrier).Nonempty := by
  obtain ⟨-, A, B, hAB, hdisj, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, h0, h1⟩ := hU
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hU' : U.carrier = A ∪ B := by
    rw [← hAB]
    ext x
    refine ⟨fun hx => ⟨hx, fun hxS => ?_⟩, fun hx => hx.1⟩
    have : x ∈ S ∩ U.carrier := ⟨hxS, hx⟩
    rw [hne] at this
    exact this
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  set φ := (stage U.k).φ with hφ
  set H := heights U with hH
  set X := Ioo (U.i : ℝ) (U.j + 1) with hX
  set J : ℝ → Set E := fun y => φ '' (X ×ˢ {y}) with hJ
  have hJU : ∀ y ∈ H, J y ⊆ U.carrier := fun y hy => by
    rw [carrier_eq]; exact image_mono (prod_mono subset_rfl (singleton_subset_iff.2 hy))
  have hJI : ∀ y ∈ H, J y ⊆ Q.I := fun y hy => (hJU y hy).trans inter_subset_left
  have hJr : ∀ y ∈ H, X ×ˢ {y} ⊆ rect (stage U.k).L := fun y hy =>
    box_subset_rect U Ioo_subset_Icc_self (singleton_subset_iff.2 (heights_subset_Icc U hy))
  have hJc : ∀ y ∈ H, IsPreconnected (J y) := fun y hy =>
    (isPreconnected_Ioo.prod isPreconnected_singleton).image _
      ((stage U.k).emb.cont.mono (hJr y hy))
  set c : ℝ := ((U.i : ℝ) + (U.j + 1)) / 2 with hc
  have hcX : c ∈ X := ⟨by rw [hc]; linarith, by rw [hc]; linarith⟩
  have hgJ : ∀ y, φ (c, y) ∈ J y := fun y => ⟨(c, y), ⟨hcX, mem_singleton _⟩, rfl⟩
  have hAI : A ⊆ Q.I := hA ▸ inter_subset_left
  have hBI : B ⊆ Q.I := hB ▸ inter_subset_left
  -- each horizontal segment lies in `A` or in `B`
  have dich : ∀ y ∈ H, J y ⊆ A ∨ J y ⊆ B := by
    intro y hy
    have hcov : J y ⊆ OA ∪ OB := fun p hp => by
      rcases (hU' ▸ hJU y hy hp : p ∈ A ∪ B) with h | h
      · exact Or.inl (hA ▸ h : p ∈ Q.I ∩ OA).2
      · exact Or.inr (hB ▸ h : p ∈ Q.I ∩ OB).2
    have hemp : J y ∩ (OA ∩ OB) = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hp, hpA, hpB⟩
      exact hdisj.le_bot ⟨(hA ▸ ⟨hJI y hy hp, hpA⟩ : p ∈ A), (hB ▸ ⟨hJI y hy hp, hpB⟩ : p ∈ B)⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 (hJc y hy) OA OB hOA hOB hcov hemp with h | h
    · exact Or.inl fun p hp => (hA ▸ ⟨hJI y hy hp, h hp⟩ : p ∈ A)
    · exact Or.inr fun p hp => (hB ▸ ⟨hJI y hy hp, h hp⟩ : p ∈ B)
  have notboth : ∀ y, ¬ (J y ⊆ A ∧ J y ⊆ B) := fun y h =>
    hdisj.le_bot ⟨h.1 (hgJ y), h.2 (hgJ y)⟩
  -- the heights whose segment lies in `A` form a closed set
  have hg : ContinuousOn (fun y => φ (c, y)) (Icc 0 1) :=
    (stage U.k).emb.cont.comp (by fun_prop) fun y hy =>
      box_subset_rect U Ioo_subset_Icc_self (subset_refl _) ⟨hcX, hy⟩
  obtain ⟨u, hu, hpre⟩ := _root_.continuousOn_iff'.1 hg OB hOB
  have hHA : ∀ y ∈ H, (J y ⊆ A ↔ y ∉ u) := by
    intro y hy
    have hy01 := heights_subset_Icc U hy
    constructor
    · intro hA' hyu
      have : y ∈ (fun y => φ (c, y)) ⁻¹' OB ∩ Icc 0 1 := by rw [hpre]; exact ⟨hyu, hy01⟩
      have hB' : φ (c, y) ∈ B := hB ▸ ⟨hJI y hy (hgJ y), this.1⟩
      exact hdisj.le_bot ⟨hA' (hgJ y), hB'⟩
    · intro hyu
      rcases dich y hy with h | h
      · exact h
      · exfalso
        have : y ∈ (fun y => φ (c, y)) ⁻¹' OB ∩ Icc 0 1 :=
          ⟨(hB ▸ h (hgJ y) : φ (c, y) ∈ Q.I ∩ OB).2, hy01⟩
        rw [hpre] at this
        exact hyu this.1
  set HA := {y | y ∈ H ∧ J y ⊆ A} with hHAdef
  have hHAeq : HA = H ∩ uᶜ := by
    ext y
    exact ⟨fun h => ⟨h.1, (hHA y h.1).1 h.2⟩, fun h => ⟨h.1, (hHA y h.1).2 h.2⟩⟩
  have hHAc : IsCompact HA := by
    rw [hHAeq]
    exact (isCompact_heights U).inter_right hu.isClosed_compl
  have hCA : IsClosed (φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ HA)) :=
    ((isCompact_Icc.prod hHAc).image_of_continuousOn ((stage U.k).emb.cont.mono
      (box_subset_rect U subset_rfl fun y hy => heights_subset_Icc U hy.1))).isClosed
  -- every point of `U` lies on a segment, and the segments of points of `A` lie in `A`
  have hpt : ∀ p ∈ U.carrier, ∃ x ∈ X, ∃ y ∈ H, p = φ (x, y) := by
    intro p hp
    rw [carrier_eq] at hp
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hp
    exact ⟨x, hx, y, hy, rfl⟩
  have hsegA : ∀ x ∈ X, ∀ y ∈ H, φ (x, y) ∈ A → J y ⊆ A := by
    intro x hx y hy ha
    rcases dich y hy with h | h
    · exact h
    · exact absurd ⟨ha, h ⟨(x, y), ⟨hx, mem_singleton _⟩, rfl⟩⟩ (fun h' => hdisj.le_bot h')
  have hACA : A ⊆ φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ HA) := by
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := hpt p (hU' ▸ subset_union_left hp)
    exact ⟨(x, y), ⟨Ioo_subset_Icc_self hx, hy, hsegA x hx y hy hp⟩, rfl⟩
  -- the left end forces every height into `HA`
  have hall : ∀ y ∈ H, J y ⊆ A := by
    intro y hy
    have hp : φ ((U.i : ℝ), y) ∈ U.end0 := by rw [end0_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
    obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, he⟩ := closure_minimal hACA hCA (h0 hp)
    have := (stage U.k).emb.inj
      (box_subset_rect U subset_rfl (fun y hy => heights_subset_Icc U hy.1) ⟨hx', hy'⟩)
      (box_subset_rect U (singleton_subset_iff.2 ⟨le_rfl, by linarith⟩)
        (singleton_subset_iff.2 (heights_subset_Icc U hy)) ⟨mem_singleton _, mem_singleton _⟩) he
    simp only [Prod.mk.injEq] at this
    rw [← this.2]
    exact hy'.2
  -- so `B` is empty, contradicting the right end
  have hBe : B = ∅ := by
    ext p
    simp only [mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := hpt p (hU' ▸ subset_union_right hp)
    exact hdisj.le_bot ⟨hall y hy ⟨(x, y), ⟨hx, mem_singleton _⟩, rfl⟩, hp⟩
  obtain ⟨y, hy⟩ := heights_nonempty U
  have hp : φ ((U.j : ℝ) + 1, y) ∈ U.end1 := by rw [end1_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
  have := h1 hp
  rw [hBe, closure_empty] at this
  exact this
