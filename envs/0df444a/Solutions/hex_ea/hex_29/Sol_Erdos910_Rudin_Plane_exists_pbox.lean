-- Prove2me | solution 1 for Erdos910.Rudin.Plane.exists_pbox
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:47:20.143202+00:00
-- url     : https://prove2.me/submissions/41a247e3-e7d8-45d4-acf2-e5cc98e47021

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_d2.hex_fe.Thm_Erdos910_Rudin_RudinSeq_I_inter_link_nonempty
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_db.hex_c8.Thm_Erdos910_Rudin_Plane_end0_eq
import Theorems.hex_c4.hex_a1.Thm_Erdos910_Rudin_Plane_end1_eq
import Theorems.hex_8f.hex_9c.Thm_Erdos910_Rudin_Plane_disjoint_end0_end1
import Theorems.hex_1e.hex_7e.Thm_Erdos910_Rudin_Plane_strip_arc
import Theorems.hex_4b.hex_3c.Thm_Erdos910_Rudin_Plane_strip_heights
import Theorems.hex_54.hex_dc.Thm_Erdos910_Rudin_Plane_exists_block
import Theorems.hex_ea.hex_1a.Thm_Erdos910_Rudin_Plane_relOpen_of_region
import Theorems.hex_bf.hex_74.Thm_Erdos910_Rudin_Plane_GB_of_part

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

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

theorem isClosed_end0 (W : Section Q) : IsClosed W.end0 := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds W
  rw [end0_eq]
  exact ((isCompact_singleton.prod (isCompact_heights W)).image_of_continuousOn
    ((stage W.k).emb.cont.mono (box_subset_rect W (singleton_subset_iff.2 ⟨le_rfl, by linarith⟩)
      (heights_subset_Icc W)))).isClosed

theorem isClosed_end1 (W : Section Q) : IsClosed W.end1 := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds W
  rw [end1_eq]
  exact ((isCompact_singleton.prod (isCompact_heights W)).image_of_continuousOn
    ((stage W.k).emb.cont.mono (box_subset_rect W (singleton_subset_iff.2 ⟨by linarith, le_rfl⟩)
      (heights_subset_Icc W)))).isClosed

theorem strip_arc_of_mem {U V : Section Q} (hV : V.IsStrip U) {t x : ℝ} (ht : t ∈ heights U)
    (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (hw : (stage U.k).φ (x, t) ∈ V.carrier) :
    arc U t ⊆ V.carrier ∧
      (((stage U.k).φ ((U.i : ℝ), t) ∈ V.end0 ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end1) ∨
       ((stage U.k).φ ((U.i : ℝ), t) ∈ V.end1 ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end0)) :=
  strip_arc hV ht (by
    have hw' := hw
    rw [carrier_eq] at hw'
    obtain ⟨⟨x', s⟩, ⟨hx', hs⟩, he⟩ := hw'
    exact ⟨s, hs, x', Ioo_subset_Icc_self hx', he ▸ subset_closure ⟨(x, t), ⟨hx, mem_singleton _⟩, rfl⟩⟩)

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

/-- An open window in the chart of `U`. -/
theorem isOpen_window {x₁ x₂ : ℝ} (h1 : 0 ≤ x₁) (h2 : x₂ ≤ (stage U.k).L) {O : Set ℝ}
    (hO : IsOpen O) : IsOpen ((stage U.k).φ '' (Ioo x₁ x₂ ×ˢ (O ∩ Ioo 0 1))) :=
  (stage U.k).emb.isOpen _ (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2.2⟩)
    (isOpen_Ioo.prod (hO.inter isOpen_Ioo))

theorem win_rect {x₁ x₂ x y : ℝ} (h1 : 0 ≤ x₁) (h2 : x₂ ≤ (stage U.k).L) (hx : x ∈ Ioo x₁ x₂)
    (hy : y ∈ Ioo (0 : ℝ) 1) : (x, y) ∈ rect (stage U.k).L :=
  ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy.1.le, hy.2.le⟩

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
theorem solution {A B : Set E}
    (h2 : ∀ W : Section Q, (W.carrier ∩ B).Nonempty → ∃ (X : Section Q) (S : Set E),
      X.IsStrip W ∧ IsSeparator Q.I S ∧ Disjoint S A ∧ X ∈ Q.G S ∧
      ∀ U ∈ Q.G S, (U.carrier ∩ B).Nonempty)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Ioo (U.i : ℝ) (U.j + 1)) (hy₀ : y₀ ∈ heights U)
    (hp : (stage U.k).φ (x₀, y₀) ∈ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z : Box, Z.Ok U ∧ Lam A B U Z ∧ IsClosed Z.C ∧ Z.C.Nonempty ∧
      Z.C ⊆ Ioo (y₀ - δ) (y₀ + δ) ∧ Z.a ∈ Ioo (x₀ - δ) x₀ ∧ Z.b ∈ Ioo x₀ (x₀ + δ) := by
  obtain ⟨hx1, hx2⟩ := hx₀
  set δ' := min (δ / 2) (min (x₀ - U.i) (U.j + 1 - x₀) / 2) with hδ'def
  have hδ' : 0 < δ' := lt_min (by linarith) (by
    have := lt_min (show 0 < x₀ - U.i by linarith) (show 0 < U.j + 1 - x₀ by linarith)
    linarith)
  have hδ'1 : δ' ≤ δ / 2 := min_le_left _ _
  have hδ'2 : δ' ≤ (x₀ - U.i) / 2 := (min_le_right _ _).trans (by
    have := min_le_left (x₀ - U.i) (U.j + 1 - x₀); linarith)
  have hδ'3 : δ' ≤ (U.j + 1 - x₀) / 2 := (min_le_right _ _).trans (by
    have := min_le_right (x₀ - U.i) (U.j + 1 - x₀); linarith)
  obtain ⟨W, u, v, g, hor, hg, hy, hsub, himg, hend⟩ := exists_block U hy₀
    (x₁ := x₀ - δ') (x₂ := x₀ + δ') (by linarith) (by linarith) (by linarith)
    (show 0 < δ' / 2 by linarith)
  have hmin : min u v ∈ Ioo (x₀ - 3 * δ' / 2) (x₀ - δ' / 2) ∧
      max u v ∈ Ioo (x₀ + δ' / 2) (x₀ + 3 * δ' / 2) := by
    rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [abs_lt] at hu hv
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [abs_lt] at hu hv
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨⟨hm1, hm2⟩, ⟨hM1, hM2⟩⟩ := hmin
  obtain ⟨wi1, wij, wL⟩ := Section.bounds W
  have hinjW := (stage W.k).emb.inj
  have hrectW : ∀ {s t : Set ℝ}, s ⊆ Icc (W.i : ℝ) (W.j + 1) → t ⊆ Icc 0 1 →
      s ×ˢ t ⊆ rect (stage W.k).L := fun hs ht => box_subset_rect W hs ht
  -- the point lies in the block
  have hpW : (stage U.k).φ (x₀, y₀) ∈ W.carrier := by
    rw [carrier_eq, himg _ subset_rfl]
    exact ⟨(x₀, y₀), ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩
  obtain ⟨X, S', hXs, hS', hS'A, hXG, hlam⟩ := h2 W ⟨_, hpW, hp⟩
  obtain ⟨K, hKc, hKH, hXK⟩ := strip_heights hXs
  have hKcpt : IsCompact K := (isCompact_heights W).of_isClosed_subset hKc hKH
  set xm := ((W.i : ℝ) + (W.j + 1)) / 2 with hxm
  have hxmW : xm ∈ Ioo (W.i : ℝ) (W.j + 1) := ⟨by linarith, by linarith⟩
  have hmemX : ∀ t ∈ K, (stage W.k).φ (xm, t) ∈ X.carrier := fun t ht => by
    rw [hXK]; exact ⟨(xm, t), ⟨hxmW, ht⟩, rfl⟩
  -- the two classes of heights of `X`
  have hcont : ContinuousOn (fun t => (stage W.k).φ ((W.i : ℝ), t)) K :=
    (stage W.k).emb.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => hrectW (singleton_subset_iff.2 ⟨le_rfl, by linarith⟩)
        (heights_subset_Icc W) ⟨mem_singleton _, hKH ht⟩)
  set Kp := K ∩ (fun t => (stage W.k).φ ((W.i : ℝ), t)) ⁻¹' X.end0 with hKpdef
  set Km := K ∩ (fun t => (stage W.k).φ ((W.i : ℝ), t)) ⁻¹' X.end1 with hKmdef
  have hKpc : IsClosed Kp := hcont.preimage_isClosed_of_isClosed hKc (isClosed_end0 X)
  have hKmc : IsClosed Km := hcont.preimage_isClosed_of_isClosed hKc (isClosed_end1 X)
  have harc : ∀ t ∈ K,
      ((stage W.k).φ ((W.i : ℝ), t) ∈ X.end0 ∧ (stage W.k).φ ((W.j : ℝ) + 1, t) ∈ X.end1) ∨
      ((stage W.k).φ ((W.i : ℝ), t) ∈ X.end1 ∧ (stage W.k).φ ((W.j : ℝ) + 1, t) ∈ X.end0) :=
    fun t ht => (strip_arc_of_mem hXs (hKH ht) hxmW (hmemX t ht)).2
  have hdisj := disjoint_end0_end1 X
  -- a nonempty class, closed and open in `K`, with its orientation
  have hKne : K.Nonempty := by
    obtain ⟨y, hy⟩ := heights_nonempty X
    obtain ⟨xi1, xij, -⟩ := Section.bounds X
    have : (stage X.k).φ (((X.i : ℝ) + (X.j + 1)) / 2, y) ∈ X.carrier := by
      rw [carrier_eq]; exact ⟨_, ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩
    rw [hXK] at this
    obtain ⟨⟨_, t⟩, ⟨-, ht⟩, -⟩ := this
    exact ⟨t, ht⟩
  obtain ⟨Kc, hKcK, hKcc, hKcne, ⟨OK, hOK, hKcO⟩, hKor⟩ : ∃ Kc ⊆ K, IsClosed Kc ∧ Kc.Nonempty ∧
      (∃ O : Set ℝ, IsOpen O ∧ Kc = K ∩ O) ∧
      ((∀ t ∈ Kc, (stage W.k).φ ((W.i : ℝ), t) ∈ X.end0 ∧
          (stage W.k).φ ((W.j : ℝ) + 1, t) ∈ X.end1) ∨
        (∀ t ∈ Kc, (stage W.k).φ ((W.i : ℝ), t) ∈ X.end1 ∧
          (stage W.k).φ ((W.j : ℝ) + 1, t) ∈ X.end0)) := by
    have hcov : ∀ t ∈ K, t ∈ Kp ∨ t ∈ Km := fun t ht => by
      rcases harc t ht with h | h
      exacts [Or.inl ⟨ht, h.1⟩, Or.inr ⟨ht, h.1⟩]
    have hpm : ∀ t, t ∈ Kp → t ∉ Km := fun t h1 h2 =>
      Set.disjoint_left.1 hdisj h1.2 h2.2
    by_cases hp : Kp.Nonempty
    · refine ⟨Kp, inter_subset_left, hKpc, hp, ⟨Kmᶜ, hKmc.isOpen_compl, ?_⟩, Or.inl ?_⟩
      · ext t; constructor
        · intro h; exact ⟨h.1, hpm t h⟩
        · rintro ⟨ht, htm⟩; exact (hcov t ht).resolve_right htm
      · intro t ht
        rcases harc t ht.1 with h | h
        · exact h
        · exact absurd h.1 (Set.disjoint_left.1 hdisj ht.2)
    · have hm : Km.Nonempty := by
        obtain ⟨t, ht⟩ := hKne
        exact ⟨t, (hcov t ht).resolve_left fun h => hp ⟨t, h⟩⟩
      refine ⟨Km, inter_subset_left, hKmc, hm, ⟨Kpᶜ, hKpc.isOpen_compl, ?_⟩, Or.inr ?_⟩
      · ext t; constructor
        · intro h; exact ⟨h.1, fun h' => hpm t h' h⟩
        · rintro ⟨ht, htp⟩; exact (hcov t ht).resolve_left htp
      · intro t ht
        rcases harc t ht.1 with h | h
        · exact absurd ht.2 (Set.disjoint_left.1 hdisj h.1)
        · exact h
  -- the box
  set Z : Box := ⟨min u v, max u v, g '' Kc⟩ with hZdef
  have hKcH : Kc ⊆ heights W := hKcK.trans hKH
  have hZC : g '' Kc ⊆ heights U ∩ Ioo (y₀ - δ' / 2) (y₀ + δ' / 2) :=
    (image_mono hKcH).trans hsub
  -- the window of `W` over `OK`
  set win := (stage W.k).φ '' (Ioo ((W.i : ℝ) - 1 / 2) (W.j + 3 / 2) ×ˢ (OK ∩ Ioo 0 1))
    with hwindef
  have hwin : IsOpen win := isOpen_window W (by linarith) (by linarith) hOK
  have hKO : ∀ t ∈ Kc, t ∈ OK ∩ Ioo 0 1 := fun t ht => by
    rw [hKcO] at ht; exact ⟨ht.2, heights_subset_Ioo W (hKH ht.1)⟩
  have hregW : (stage W.k).φ '' (Ioo (W.i : ℝ) (W.j + 1) ×ˢ Kc) = X.carrier ∩ win := by
    rw [hXK, hwindef, ← hinjW.image_inter (hrectW Ioo_subset_Icc_self (hKH.trans
      (heights_subset_Icc W))) (fun p hp => win_rect W (by linarith) (by linarith) hp.1 hp.2.2)]
    congr 1
    ext ⟨x, t⟩
    simp only [mem_prod, mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨hx, ht⟩
      exact ⟨⟨hx, hKcK ht⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hKO t ht⟩
    · rintro ⟨⟨hx, ht⟩, -, hto, -⟩
      exact ⟨hx, by rw [hKcO]; exact ⟨ht, hto⟩⟩
  have hreg : Z.reg U = X.carrier ∩ win := by
    rw [← hregW, himg _ hKcH]; rfl
  have hZok : Z.Ok U := by
    refine ⟨by linarith, by linarith, by linarith, relOpen_of_region (fun y hy => (hZC hy).1)
      (x₁ := min u v) (x₂ := max u v) (by linarith) (by linarith) (by linarith)
      (O := interior X.links ∩ win) (isOpen_interior.inter hwin) ?_⟩
    rw [← inter_assoc]; exact hreg.symm
  -- the ends of the box
  have hEi : (stage U.k).φ '' ({u} ×ˢ (g '' Kc)) =
      (stage W.k).φ '' ({(W.i : ℝ)} ×ˢ Kc) := by
    ext z; constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, t, ht, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨((W.i : ℝ), t), ⟨mem_singleton _, ht⟩, (hend t (hKcH ht)).1⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨(u, g t), ⟨mem_singleton _, t, ht, rfl⟩, ((hend t (hKcH ht)).1).symm⟩
  have hEj : (stage U.k).φ '' ({v} ×ˢ (g '' Kc)) =
      (stage W.k).φ '' ({(W.j : ℝ) + 1} ×ˢ Kc) := by
    ext z; constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, t, ht, rfl⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨((W.j : ℝ) + 1, t), ⟨mem_singleton _, ht⟩, (hend t (hKcH ht)).2⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      rw [mem_singleton_iff] at hx; subst hx
      exact ⟨(v, g t), ⟨mem_singleton _, t, ht, rfl⟩, ((hend t (hKcH ht)).2).symm⟩
  have hEiw : (stage W.k).φ '' ({(W.i : ℝ)} ×ˢ Kc) ⊆ win := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    exact ⟨((W.i : ℝ), t), ⟨⟨by linarith, by linarith⟩, hKO t ht⟩, rfl⟩
  have hEjw : (stage W.k).φ '' ({(W.j : ℝ) + 1} ×ˢ Kc) ⊆ win := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    exact ⟨((W.j : ℝ) + 1, t), ⟨⟨by linarith, by linarith⟩, hKO t ht⟩, rfl⟩
  have hor' : ((stage W.k).φ '' ({(W.i : ℝ)} ×ˢ Kc) ⊆ X.end0 ∧
        (stage W.k).φ '' ({(W.j : ℝ) + 1} ×ˢ Kc) ⊆ X.end1) ∨
      ((stage W.k).φ '' ({(W.i : ℝ)} ×ˢ Kc) ⊆ X.end1 ∧
        (stage W.k).φ '' ({(W.j : ℝ) + 1} ×ˢ Kc) ⊆ X.end0) := by
    rcases hKor with h | h
    · left; constructor
      · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; rw [mem_singleton_iff] at hx; subst hx; exact (h t ht).1
      · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; rw [mem_singleton_iff] at hx; subst hx; exact (h t ht).2
    · right; constructor
      · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; rw [mem_singleton_iff] at hx; subst hx; exact (h t ht).1
      · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; rw [mem_singleton_iff] at hx; subst hx; exact (h t ht).2
  have hGB : GB U S' Z := by
    rcases le_total u v with huv | huv
    · have h0 : Z.e0 U = (stage W.k).φ '' ({(W.i : ℝ)} ×ˢ Kc) := by
        rw [← hEi]; show (stage U.k).φ '' ({min u v} ×ˢ _) = _; rw [min_eq_left huv]
      have h1 : Z.e1 U = (stage W.k).φ '' ({(W.j : ℝ) + 1} ×ˢ Kc) := by
        rw [← hEj]; show (stage U.k).φ '' ({max u v} ×ˢ _) = _; rw [max_eq_right huv]
      refine GB_of_part hXG hwin hreg (by rw [h0, h1]; exact union_subset hEiw hEjw) ?_
      rw [h0, h1]; exact hor'
    · have h0 : Z.e0 U = (stage W.k).φ '' ({(W.j : ℝ) + 1} ×ˢ Kc) := by
        rw [← hEj]; show (stage U.k).φ '' ({min u v} ×ˢ _) = _; rw [min_eq_right huv]
      have h1 : Z.e1 U = (stage W.k).φ '' ({(W.i : ℝ)} ×ˢ Kc) := by
        rw [← hEi]; show (stage U.k).φ '' ({max u v} ×ˢ _) = _; rw [max_eq_left huv]
      refine GB_of_part hXG hwin hreg (by rw [h0, h1]; exact union_subset hEjw hEiw) ?_
      rw [h0, h1]; rcases hor' with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
  refine ⟨Z, hZok, ⟨S', hS', hS'A, hGB, hlam⟩,
    ((hKcpt.of_isClosed_subset hKcc hKcK).image_of_continuousOn hg.continuousOn).isClosed,
    hKcne.image g, fun y hy => ⟨by linarith [(hZC hy).2.1], by linarith [(hZC hy).2.2]⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
