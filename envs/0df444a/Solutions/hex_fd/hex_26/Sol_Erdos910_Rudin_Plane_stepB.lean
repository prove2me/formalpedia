-- Prove2me | solution 1 for Erdos910.Rudin.Plane.stepB
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:48:37.711285+00:00
-- url     : https://prove2.me/submissions/39ed7696-16dc-4260-bcb7-2e9fa41117e1

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_e2.hex_c1.Def_Rudin_Continuum_L3Step
import Theorems.hex_fb.hex_92.Thm_Erdos910_Rudin_Plane_GB_mono
import Theorems.hex_48.hex_75.Thm_Erdos910_Rudin_Plane_exists_B_point
import Theorems.hex_ea.hex_29.Thm_Erdos910_Rudin_Plane_exists_pbox
import Theorems.hex_bd.hex_f9.Thm_Erdos910_Rudin_Plane_Inv_replace
import Theorems.hex_09.hex_6d.Thm_Erdos910_Rudin_Plane_Inv_addPoint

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

theorem mem_rect_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) :
    (x, y) ∈ rect (stage U.k).L :=
  box_subset_rect U (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy)
    ⟨mem_singleton _, mem_singleton _⟩

variable {U} in
theorem RelOpen.inter_Ioo {C : Set ℝ} (hC : RelOpen U C) (c d : ℝ) :
    RelOpen U (C ∩ Ioo c d) := by
  refine ⟨inter_subset_left.trans hC.1, fun y hy => ?_⟩
  obtain ⟨ε, hε, h⟩ := hC.2 y hy.1
  refine ⟨min ε (min (y - c) (d - y)), lt_min hε (lt_min (by linarith [hy.2.1])
    (by linarith [hy.2.2])), fun y' hy' h' => ⟨h y' hy' (lt_of_lt_of_le h' (min_le_left _ _)), ?_⟩⟩
  have h1 := lt_of_lt_of_le h' (min_le_right _ _)
  rw [abs_lt] at h1
  exact ⟨by linarith [min_le_left (y - c) (d - y), h1.1], by
    linarith [min_le_right (y - c) (d - y), h1.2]⟩

variable {U} in
theorem RelOpen.diff_closed {C K : Set ℝ} (hC : RelOpen U C) (hK : IsClosed K) :
    RelOpen U (C \ K) := by
  refine ⟨sdiff_subset.trans hC.1, fun y hy => ?_⟩
  obtain ⟨ε, hε, h⟩ := hC.2 y hy.1
  obtain ⟨ε', hε', h'⟩ := Metric.isOpen_iff.1 hK.isOpen_compl y hy.2
  refine ⟨min ε ε', lt_min hε hε', fun y' hy' hd => ⟨h y' hy' (lt_of_lt_of_le hd (min_le_left _ _)),
    h' ?_⟩⟩
  rw [mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hd (min_le_right _ _)

variable {U} in
theorem RelOpen.mono_heights {C : Set ℝ} (hC : RelOpen U C) {y : ℝ} (hy : y ∈ C) :
    ∃ ε > 0, heights U ∩ Ioo (y - ε) (y + ε) ⊆ C := by
  obtain ⟨ε, hε, h⟩ := hC.2 y hy
  exact ⟨ε, hε, fun y' hy' => h y' hy'.1 (by rw [abs_lt]; constructor <;> linarith [hy'.2.1, hy'.2.2])⟩

/-- Continuity of the chart of `U`, in the form used below. -/
theorem cont_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ δ > 0, ∀ x' y', x' ∈ Icc (U.i : ℝ) (U.j + 1) → y' ∈ Icc (0 : ℝ) 1 →
      |x' - x| < δ → |y' - y| < δ →
      dist ((stage U.k).φ (x', y')) ((stage U.k).φ (x, y)) < ρ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 (stage U.k).emb.cont _ (mem_rect_U U hx hy) ρ hρ
  refine ⟨δ, hδ, fun x' y' hx' hy' h1 h2 => h _ (mem_rect_U U hx' hy') ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt h1 h2

theorem exists_far_finite {F : Set ℝ} (hF : F.Finite) {y : ℝ} (hy : y ∉ F) :
    ∃ ε > 0, ∀ t, |t - y| < ε → t ∉ F := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl y hy
  exact ⟨ε, hε, fun t ht => h (by rw [mem_ball, Real.dist_eq]; exact ht)⟩

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

theorem Ok.a_mem (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Icc (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

theorem Ok.a_mem_prime (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Ioo (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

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

namespace Plane

open Chains
open RudinSeq (Section)

section steps

variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)

variable {A B U r Ω}

theorem rel_refl (st : St) : Rel st st :=
  ⟨fun Z hZ => ⟨Z, hZ, le_rfl, le_rfl, subset_rfl⟩, fun _ _ h => h⟩

theorem rel_trans {st₁ st₂ st₃ : St} (h₁ : Rel st₁ st₂) (h₂ : Rel st₂ st₃) : Rel st₁ st₃ := by
  refine ⟨fun Z hZ => ?_, fun m q h => h₂.2 m q (h₁.2 m q h)⟩
  obtain ⟨β, hβ, h1, h2, h3⟩ := h₂.1 Z hZ
  obtain ⟨γ, hγ, h1', h2', h3'⟩ := h₁.1 β hβ
  exact ⟨γ, hγ, h1'.trans h1, h2.trans h2', h3.trans h3'⟩

/-- The leaf over a height is unique. -/
theorem Inv.leaf_eq {st : St} (hI : Inv A B U r Ω st) {β β' : Box} (hβ : β ∈ st.L)
    (hβ' : β' ∈ st.L) {y : ℝ} (hy : y ∈ β.C) (hy' : y ∈ β'.C) : β = β' := by
  by_contra h
  exact Set.disjoint_left.1 (hI.disj β hβ β' hβ' h) hy hy'

end steps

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
variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)
variable {A B U r Ω}
theorem solution (h2 : ∀ W : Section Q, (W.carrier ∩ B).Nonempty → ∃ (X : Section Q) (S : Set E),
      X.IsStrip W ∧ IsSeparator Q.I S ∧ Disjoint S A ∧ X ∈ Q.G S ∧
      ∀ U ∈ Q.G S, (U.carrier ∩ B).Nonempty)
    {st : St} (hI : Inv A B U r Ω st) (m k : ℕ) :
    ∃ st', Inv A B U r Ω st' ∧ Rel st st' ∧ BTask U Ω m k st' := by
  by_cases hΩ : heights U ∩ Om Ω m = ∅
  · exact ⟨st, hI, rel_refl _, Or.inl hΩ⟩
  -- a chosen point for `Ω m`
  obtain ⟨st₁, hI₁, hR₁, x, y, hpt⟩ : ∃ st₁, Inv A B U r Ω st₁ ∧ Rel st st₁ ∧
      ∃ x y, st₁.pt m = some (x, y) := by
    cases hpm : st.pt m with
    | some q => exact ⟨st, hI, rel_refl _, q.1, q.2, hpm⟩
    | none =>
      obtain ⟨y₀, hy₀H, hy₀Ω⟩ := nonempty_iff_ne_empty.2 hΩ
      obtain ⟨β, hβ, hy₀β⟩ := hI.cover y₀ hy₀H
      have hok := hI.ok β hβ
      by_cases hold : ∃ y' ∈ β.C ∩ Om Ω m, y' ∈ st.heights
      · obtain ⟨y', hy'O, m', x', hm'⟩ := hold
        obtain ⟨hB', hy'H, -⟩ := hI.ptB m' x' y' hm'
        obtain ⟨hI', hR'⟩ := hI.addPoint hpm hB' hy'H hy'O.2 (hI.ptin m' x' y' hm')
          (fun m'' x'' h => hI.uniq m'' m' x'' x' y' h hm')
        exact ⟨_, hI', hR', x', y', Function.update_self ..⟩
      · obtain ⟨S, hS, hSA, hG, hlam⟩ := hI.lam β hβ
        obtain ⟨xp, yp, hxp, hypO, hpB⟩ := exists_B_point hS.1 hok hG hlam
          (hok.2.2.2.inter_Ioo _ _) inter_subset_left ⟨hy₀β, hy₀Ω⟩
        have hypH := hok.2.2.2.1 hypO.1
        obtain ⟨hI', hR'⟩ := hI.addPoint hpm hpB hypH hypO.2
          (fun γ hγ hyγ => by rw [hI.leaf_eq hγ hβ hyγ hypO.1]; exact hxp)
          (fun m'' x'' h => absurd ⟨yp, hypO, m'', x'', h⟩ hold)
        exact ⟨_, hI', hR', xp, yp, Function.update_self ..⟩
  -- the leaf of the chosen point
  obtain ⟨hqB, hyH, hyΩ⟩ := hI₁.ptB m x y hpt
  obtain ⟨β, hβ, hyβ⟩ := hI₁.cover y hyH
  have hxβ := hI₁.ptin m x y hpt β hβ hyβ
  have hok := hI₁.ok β hβ
  have hxU : x ∈ Ioo (U.i : ℝ) (U.j + 1) := hok.a_mem_prime (Ioo_subset_Icc_self hxβ)
  obtain ⟨ε₁, hε₁, hβsub⟩ := hok.2.2.2.mono_heights hyβ
  obtain ⟨ε₂, hε₂, hfar⟩ := exists_far_finite (hI₁.fin.diff (s := st₁.heights) (t := {y}))
    (fun h => h.2 rfl)
  obtain ⟨ε₃, hε₃, hcont⟩ := cont_U U (Ioo_subset_Icc_self hxU) (heights_subset_Icc U hyH)
    (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  set δ := min (min ε₁ ε₂) (min ε₃ (min (min (x - β.a) (β.b - x))
    (min (y - (Ω m).1) ((Ω m).2 - y)))) with hδdef
  have hδ : 0 < δ := by
    have h1 : 0 < x - β.a := by linarith [hxβ.1]
    have h2 : 0 < β.b - x := by linarith [hxβ.2]
    have h3 : 0 < y - (Ω m).1 := by linarith [hyΩ.1]
    have h4 : 0 < (Ω m).2 - y := by linarith [hyΩ.2]
    exact lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (lt_min (lt_min h1 h2) (lt_min h3 h4)))
  have hδ1 : δ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ x - β.a := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ5 : δ ≤ β.b - x := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ6 : δ ≤ y - (Ω m).1 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ7 : δ ≤ (Ω m).2 - y := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Z, hZok, hZlam, hZc, hZne, hZC, hZa, hZb⟩ := exists_pbox h2 hxU hyH hqB hδ
  have hZH : Z.C ⊆ heights U := hZok.2.2.2.1
  have hZβ : Z.C ⊆ β.C := fun t ht => hβsub ⟨hZH ht, by linarith [(hZC ht).1],
    by linarith [(hZC ht).2]⟩
  set β₂ : Box := ⟨β.a, β.b, β.C \ Z.C⟩ with hβ₂def
  have hok₂ : β₂.Ok U := ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.diff_closed hZc⟩
  obtain ⟨S, hS, hSA, hG, hlam⟩ := hI₁.lam β hβ
  obtain ⟨hI₂, hR₂⟩ := hI₁.replace hβ (β₁ := Z) (β₂ := β₂) (union_diff_cancel hZβ)
    disjoint_sdiff_right hZok hok₂ hZlam
    ⟨S, hS, hSA, GB.mono hS.1 hok hG hok₂.2.2.2 sdiff_subset, hlam⟩
    (by linarith [hZa.1]) (by linarith [hZb.2]) le_rfl le_rfl
    (fun m' x' y' hq hy' => by
      by_cases hyy : y' = y
      · subst hyy
        rw [hI₁.uniq m' m x' x y' hq hpt]; exact ⟨hZa.2, hZb.1⟩
      · exact absurd ⟨⟨m', x', hq⟩, hyy⟩ (hfar y' (by
          rw [abs_lt]; constructor <;> linarith [(hZC hy').1, (hZC hy').2])))
    (fun m' x' y' hq hy' => hI₁.ptin m' x' y' hq β hβ hy'.1)
  refine ⟨_, hI₂, rel_trans hR₁ hR₂, Or.inr ⟨x, y, hpt, Z, Or.inr (Or.inl rfl), hZne,
    fun t ht => ⟨by linarith [(hZC ht).1], by linarith [(hZC ht).2]⟩,
    fun x' hx' y' hy' => ?_⟩⟩
  refine hcont x' y' (hZok.a_mem hx') (heights_subset_Icc U (hZH hy')) ?_ ?_
  · rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2, hZa.1, hZb.2]
  · rw [abs_lt]; constructor <;> linarith [(hZC hy').1, (hZC hy').2]
