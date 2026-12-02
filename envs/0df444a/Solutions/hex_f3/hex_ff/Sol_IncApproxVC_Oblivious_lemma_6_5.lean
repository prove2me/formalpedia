-- Prove2me | solution 1 for IncApproxVC.Oblivious.lemma_6_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:58:50.309969+00:00
-- url     : https://prove2.me/submissions/96f9bddc-543c-4199-8b9d-b3f50e16ccbd

import Definitions.hex_e1.hex_55.Def_IncApproxVC_Oblivious_Digraph
import Definitions.hex_f2.hex_b2.Def_IncApproxVC_Oblivious_VertexConnectivity
import Definitions.hex_eb.hex_a8.Def_IncApproxVC_Oblivious_Cuts

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious.Dev.Split

open IncApproxVC.Oblivious

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mem_split_edges (G : Digraph V) (x y : V × Bool) :
    (x, y) ∈ G.split.edges ↔
      (∃ v, x = Digraph.minus v ∧ y = Digraph.plus v) ∨
      ∃ u w, (u, w) ∈ G.edges ∧ x = Digraph.plus u ∧ y = Digraph.minus w := by
  unfold Digraph.split
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
    Prod.exists]
  constructor
  · rintro (⟨v, h1, h2⟩ | ⟨a, b, h, h1, h2⟩)
    · exact Or.inl ⟨v, h1.symm, h2.symm⟩
    · exact Or.inr ⟨a, b, h, h1.symm, h2.symm⟩
  · rintro (⟨v, h1, h2⟩ | ⟨a, b, h, h1, h2⟩)
    · exact Or.inl ⟨v, h1.symm, h2.symm⟩
    · exact Or.inr ⟨a, b, h, h1.symm, h2.symm⟩

theorem outDeg_split_minus (G : Digraph V) (v : V) :
    G.split.outDeg (Digraph.minus v) = 1 := by
  unfold Digraph.outDeg
  rw [Finset.card_eq_one]
  refine ⟨(Digraph.minus v, Digraph.plus v), ?_⟩
  ext ⟨x, y⟩
  simp only [Digraph.outBoundary, Digraph.edgesBetween, Finset.mem_filter, Finset.mem_singleton,
    Finset.mem_compl, Prod.mk.injEq, mem_split_edges]
  constructor
  · rintro ⟨h | ⟨u, w, _, h1, h2⟩, h3, h4⟩
    · obtain ⟨a, h1, h2⟩ := h
      have : a = v := (Prod.ext_iff.1 (h1.symm.trans h3)).1
      subst this; exact ⟨h3, h2⟩
    · subst h3; simp [Digraph.minus, Digraph.plus] at h1
  · rintro ⟨h1, h2⟩
    subst h1; subst h2
    refine ⟨Or.inl ⟨v, rfl, rfl⟩, rfl, ?_⟩
    simp [Digraph.minus, Digraph.plus]

theorem outDeg_split_plus (G : Digraph V) (hG : G.Loopless) (v : V) :
    G.split.outDeg (Digraph.plus v) = G.outDeg v := by
  unfold Digraph.outDeg
  have : G.split.outBoundary {Digraph.plus v} =
      (G.outBoundary {v}).image (fun e => (Digraph.plus e.1, Digraph.minus e.2)) := by
    ext ⟨x, y⟩
    simp only [Digraph.outBoundary, Digraph.edgesBetween, Finset.mem_filter, Finset.mem_singleton,
      Finset.mem_compl, mem_split_edges, Finset.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h | ⟨u, w, hh, h1, h2⟩, h3, h4⟩
      · obtain ⟨a, h1, h2⟩ := h
        exfalso; subst h3; simp [Digraph.minus, Digraph.plus] at h1
      · subst h3
        refine ⟨u, w, ⟨hh, ?_, ?_⟩, ?_, h2.symm⟩
        · exact (by simpa [Digraph.plus] using h1 : v = u).symm
        · intro hw
          have hu : v = u := by simpa [Digraph.plus] using h1
          have hw' : w = v := by simpa using hw
          exact hG _ hh (hu.symm.trans hw'.symm)
        · exact h1.symm
    · rintro ⟨a, b, ⟨hh, h1, h2⟩, h3, h4⟩
      subst h3; subst h4
      refine ⟨Or.inr ⟨a, b, hh, rfl, rfl⟩, by simp [h1], ?_⟩
      simp [Digraph.plus, Digraph.minus]
  rw [this, Finset.card_image_of_injective]
  intro a b h
  simp [Digraph.plus, Digraph.minus, Prod.ext_iff] at h
  exact Prod.ext h.1 h.2

end IncApproxVC.Oblivious.Dev.Split
end

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious.Dev.L65

open IncApproxVC.Oblivious IncApproxVC.Oblivious.Dev.Split

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem mem_Sp (L S : Finset V) (x : V × Bool) :
    x ∈ L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus ↔
      (x.2 = false ∧ (x.1 ∈ L ∨ x.1 ∈ S)) ∨ (x.2 = true ∧ x.1 ∈ L) := by
  obtain ⟨v, b⟩ := x
  cases b <;> simp [Digraph.minus, Digraph.plus, Prod.ext_iff]

theorem mem_Tp (R S : Finset V) (x : V × Bool) :
    x ∈ R.image Digraph.minus ∪ R.image Digraph.plus ∪ S.image Digraph.plus ↔
      (x.2 = false ∧ x.1 ∈ R) ∨ (x.2 = true ∧ (x.1 ∈ R ∨ x.1 ∈ S)) := by
  obtain ⟨v, b⟩ := x
  cases b <;> simp [Digraph.minus, Digraph.plus, Prod.ext_iff]

theorem isCut (L S R : Finset V) (h : Digraph.IsPartition3 L S R) (hL : L.Nonempty)
    (hR : R.Nonempty) :
    Digraph.IsEdgeCut (L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus)
          (R.image Digraph.minus ∪ R.image Digraph.plus ∪ S.image Digraph.plus) := by
  obtain ⟨hu, hLS, hLR, hSR⟩ := h
  have hmem : ∀ v, v ∈ L ∨ v ∈ S ∨ v ∈ R := by
    intro v
    have : v ∈ L ∪ S ∪ R := by rw [hu]; exact Finset.mem_univ v
    simpa [or_assoc] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨v, b⟩
    rw [Finset.mem_union, mem_Sp, mem_Tp]
    simp only [Finset.mem_univ, iff_true]
    rcases hmem v with h | h | h <;> cases b <;> simp [h]
  · rw [Finset.disjoint_left]
    rintro ⟨v, b⟩ h1 h2
    rw [mem_Sp] at h1; rw [mem_Tp] at h2
    simp only at h1 h2
    have a1 := Finset.disjoint_left.1 hLR
    have a2 := Finset.disjoint_left.1 hLS
    have a3 := Finset.disjoint_left.1 hSR
    cases b <;> simp at h1 h2
    · rcases h1 with h1 | h1 <;> [exact a1 h1 h2; exact a3 h1 h2]
    · exact a1 h1 (by tauto)
  · obtain ⟨v, hv⟩ := hL
    exact ⟨Digraph.plus v, by rw [mem_Sp]; simp [Digraph.plus, hv]⟩
  · obtain ⟨v, hv⟩ := hR
    exact ⟨Digraph.minus v, by rw [mem_Tp]; simp [Digraph.minus, hv]⟩

theorem boundary_eq (G : Digraph V) (L S R : Finset V) (h : Digraph.IsPartition3 L S R)
    (hLR : G.edgesBetween L R = ∅) :
    G.split.outBoundary (L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus) =
      S.image (fun v => (Digraph.minus v, Digraph.plus v)) := by
  obtain ⟨hu, hLS, hLR', hSR⟩ := h
  have hmem : ∀ v, v ∈ L ∨ v ∈ S ∨ v ∈ R := by
    intro v
    have : v ∈ L ∪ S ∪ R := by rw [hu]; exact Finset.mem_univ v
    simpa [or_assoc] using this
  have a1 := Finset.disjoint_left.1 hLR'
  have a2 := Finset.disjoint_left.1 hLS
  have a3 := Finset.disjoint_left.1 hSR
  have e0 : ∀ u w, (u, w) ∈ G.edges → u ∈ L → w ∉ R := by
    intro u w hh hu hw
    have : (u, w) ∈ G.edgesBetween L R := by simp [Digraph.edgesBetween, hh, hu, hw]
    rw [hLR] at this; simp at this
  ext ⟨x, y⟩
  simp only [Digraph.outBoundary, Digraph.edgesBetween, Finset.mem_filter, Finset.mem_compl,
    mem_split_edges, mem_Sp, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨h | ⟨u, w, hh, h1, h2⟩, h3, h4⟩
    · obtain ⟨v, h1, h2⟩ := h
      subst h1; subst h2
      refine ⟨v, ?_, rfl, rfl⟩
      simp [Digraph.minus, Digraph.plus] at h3 h4
      exact h3.resolve_left h4
    · subst h1; subst h2
      simp [Digraph.plus, Digraph.minus] at h3 h4
      exfalso
      rcases hmem w with hw | hw | hw
      · exact h4.1 hw
      · exact h4.2 hw
      · exact e0 u w hh h3 hw
  · rintro ⟨v, hv, h1, h2⟩
    subst h1; subst h2
    refine ⟨Or.inl ⟨v, rfl, rfl⟩, ?_, ?_⟩
    · simp [Digraph.minus, hv]
    · simp [Digraph.plus]
      exact fun h => a2 h hv

theorem minus_inj : Function.Injective (Digraph.minus : V → V × Bool) := by
  intro a b h; simpa [Digraph.minus] using h

theorem plus_inj : Function.Injective (Digraph.plus : V → V × Bool) := by
  intro a b h; simpa [Digraph.plus] using h

theorem vol_Sp (G : Digraph V) (hG : G.Loopless) (L S : Finset V) (hLS : Disjoint L S) :
    G.split.vol (L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus) =
      G.vol L + L.card + S.card := by
  unfold Digraph.vol
  have d1 : Disjoint (L.image Digraph.minus) (L.image Digraph.plus) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1; obtain ⟨b, _, h⟩ := h2
    simp [Digraph.minus, Digraph.plus, Prod.ext_iff] at h
  have d2 : Disjoint (L.image Digraph.minus ∪ L.image Digraph.plus) (S.image Digraph.minus) := by
    rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨a, ha, rfl⟩ := h1; obtain ⟨b, hb, h⟩ := h2
      have := minus_inj h; subst this
      exact Finset.disjoint_left.1 hLS ha hb
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨a, ha, rfl⟩ := h1; obtain ⟨b, hb, h⟩ := h2
      simp [Digraph.minus, Digraph.plus, Prod.ext_iff] at h
  rw [Finset.sum_union d2, Finset.sum_union d1, Finset.sum_image (fun a _ b _ h => minus_inj h),
    Finset.sum_image (fun a _ b _ h => plus_inj h),
    Finset.sum_image (fun a _ b _ h => minus_inj h)]
  simp only [outDeg_split_minus, outDeg_split_plus G hG, Finset.sum_const, smul_eq_mul, mul_one]
  ring

end IncApproxVC.Oblivious.Dev.L65

namespace IncApproxVC.Oblivious

open Dev.L65 Dev.Split in
theorem chk_lemma_6_5 {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (hG : G.Loopless)
    (s : V) (L S R : Finset V) (hsep : G.IsSeparationTriple L S R) (hs : s ∈ L) :
    (Digraph.IsEdgeCut (L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus)
          (R.image Digraph.minus ∪ R.image Digraph.plus ∪ S.image Digraph.plus) ∧
        Digraph.plus s ∈ L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus) ∧
      (G.split.outBoundary
          (L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus)).card =
        S.card ∧
      G.split.vol (L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus) =
        G.vol L + L.card + S.card ∧
      ∀ δ : ℕ, 1 ≤ S.card → 1 ≤ δ → (∀ v, δ ≤ G.outDeg v) → (∃ v, G.outDeg v = δ) →
        (G.split.vol (L.image Digraph.minus ∪ L.image Digraph.plus ∪
            S.image Digraph.minus) : ℝ) ≤
          (1 + (S.card : ℝ) / δ) * (G.vol L : ℝ) + 1 := by
  obtain ⟨hp, hL, hR, hLR⟩ := hsep
  have hvol := vol_Sp G hG L S hp.2.1
  refine ⟨⟨isCut L S R hp hL hR, ?_⟩, ?_, hvol, ?_⟩
  · rw [mem_Sp]; simp [Digraph.plus, hs]
  · rw [boundary_eq G L S R hp hLR, Finset.card_image_of_injective]
    intro a b h; simpa [Digraph.minus] using congrArg Prod.fst h
  · intro δ hk hδ hdeg _
    rw [hvol]
    have hV : δ * L.card ≤ G.vol L := by
      have := Finset.card_nsmul_le_sum L (fun v => G.outDeg v) δ (fun v _ => hdeg v)
      simpa [Digraph.vol, mul_comm] using this
    have hVr : (δ : ℝ) * L.card ≤ (G.vol L : ℝ) := by exact_mod_cast hV
    have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    have hkr : (1 : ℝ) ≤ S.card := by exact_mod_cast hk
    have haL : (1 : ℝ) ≤ L.card := by exact_mod_cast Finset.card_pos.2 ⟨s, hs⟩
    have hδ0 : (0 : ℝ) < δ := by linarith
    have h1 : (S.card : ℝ) * L.card ≤ (S.card : ℝ) / δ * (G.vol L : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
      nlinarith
    push_cast
    nlinarith

end IncApproxVC.Oblivious
end

theorem solution : type_of% @IncApproxVC.Oblivious.chk_lemma_6_5 := @IncApproxVC.Oblivious.chk_lemma_6_5
