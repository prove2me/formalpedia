-- Prove2me | solution 1 for MaxIsoVertexCuts.Shredders.lemma_1_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:47:40.01278+00:00
-- url     : https://prove2.me/submissions/3836fdde-99a9-47f7-a468-a03ef55b31ee

import Definitions.hex_38.hex_38.Def_MaxIsoVertexCuts_Shredders_CollectionTargets
import Theorems.hex_9d.hex_4f.Thm_MaxIsoVertexCuts_Shredders_lemma_1_7

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.Shore

theorem mem_nbhd {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (v : Fin n) :
    v ∈ HypRecov.nbhd G L ↔ v ∉ L ∧ ∃ u ∈ L, G.Adj u v := by
  simp [HypRecov.nbhd]

theorem mem_cN {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (v : Fin n) :
    v ∈ closedNbhd G L ↔ v ∈ L ∨ ∃ u ∈ L, G.Adj u v := by
  unfold closedNbhd
  rw [Finset.mem_union, mem_nbhd]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hv : v ∈ L
      · exact Or.inl hv
      · exact Or.inr ⟨hv, h⟩

theorem weight_mono {n : ℕ} (w : Fin n → ℝ) (hw : Positive w) {S S' : VSet n} (h : S ⊆ S') :
    weight w S ≤ weight w S' :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => (hw v).le)

def Feas {n : ℕ} (G : SimpleGraph (Fin n)) (X Y L : VSet n) : Prop :=
  X ⊆ L ∧ Disjoint (closedNbhd G L) Y

def cutOf {n : ℕ} (G : SimpleGraph (Fin n)) (L : VSet n) : Cut n :=
  ⟨L, HypRecov.nbhd G L, Finset.univ \ closedNbhd G L⟩

theorem cutOf_isXY {n : ℕ} (G : SimpleGraph (Fin n)) {X Y L : VSet n} (hX : X.Nonempty)
    (hY : Y.Nonempty) (hXY : Disjoint X Y) (h : Feas G X Y L) : IsXYCut G X Y (cutOf G L) := by
  refine ⟨hX, hY, hXY, ⟨?_, ?_, ?_, ?_, ?_⟩, h.1, ?_⟩
  · simp only [cutOf, Finset.disjoint_left]
    intro v hv hv'
    exact ((mem_nbhd G L v).1 hv').1 hv
  · simp only [cutOf, Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv'
    exact hv' (Finset.mem_union_left _ hv)
  · simp only [cutOf, Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv'
    exact hv' (Finset.mem_union_right _ hv)
  · ext v
    simp only [cutOf, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v ∈ closedNbhd G L
    · rcases Finset.mem_union.1 hv with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · exact Or.inr hv
  · intro u hu v hv hadj
    simp only [cutOf, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
    apply hv
    rw [mem_cN]
    exact Or.inr ⟨u, hu, hadj⟩
  · intro y hy
    simp only [cutOf, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hc
    exact Finset.disjoint_left.1 h.2 hc hy

theorem nbhd_sub_sep {n : ℕ} {G : SimpleGraph (Fin n)} {c : Cut n} (hc : IsCut G c) :
    HypRecov.nbhd G c.L ⊆ c.S := by
  intro v hv
  rw [mem_nbhd] at hv
  obtain ⟨hvL, u, hu, hadj⟩ := hv
  have hall : v ∈ c.L ∪ c.S ∪ c.R := by rw [hc.2.2.2.1]; exact Finset.mem_univ _
  rcases Finset.mem_union.1 hall with h | h
  · rcases Finset.mem_union.1 h with h | h
    · exact absurd h hvL
    · exact h
  · exact absurd hadj (hc.2.2.2.2 u hu v h)

theorem feas_of_cut {n : ℕ} {G : SimpleGraph (Fin n)} {X Y : VSet n} {c : Cut n}
    (h : IsXYCut G X Y c) : Feas G X Y c.L := by
  obtain ⟨_, _, _, hc, hXL, hYR⟩ := h
  refine ⟨hXL, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv hvY
  have hR := hYR hvY
  rcases Finset.mem_union.1 hv with h | h
  · exact Finset.disjoint_left.1 hc.2.1 h hR
  · exact Finset.disjoint_left.1 hc.2.2.1 (nbhd_sub_sep hc h) hR

theorem minShore_iff {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (hw : Positive w)
    {X Y L : VSet n} (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : Disjoint X Y) :
    IsMinShore G w X Y L ↔ Feas G X Y L ∧
      ∀ L', Feas G X Y L' → weight w (HypRecov.nbhd G L) ≤ weight w (HypRecov.nbhd G L') := by
  constructor
  · rintro ⟨c, ⟨hc, hmin⟩, rfl⟩
    refine ⟨feas_of_cut hc, fun L' hL' => ?_⟩
    have h1 := hmin _ (cutOf_isXY G hX hY hXY hL')
    exact (weight_mono w hw (nbhd_sub_sep hc.2.2.2.1)).trans h1
  · rintro ⟨hF, hmin⟩
    refine ⟨cutOf G L, ⟨cutOf_isXY G hX hY hXY hF, fun d hd => ?_⟩, rfl⟩
    exact (hmin _ (feas_of_cut hd)).trans (weight_mono w hw (nbhd_sub_sep hd.2.2.2.1))

end MaxIsoVertexCuts.Shredders.Dev.Shore
end
end

section
set_option autoImplicit false
open Classical
open scoped BigOperators
noncomputable section

namespace MaxIsoVertexCuts.Shredders.Dev.L18

open Dev.Shore

theorem triple {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (hw : Positive w) (T A B C X Y Z : VSet n) (hT : Independent G T)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAT : A ⊂ T) (hBT : B ⊂ T) (hCT : C ⊂ T)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hX : IsMinShore G w A (T \ A) X) (hY : IsMinShore G w B (T \ B) Y)
    (hZ : IsMinShore G w C (T \ C) Z) :
    HypRecov.nbhd G (X ∩ Y ∩ Z) ⊆ HypRecov.nbhd G X ∩ HypRecov.nbhd G Y ∩ HypRecov.nbhd G Z := by
  have h17 := lemma_1_7 (r := 3) G w hw T ![A, B, C] ![X, Y, Z] hT (by norm_num)
    (by intro i; fin_cases i <;> simp [hA, hB, hC, hAT.1, hBT.1, hCT.1])
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm])
    (by intro i; fin_cases i <;> simpa using ‹_›)
  obtain ⟨h1, h2⟩ := h17
  intro v hv
  rw [mem_nbhd] at hv
  obtain ⟨hvD, u, hu, hadj⟩ := hv
  simp only [Finset.mem_inter] at hu hvD
  have cX : v ∈ closedNbhd G X := (mem_cN G X v).2 (Or.inr ⟨u, hu.1.1, hadj⟩)
  have cY : v ∈ closedNbhd G Y := (mem_cN G Y v).2 (Or.inr ⟨u, hu.1.2, hadj⟩)
  have cZ : v ∈ closedNbhd G Z := (mem_cN G Z v).2 (Or.inr ⟨u, hu.2, hadj⟩)
  have nX : v ∉ X → v ∈ HypRecov.nbhd G X := fun h => (Finset.mem_union.1 cX).resolve_left h
  have nY : v ∉ Y → v ∈ HypRecov.nbhd G Y := fun h => (Finset.mem_union.1 cY).resolve_left h
  have nZ : v ∉ Z → v ∈ HypRecov.nbhd G Z := fun h => (Finset.mem_union.1 cZ).resolve_left h
  simp only [Finset.mem_inter]
  by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> by_cases hz : v ∈ Z
  · exact absurd ⟨⟨hx, hy⟩, hz⟩ hvD
  · -- X, Y only
    exfalso
    have hc : 2 ≤ (Finset.univ.filter fun i : Fin 3 => v ∈ ![X, Y, Z] i).card :=
      Finset.one_lt_card.2 ⟨0, by simp [hx], 1, by simp [hy], by decide⟩
    exact h2 v hc 2 (by simpa using nZ hz)
  · exfalso
    have hc : 2 ≤ (Finset.univ.filter fun i : Fin 3 => v ∈ ![X, Y, Z] i).card :=
      Finset.one_lt_card.2 ⟨0, by simp [hx], 2, by simp [hz], by decide⟩
    exact h2 v hc 1 (by simpa using nY hy)
  · exfalso
    have hc : (Finset.univ.filter fun i : Fin 3 => v ∈ ![X, Y, Z] i).card = 1 :=
      Finset.card_eq_one.2 ⟨0, by ext i; fin_cases i <;> simp [hx, hy, hz]⟩
    have := h1 v hc
    have h3 : 2 ≤ (Finset.univ.filter fun i : Fin 3 => v ∈ HypRecov.nbhd G (![X, Y, Z] i)).card :=
      Finset.one_lt_card.2 ⟨1, by simpa using nY hy, 2, by simpa using nZ hz, by decide⟩
    omega
  · exfalso
    have hc : 2 ≤ (Finset.univ.filter fun i : Fin 3 => v ∈ ![X, Y, Z] i).card :=
      Finset.one_lt_card.2 ⟨1, by simp [hy], 2, by simp [hz], by decide⟩
    exact h2 v hc 0 (by simpa using nX hx)
  · exfalso
    have hc : (Finset.univ.filter fun i : Fin 3 => v ∈ ![X, Y, Z] i).card = 1 :=
      Finset.card_eq_one.2 ⟨1, by ext i; fin_cases i <;> simp [hx, hy, hz]⟩
    have := h1 v hc
    have h3 : 2 ≤ (Finset.univ.filter fun i : Fin 3 => v ∈ HypRecov.nbhd G (![X, Y, Z] i)).card :=
      Finset.one_lt_card.2 ⟨0, by simpa using nX hx, 2, by simpa using nZ hz, by decide⟩
    omega
  · exfalso
    have hc : (Finset.univ.filter fun i : Fin 3 => v ∈ ![X, Y, Z] i).card = 1 :=
      Finset.card_eq_one.2 ⟨2, by ext i; fin_cases i <;> simp [hx, hy, hz]⟩
    have := h1 v hc
    have h3 : 2 ≤ (Finset.univ.filter fun i : Fin 3 => v ∈ HypRecov.nbhd G (![X, Y, Z] i)).card :=
      Finset.one_lt_card.2 ⟨0, by simpa using nX hx, 1, by simpa using nY hy, by decide⟩
    omega
  · exact ⟨⟨nX hx, nY hy⟩, nZ hz⟩


theorem reach_empty {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (hw : Positive w) (T A B C X Y Z : VSet n) (hT : Independent G T)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAT : A ⊂ T) (hBT : B ⊂ T) (hCT : C ⊂ T)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hX : IsMinShore G w A (T \ A) X) (hY : IsMinShore G w B (T \ B) Y)
    (hZ : IsMinShore G w C (T \ C) Z) (hR : AReachable G X A) : X ∩ Y ∩ Z = ∅ := by
  have hsub := triple G w hw T A B C X Y Z hT hA hB hC hAT hBT hCT hAB hAC hBC hX hY hZ
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨a, haA, hu, hv, hreach⟩ := hR x (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).1
  have hxX : x ∈ X := (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).1
  have hclosed : ∀ y (hy : y ∈ X), (G.induce (X : Set (Fin n))).Reachable ⟨x, hxX⟩ ⟨y, hy⟩ →
      y ∈ X ∩ Y ∩ Z := by
    intro y hy hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have : ∀ z : (X : Set (Fin n)), Relation.ReflTransGen (G.induce (X : Set (Fin n))).Adj ⟨x, hxX⟩ z →
        z.1 ∈ X ∩ Y ∩ Z := by
      intro z hz
      induction hz with
      | refl => exact hx
      | @tail b c _ hbc ih =>
        by_contra hc
        have hadj : G.Adj b.1 c.1 := hbc
        have hcn : c.1 ∈ HypRecov.nbhd G (X ∩ Y ∩ Z) := by
          rw [Dev.Shore.mem_nbhd]
          exact ⟨hc, b.1, ih, hadj⟩
        have := (Finset.mem_inter.1 (Finset.mem_inter.1 (hsub hcn)).1).1
        exact ((Dev.Shore.mem_nbhd G X c.1).1 this).1 c.2
    exact this ⟨y, hy⟩ hr
  have haD := hclosed a hv hreach
  have haY : a ∈ Y := (Finset.mem_inter.1 (Finset.mem_inter.1 haD).1).2
  have hdB : Disjoint B (T \ B) := Finset.disjoint_sdiff
  have hBne : (T \ B).Nonempty := Finset.sdiff_nonempty.2 hBT.2
  have hY' := ((Dev.Shore.minShore_iff G w hw hB hBne hdB).1 hY).1
  have : a ∈ T \ B := by
    rw [Finset.mem_sdiff]
    exact ⟨hAT.1 haA, Finset.disjoint_left.1 hAB haA⟩
  exact Finset.disjoint_left.1 hY'.2 (Finset.mem_union_left _ haY) this

end MaxIsoVertexCuts.Shredders.Dev.L18

namespace MaxIsoVertexCuts.Shredders

theorem chk_lemma_1_8 {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ)
    (hw : Positive w) (T A B C X Y Z : VSet n) (hT : Independent G T)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAT : A ⊂ T) (hBT : B ⊂ T) (hCT : C ⊂ T)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hX : IsMinShore G w A (T \ A) X) (hY : IsMinShore G w B (T \ B) Y)
    (hZ : IsMinShore G w C (T \ C) Z) :
    HypRecov.nbhd G (X ∩ Y ∩ Z) ⊆ HypRecov.nbhd G X ∩ HypRecov.nbhd G Y ∩ HypRecov.nbhd G Z ∧
    (AReachable G X A → X ∩ Y ∩ Z = ∅) :=
  ⟨Dev.L18.triple G w hw T A B C X Y Z hT hA hB hC hAT hBT hCT hAB hAC hBC hX hY hZ,
   fun hR => Dev.L18.reach_empty G w hw T A B C X Y Z hT hA hB hC hAT hBT hCT hAB hAC hBC hX hY hZ hR⟩

end MaxIsoVertexCuts.Shredders
end
end

theorem solution : type_of% @MaxIsoVertexCuts.Shredders.chk_lemma_1_8 := @MaxIsoVertexCuts.Shredders.chk_lemma_1_8
