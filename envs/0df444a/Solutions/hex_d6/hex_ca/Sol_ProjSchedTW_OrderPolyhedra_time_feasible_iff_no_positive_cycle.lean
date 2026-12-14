-- Prove2me | solution 1 for ProjSchedTW.OrderPolyhedra.time_feasible_iff_no_positive_cycle
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:41:33.170941+00:00
-- url     : https://prove2.me/submissions/16adf8f7-5c7d-4948-8556-6a97ed82e310

import Mathlib
import Definitions.hex_15.hex_15.Def_ProjSchedTW_OrderPolyhedra_Project
import Definitions.hex_ba.hex_03.Def_ProjSchedTW_OrderPolyhedra_Resources
import Definitions.hex_fe.hex_11.Def_ProjSchedTW_OrderPolyhedra_Orders
set_option autoImplicit false
namespace ProjSchedTW.OrderPolyhedra

namespace TFC

variable {n : ℕ}

lemma wl_le_pot (N : Network n) (S : Fin (n+2) → ℝ)
    (h : ∀ a b, (a,b) ∈ N.arcs → (N.wt a b : ℝ) ≤ S b - S a) :
    ∀ (l : List (Fin (n+2))) (a b : Fin (n+2)), l.head? = some a → l.getLast? = some b →
      l.IsChain (fun a b => (a,b) ∈ N.arcs) → (N.walkLength l : ℝ) ≤ S b - S a := by
  intro l
  induction l with
  | nil => intro a b ha; simp at ha
  | cons x t ih =>
    intro a b ha hb hc
    simp at ha; subst ha
    cases t with
    | nil => simp at hb; subst hb; simp [Network.walkLength]
    | cons y t' =>
      rw [List.isChain_cons_cons] at hc
      have h1 := ih y b (by simp) (by simpa using hb) hc.2
      have h2 := h x y hc.1
      simp only [Network.walkLength]
      push_cast
      linarith

lemma wl_snoc (N : Network n) (i j : Fin (n+2)) :
    ∀ l' : List (Fin (n+2)), N.walkLength (l' ++ [i, j]) = N.walkLength (l' ++ [i]) + N.wt i j := by
  intro l'
  induction l' with
  | nil => simp [Network.walkLength]
  | cons x m ih =>
    cases m with
    | nil => simp [Network.walkLength]
    | cons y m' =>
      simp only [List.cons_append, Network.walkLength] at ih ⊢
      rw [ih]; ring

lemma wl_split (N : Network n) (y : Fin (n+2)) (v : List (Fin (n+2))) :
    ∀ (u : List (Fin (n+2))) (x : Fin (n+2)),
      N.walkLength (x :: (u ++ y :: v)) = N.walkLength (x :: (u ++ [y])) + N.walkLength (y :: v) := by
  intro u
  induction u with
  | nil => intro x; simp [Network.walkLength]
  | cons z u ih =>
    intro x
    simp only [List.cons_append, Network.walkLength] at ih ⊢
    rw [ih]; ring

lemma wl_mono (N1 N2 : Network n) (A : Set (Fin (n+2) × Fin (n+2)))
    (h : ∀ a b, (a,b) ∈ A → N1.wt a b ≤ N2.wt a b) :
    ∀ l : List (Fin (n+2)), l.IsChain (fun a b => (a,b) ∈ A) →
      N1.walkLength l ≤ N2.walkLength l := by
  intro l
  induction l with
  | nil => intro _; simp [Network.walkLength]
  | cons x t ih =>
    intro hc
    cases t with
    | nil => simp [Network.walkLength]
    | cons y t' =>
      rw [List.isChain_cons_cons] at hc
      have := ih hc.2
      have := h x y hc.1
      simp only [Network.walkLength]
      omega

lemma reduce (N : Network n) (hN : ¬ N.HasPositiveCycle) :
    ∀ (l : List (Fin (n+2))) (a b : Fin (n+2)), N.IsPath a b l →
      ∃ l', l'.Nodup ∧ N.IsPath a b l' ∧ N.walkLength l ≤ N.walkLength l' := by
  intro l
  induction l with
  | nil => intro a b h; simp [Network.IsPath] at h
  | cons x t ih =>
    intro x' b ⟨h1, h2, h3⟩
    simp at h1; subst h1
    cases t with
    | nil =>
      simp at h2; subst h2
      exact ⟨[x], by simp, ⟨by simp, by simp, by simp⟩, le_refl _⟩
    | cons y t' =>
      rw [List.isChain_cons_cons] at h3
      obtain ⟨l'', hnd, ⟨hh, hl, hc⟩, hle⟩ := ih y b ⟨by simp, by simpa using h2, h3.2⟩
      obtain ⟨r, rfl⟩ : ∃ r, l'' = y :: r := by
        cases l'' with
        | nil => simp at hh
        | cons z r => simp at hh; subst hh; exact ⟨r, rfl⟩
      have hc' : (x :: y :: r).IsChain (fun x b => (x,b) ∈ N.arcs) := by
        rw [List.isChain_cons_cons]; exact ⟨h3.1, hc⟩
      by_cases hx : x ∈ y :: r
      · obtain ⟨u, v, huv⟩ := List.append_of_mem hx
        rw [huv] at hnd hl hc'
        have hc'' : ((x :: u) ++ (x :: v)).IsChain (fun a b => (a,b) ∈ N.arcs) := hc'
        refine ⟨x :: v, ?_, ⟨by simp, ?_, ?_⟩, ?_⟩
        · exact (List.nodup_append.1 hnd).2.1
        · rw [List.getLast?_append] at hl
          simpa [List.getLast?_cons] using hl
        · exact (List.isChain_append.1 hc'').2.1
        · have hc2 : N.walkLength (x :: (u ++ [x])) ≤ 0 := by
            by_contra hpos
            apply hN
            refine ⟨x, x :: (u ++ [x]), by simp, ⟨by simp, by rw [← List.cons_append, List.getLast?_append]; simp, ?_⟩, by omega⟩
            have hc3 : ((x :: u) ++ [x]).IsChain (fun a b => (a,b) ∈ N.arcs) := by
              obtain ⟨hA, hB, hC⟩ := List.isChain_append.1 hc''
              refine List.isChain_append.2 ⟨hA, List.isChain_singleton x, ?_⟩
              intro p hp q hq
              simp at hq; subst hq
              exact hC p hp _ (by simp)
            simpa using hc3
          have hs := wl_split N x v u x
          simp only [Network.walkLength] at hs ⊢
          rw [huv] at hle
          have e1 : N.walkLength (x :: (u ++ x :: v)) = N.wt x y + N.walkLength (u ++ x :: v) := by
            rw [← huv]; rfl
          omega
      · refine ⟨x :: y :: r, ?_, ⟨by simp, ?_, hc'⟩, ?_⟩
        · exact List.nodup_cons.2 ⟨hx, hnd⟩
        · simpa [List.getLast?_cons] using hl
        · simp only [Network.walkLength] at hle ⊢
          omega

lemma wl_append_arc (N : Network n) (i j : Fin (n+2)) (l : List (Fin (n+2))) (a : Fin (n+2))
    (hp : N.IsPath a i l) (hij : (i, j) ∈ N.arcs) :
    N.IsPath a j (l ++ [j]) ∧ N.walkLength (l ++ [j]) = N.walkLength l + N.wt i j := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨l', rfl⟩ : ∃ l', l = l' ++ [i] := by
    rcases List.eq_nil_or_concat l with h | ⟨L, b, h⟩
    · subst h; simp at h1
    · subst h; simp at h2; subst h2; exact ⟨L, by simp⟩
  refine ⟨⟨?_, by simp, ?_⟩, ?_⟩
  · cases l' with
    | nil => simpa using h1
    | cons z m => simpa using h1
  · refine List.isChain_append.2 ⟨h3, List.isChain_singleton j, ?_⟩
    intro p hp q hq
    have e : (l' ++ [i]).getLast? = some i := by simp
    rw [e] at hp
    simp at hp hq; subst hp; subst hq; exact hij
  · have := wl_snoc N i j l'
    simpa using this

lemma arc_iff {K : Type} (P : Project n K) (O : Finset (Fin (n + 2) × Fin (n + 2))) (a b : Fin (n+2)) :
    (a,b) ∈ (P.orderNetwork O).arcs ↔ (a,b) ∈ P.E ∨ (a,b) ∈ O := by
  simp [Project.orderNetwork]

lemma wt_E {K : Type} (P : Project n K) (O : Finset (Fin (n + 2) × Fin (n + 2))) (a b : Fin (n+2))
    (h : (a,b) ∈ P.E) : P.δ a b ≤ (P.orderNetwork O).wt a b := by
  simp only [Project.orderNetwork]
  split_ifs <;> first | exact le_max_left _ _ | exact le_refl _ | (exfalso; contradiction)

lemma wt_O {K : Type} (P : Project n K) (O : Finset (Fin (n + 2) × Fin (n + 2))) (a b : Fin (n+2))
    (h : (a,b) ∈ O) : (P.p a : ℤ) ≤ (P.orderNetwork O).wt a b := by
  simp only [Project.orderNetwork]
  split_ifs <;> first | exact le_max_right _ _ | exact le_refl _ | (exfalso; contradiction)

theorem main {n : ℕ} {K : Type} [Fintype K]
    (P : Project n K) (hP : P.StandingAssumptions)
    (O : Finset (Fin (n + 2) × Fin (n + 2))) (hO : IsStrictOrderSet O) :
    P.IsTimeFeasibleOrder O ↔ ¬ (P.orderNetwork O).HasPositiveCycle := by
  constructor
  · rintro ⟨_, S, ⟨⟨hS0, hS⟩, hE⟩, hO'⟩ ⟨i, l, hl, hp, hpos⟩
    have hw : ∀ a b, (a,b) ∈ (P.orderNetwork O).arcs →
        (((P.orderNetwork O).wt a b : ℤ) : ℝ) ≤ S b - S a := by
      intro a b hab
      have hE' : (a,b) ∈ P.E → (P.δ a b : ℝ) ≤ S b - S a := fun h => hE (a,b) h
      have hO'' : (a,b) ∈ O → (P.p a : ℝ) ≤ S b - S a := fun h => by
        have := hO' (a,b) h
        simp only at this ⊢
        linarith
      rw [arc_iff] at hab
      simp only [Project.orderNetwork]
      split_ifs with h1 h2
      · rw [Int.cast_max]
        exact max_le (hE' h2) (by exact_mod_cast hO'' h1)
      · exact_mod_cast hO'' h1
      · rcases hab with h | h
        · exact hE' h
        · exact absurd h h1
    have := wl_le_pot _ S hw l i i hp.1 hp.2.1 hp.2.2
    have h0 : (0:ℝ) < ((P.orderNetwork O).walkLength l : ℤ) := by exact_mod_cast hpos
    linarith
  · intro hno
    refine ⟨hO, ?_⟩
    set N := P.orderNetwork O with hNdef
    let T : Fin (n+2) → Set ℤ := fun j => {z | ∃ l, N.IsPath 0 j l ∧ z = N.walkLength l}
    have hfin : Set.Finite {l : List (Fin (n+2)) | l.Nodup} :=
      (List.finite_length_le (Fin (n+2)) (n+2)).subset (fun l hl => by
        have := List.Nodup.length_le_card hl
        simpa using this)
    obtain ⟨B, hB⟩ := (hfin.image N.walkLength).bddAbove
    have hbdd : ∀ j, BddAbove (T j) := by
      intro j
      refine ⟨B, ?_⟩
      rintro z ⟨l, hl, rfl⟩
      obtain ⟨l', hnd, hp', hle⟩ := reduce N hno l 0 j hl
      exact le_trans hle (hB ⟨l', hnd, rfl⟩)
    have hpos0 : ∀ j, ∃ l, N.IsPath 0 j l ∧ 0 ≤ N.walkLength l := by
      intro j
      obtain ⟨l, ⟨h1, h2, h3⟩, h4⟩ := hP.2.2.2.2.2.2.2.1 j
      refine ⟨l, ⟨h1, h2, ?_⟩, ?_⟩
      · refine List.IsChain.imp ?_ h3
        intro a b hab
        exact (arc_iff P O a b).2 (Or.inl hab)
      · refine le_trans h4 ?_
        refine wl_mono P.network N (↑P.E) ?_ l h3
        intro a b hab
        exact wt_E P O a b hab
    have hne : ∀ j, (T j).Nonempty := by
      intro j
      obtain ⟨l, hl, _⟩ := hpos0 j
      exact ⟨_, l, hl, rfl⟩
    have hge : ∀ j, 0 ≤ sSup (T j) := by
      intro j
      obtain ⟨l, hl, h0⟩ := hpos0 j
      exact le_trans h0 (le_csSup (hbdd j) ⟨l, hl, rfl⟩)
    have hS0 : sSup (T 0) = 0 := by
      apply le_antisymm _ (hge 0)
      apply csSup_le (hne 0)
      rintro z ⟨l, hl, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hl
      rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
      · simp at h1
      · simp [Network.walkLength]
      · by_contra hpos
        exact hno ⟨0, _, by simp, ⟨h1, h2, h3⟩, by omega⟩
    have harc : ∀ a b, (a,b) ∈ N.arcs → sSup (T a) + N.wt a b ≤ sSup (T b) := by
      intro a b hab
      have : sSup (T a) ≤ sSup (T b) - N.wt a b := by
        apply csSup_le (hne a)
        rintro z ⟨l, hl, rfl⟩
        obtain ⟨hp, hlen⟩ := wl_append_arc N a b l 0 hl hab
        have := le_csSup (hbdd b) (show N.walkLength (l ++ [b]) ∈ T b from ⟨l ++ [b], hp, rfl⟩)
        omega
      omega
    refine ⟨fun j => ((sSup (T j) : ℤ) : ℝ), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [hS0]; simp
    · intro j; show (0:ℝ) ≤ ((sSup (T j) : ℤ) : ℝ); exact_mod_cast hge j
    · intro e he
      have := harc e.1 e.2 ((arc_iff P O _ _).2 (Or.inl he))
      have h2 : P.δ e.1 e.2 ≤ N.wt e.1 e.2 := wt_E P O e.1 e.2 he
      have : ((sSup (T e.1) : ℤ) : ℝ) + (P.δ e.1 e.2 : ℝ) ≤ ((sSup (T e.2) : ℤ) : ℝ) := by exact_mod_cast (by omega : sSup (T e.1) + P.δ e.1 e.2 ≤ sSup (T e.2))
      simp only
      linarith
    · intro e he
      have := harc e.1 e.2 ((arc_iff P O _ _).2 (Or.inr he))
      have h2 : (P.p e.1 : ℤ) ≤ N.wt e.1 e.2 := wt_O P O e.1 e.2 he
      have : ((sSup (T e.1) : ℤ) : ℝ) + (P.p e.1 : ℝ) ≤ ((sSup (T e.2) : ℤ) : ℝ) := by exact_mod_cast (by omega : sSup (T e.1) + (P.p e.1 : ℤ) ≤ sSup (T e.2))
      simp only
      linarith

end TFC

theorem main {n : ℕ} {K : Type} [Fintype K]
    (P : Project n K) (hP : P.StandingAssumptions)
    (O : Finset (Fin (n + 2) × Fin (n + 2))) (hO : IsStrictOrderSet O) :
    P.IsTimeFeasibleOrder O ↔ ¬ (P.orderNetwork O).HasPositiveCycle :=
  TFC.main P hP O hO

end ProjSchedTW.OrderPolyhedra

theorem solution {n : ℕ} {K : Type} [Fintype K]
    (P : ProjSchedTW.OrderPolyhedra.Project n K) (hP : P.StandingAssumptions)
    (O : Finset (Fin (n + 2) × Fin (n + 2))) (hO : ProjSchedTW.OrderPolyhedra.IsStrictOrderSet O) :
    P.IsTimeFeasibleOrder O ↔ ¬ (P.orderNetwork O).HasPositiveCycle :=
  ProjSchedTW.OrderPolyhedra.main P hP O hO
