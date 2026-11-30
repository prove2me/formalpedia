-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.totalHop_le_reach_sq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:54:12.8102+00:00
-- url     : https://prove2.me/submissions/dedc8f5b-3d70-4ddd-a8c2-8f11b6e47d75

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel
import Theorems.hex_43.hex_45.Thm_ExactDynamicSSSP_ExpectedUpdate_reachable_inv

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal


namespace ExactDynamicSSSP.ExpectedUpdate.S62

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem anc_succ (par : Fin n → Option (Fin n)) (x : Fin n) (k : ℕ) :
    anc par x (k + 1) = (anc par x k).bind par := rfl

theorem anc_add (par : Fin n → Option (Fin n)) (x : Fin n) (k m : ℕ) :
    anc par x (k + m) = (anc par x k).bind (fun y => anc par y m) := by
  induction m with
  | zero => cases anc par x k <;> simp [anc]
  | succ m ih =>
    rw [← Nat.add_assoc, anc_succ, ih]
    cases anc par x k <;> rfl

theorem anc_none_mono (par : Fin n → Option (Fin n)) (x : Fin n) {k j : ℕ}
    (h : anc par x k = none) (hkj : k ≤ j) : anc par x j = none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
  rw [anc_add, h]; rfl

theorem anc_isSome_of_le (par : Fin n → Option (Fin n)) (x : Fin n) {k j : ℕ}
    (h : (anc par x j).isSome) (hkj : k ≤ j) : (anc par x k).isSome := by
  by_contra hc
  rw [Option.not_isSome_iff_eq_none] at hc
  rw [anc_none_mono par x hc hkj] at h
  simp at h

theorem treeDepth_spec (par : Fin n → Option (Fin n)) (s x : Fin n)
    (h : ∃ k, anc par x k = some s) : anc par x (treeDepth par s x) = some s :=
  Nat.sInf_mem (s := {k | anc par x k = some s}) h

theorem treeDepth_le (par : Fin n → Option (Fin n)) (s x : Fin n) {k : ℕ}
    (h : anc par x k = some s) : treeDepth par s x ≤ k :=
  Nat.sInf_le (s := {k | anc par x k = some s}) h

theorem anc_ne_of_lt_treeDepth (par : Fin n → Option (Fin n)) (s x : Fin n) {k : ℕ}
    (h : k < treeDepth par s x) : anc par x k ≠ some s := by
  intro hk; exact absurd (treeDepth_le par s x hk) (Nat.not_le.mpr h)

theorem treeDepth_eq_zero_of_not (par : Fin n → Option (Fin n)) (s x : Fin n)
    (h : ¬ ∃ k, anc par x k = some s) : treeDepth par s x = 0 := by
  have : {k | anc par x k = some s} = ∅ := by
    ext k; exact ⟨fun hk => (h ⟨k, hk⟩).elim, fun hk => hk.elim⟩
  unfold treeDepth; rw [this, Nat.sInf_empty]

/-- Beyond the root the ancestor chain is `none`. -/
theorem anc_none_of_gt (par : Fin n → Option (Fin n)) (s x : Fin n) (hs : par s = none)
    {d k : ℕ} (hd : anc par x d = some s) (hk : d < k) : anc par x k = none := by
  have h1 : anc par x (d + 1) = none := by rw [anc_succ, hd]; exact hs
  exact anc_none_mono par x h1 hk

end ExactDynamicSSSP.ExpectedUpdate.S62

open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.QL

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem anc_succ' (par : Fin n → Option (Fin n)) (x : Fin n) (k : ℕ) :
    anc par x (k + 1) = (par x).bind (fun y => anc par y k) := by
  induction k with
  | zero => simp [anc]
  | succ k ih =>
    show (anc par x (k + 1)).bind par = _
    rw [ih]
    cases par x with
    | none => rfl
    | some y => rfl

theorem anc_add (par : Fin n → Option (Fin n)) (x : Fin n) (i m : ℕ) :
    anc par x (i + m) = (anc par x i).bind (fun z => anc par z m) := by
  induction m with
  | zero => cases h : anc par x i <;> simp [anc, h]
  | succ m ih =>
    show (anc par x (i + m)).bind par = _
    rw [ih]
    cases h : anc par x i with
    | none => rfl
    | some z => rfl

theorem anc_none_of_source {s : Fin n} {par : Fin n → Option (Fin n)} (hs : par s = none)
    (k : ℕ) : anc par s (k + 1) = none := by
  rw [anc_succ', hs]; rfl

/-- walkWeight of a snoc. -/
theorem walkWeight_snoc (G : WDigraph n) :
    ∀ (l : List (Fin n)) (y x : Fin n),
      G.walkWeight (l ++ [y, x]) = G.walkWeight (l ++ [y]) + G.ewt y x
  | [], y, x => by simp [WDigraph.walkWeight]
  | [a], y, x => by simp [WDigraph.walkWeight]
  | a :: b :: l, y, x => by
    have := walkWeight_snoc G (b :: l) y x
    simp only [List.cons_append] at this ⊢
    rw [WDigraph.walkWeight, WDigraph.walkWeight, this, add_assoc]

/-- The ancestor list `[anc 0, …, anc D]` (all defined). -/
noncomputable def ancList (par : Fin n → Option (Fin n)) (x : Fin n) : ℕ → List (Fin n)
  | 0 => [x]
  | k + 1 => match par x with
    | none => [x]
    | some y => x :: ancList par y k

/-- Structure of the chain of a vertex whose ancestors reach `s` in exactly `D` steps. -/
theorem chain_facts (G : WDigraph n) (s : Fin n) (par : Fin n → Option (Fin n))
    (hT : IsSPT G s par) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (∀ k < D, anc par x k ≠ some s) →
      (∀ fuel, D ≤ fuel → parentChain par s fuel x = ancList par x D) ∧
      G.IsWalkFrom s x (ancList par x D).reverse ∧
      G.walkWeight (ancList par x D).reverse = G.dist s x ∧
      G.dist s x ≠ ⊤ := by
  intro D
  induction D with
  | zero =>
    intro x hx _
    simp [anc] at hx
    subst hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro fuel _
      cases fuel with
      | zero => simp [parentChain, ancList]
      | succ f => simp [parentChain, ancList]
    · simp [ancList, WDigraph.IsWalkFrom, WDigraph.IsWalk]
    · simp only [ancList, List.reverse_singleton, WDigraph.walkWeight]
      symm
      apply le_antisymm _ (zero_le)
      unfold WDigraph.dist
      exact iInf₂_le_of_le [x] (by simp [WDigraph.IsWalkFrom, WDigraph.IsWalk]) (by simp [WDigraph.walkWeight])
    · intro h
      have : G.dist x x ≤ 0 := by
        unfold WDigraph.dist
        exact iInf₂_le_of_le [x] (by simp [WDigraph.IsWalkFrom, WDigraph.IsWalk]) (by simp [WDigraph.walkWeight])
      rw [h] at this; exact absurd this (by simp)
  | succ D ih =>
    intro x hx hmin
    have hxs : x ≠ s := by
      intro h; exact hmin 0 (Nat.succ_pos _) (by simp [anc, h])
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      have hx' : anc par y D = some s := hx
      have hmin' : ∀ k < D, anc par y k ≠ some s := by
        intro k hk h
        apply hmin (k + 1) (Nat.succ_lt_succ hk)
        rw [anc_succ', hp]; exact h
      obtain ⟨h1, h2, h3, h4⟩ := ih y hx' hmin'
      obtain ⟨w, hw, hd⟩ := hT.tight x y hp
      have hl : ancList par x (D + 1) = x :: ancList par y D := by simp [ancList, hp]
      -- the list for y ends in y? its reverse starts at s and ends at y
      have hylast : (ancList par y D).reverse.getLast? = some y := h2.2.2
      have hne : (ancList par y D).reverse ≠ [] := h2.1.1
      obtain ⟨L, hL⟩ : ∃ L, (ancList par y D).reverse = L ++ [y] := by
        refine ⟨(ancList par y D).reverse.dropLast, ?_⟩
        have := List.dropLast_append_getLast hne
        rw [List.getLast?_eq_some_getLast hne] at hylast
        have hy : (ancList par y D).reverse.getLast hne = y := Option.some.inj hylast
        rw [hy] at this
        exact this.symm
      have hrev : (ancList par x (D + 1)).reverse = L ++ [y, x] := by
        rw [hl, List.reverse_cons, hL]; simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro fuel hf
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        simp only [parentChain, hxs, if_false, hp]
        rw [h1 f (by omega), hl]
      · rw [hrev]
        refine ⟨⟨by simp, ?_⟩, ?_, by simp⟩
        · have hc := h2.1.2
          rw [hL] at hc
          have : (L ++ [y, x]) = (L ++ [y]) ++ [x] := by simp
          rw [this, List.isChain_append]
          refine ⟨hc, by simp, ?_⟩
          intro a ha b hb
          simp at hb ha; subst hb; subst ha
          show (G.wt y x).isSome
          rw [hw]; rfl
        · have := h2.2.1
          rw [hL] at this
          rw [show L ++ [y, x] = (L ++ [y]) ++ [x] by simp, List.head?_append, this]; rfl
      · rw [hrev, walkWeight_snoc, ← hL, h3, hd]
        simp [WDigraph.ewt, hw]
      · rw [hd]; exact ENNReal.add_ne_top.2 ⟨h4, ENNReal.coe_ne_top⟩

/-- Ancestors before the first visit of `s` are distinct. -/
theorem ancList_nodup (s : Fin n) (par : Fin n → Option (Fin n)) (hs : par s = none) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (∀ k < D, anc par x k ≠ some s) →
      (ancList par x D).Nodup ∧ ∀ k ≤ D, ∃ z, anc par x k = some z ∧ z ∈ ancList par x D := by
  intro D
  induction D with
  | zero =>
    intro x _ _
    refine ⟨by simp [ancList], ?_⟩
    intro k hk; obtain rfl : k = 0 := by omega
    exact ⟨x, by simp [anc], by simp [ancList]⟩
  | succ D ih =>
    intro x hx hmin
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      have hmin' : ∀ k < D, anc par y k ≠ some s := by
        intro k hk h
        apply hmin (k + 1) (Nat.succ_lt_succ hk)
        rw [anc_succ', hp]; exact h
      obtain ⟨hnd, hmem⟩ := ih y hx hmin'
      have hl : ancList par x (D + 1) = x :: ancList par y D := by simp [ancList, hp]
      refine ⟨?_, ?_⟩
      · rw [hl]
        refine List.nodup_cons.2 ⟨?_, hnd⟩
        -- if x = anc y k for some k ≤ D then the chain from x cycles and never reaches s in time
        intro hxm
        have : ∃ k ≤ D, anc par y k = some x := by
          clear hmem
          -- elements of ancList are ancestors
          have key : ∀ (D : ℕ) (z w : Fin n), w ∈ ancList par z D → ∃ k ≤ D, anc par z k = some w := by
            intro D
            induction D with
            | zero => intro z w hw; simp [ancList] at hw; exact ⟨0, le_refl _, by simp [anc, hw]⟩
            | succ D ih2 =>
              intro z w hw
              cases hz : par z with
              | none => simp [ancList, hz] at hw; exact ⟨0, by omega, by simp [anc, hw]⟩
              | some z' =>
                simp only [ancList, hz, List.mem_cons] at hw
                rcases hw with hw | hw
                · exact ⟨0, by omega, by simp [anc, hw]⟩
                · obtain ⟨k, hk, hk'⟩ := ih2 z' w hw
                  exact ⟨k + 1, by omega, by rw [anc_succ', hz]; exact hk'⟩
          exact key D y x hxm
        obtain ⟨k, hk, hkx⟩ := this
        -- anc x (k+1) = some x, so anc x (D+1) = anc x (D+1 - (k+1)) ... contradiction with minimality
        have hper : anc par x (k + 1) = some x := by rw [anc_succ', hp]; exact hkx
        have hsD : anc par x (D + 1) = some s := by rw [anc_succ', hp]; exact hx
        have : anc par x (D + 1 - (k + 1)) = some s := by
          have e : D + 1 = (k + 1) + (D + 1 - (k + 1)) := by omega
          rw [e, anc_add, hper] at hsD
          simpa using hsD
        exact hmin _ (by omega) this
      · intro k hk
        cases k with
        | zero => exact ⟨x, by simp [anc], by rw [hl]; simp⟩
        | succ k =>
          obtain ⟨z, hz, hzm⟩ := hmem k (by omega)
          exact ⟨z, by rw [anc_succ', hp]; exact hz, by rw [hl]; exact List.mem_cons_of_mem _ hzm⟩

end ExactDynamicSSSP.ExpectedUpdate.QL

namespace ExactDynamicSSSP.ExpectedUpdate.QL
open ExactDynamicSSSP.ExpectedUpdate
variable {n : ℕ}

theorem ancList_length (par : Fin n → Option (Fin n)) (s : Fin n) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (ancList par x D).length = D + 1 := by
  intro D
  induction D with
  | zero => intro x _; simp [ancList]
  | succ D ih =>
    intro x hx
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      simp [ancList, hp, ih y hx]

end ExactDynamicSSSP.ExpectedUpdate.QL

open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GWalk

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem adj_iff_ewt_ne_top (G : WDigraph n) (x y : Fin n) : G.Adj x y ↔ G.ewt x y ≠ ⊤ := by
  unfold WDigraph.Adj WDigraph.ewt
  rcases h : G.wt x y with _ | w
  · simp only [Option.isSome_none, Bool.false_eq_true, ne_eq, not_true_eq_false]
  · simp only [Option.isSome_some, ne_eq, true_iff]; exact ENNReal.coe_ne_top

theorem ewt_of_wt (G : WDigraph n) {x y : Fin n} {w : ℝ≥0} (h : G.wt x y = some w) :
    G.ewt x y = (w : ℝ≥0∞) := by
  unfold WDigraph.ewt; rw [h]

theorem adj_of_wt (G : WDigraph n) {x y : Fin n} {w : ℝ≥0} (h : G.wt x y = some w) :
    G.Adj x y := by
  unfold WDigraph.Adj; rw [h]; rfl

theorem walkWeight_cons_cons (G : WDigraph n) (x y : Fin n) (l : List (Fin n)) :
    G.walkWeight (x :: y :: l) = G.ewt x y + G.walkWeight (y :: l) := rfl

theorem isWalkFrom_singleton (G : WDigraph n) (a b c : Fin n) :
    G.IsWalkFrom a b [c] ↔ a = c ∧ b = c := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_singleton,
    Option.some.injEq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by simp, List.isChain_singleton _⟩, h1.symm, h2.symm⟩

theorem isWalkFrom_cons_cons (G : WDigraph n) (a b c d : Fin n) (l : List (Fin n)) :
    G.IsWalkFrom a b (c :: d :: l) ↔ a = c ∧ G.Adj c d ∧ G.IsWalkFrom d b (d :: l) := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_cons_cons,
    Option.some.injEq, List.isChain_cons_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3.symm, h1, h2, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, h3⟩, h1.symm, h4⟩

theorem walk_ne_nil {G : WDigraph n} {a b : Fin n} {l : List (Fin n)}
    (h : G.IsWalkFrom a b l) : l ≠ [] := h.1.1

theorem walk_eq_cons {G : WDigraph n} {a b : Fin n} {l : List (Fin n)}
    (h : G.IsWalkFrom a b l) : ∃ t, l = a :: t := by
  cases l with
  | nil => exact absurd rfl (walk_ne_nil h)
  | cons c t =>
    have : c = a := by simpa using h.2.1
    exact ⟨t, by rw [this]⟩

theorem dist_le (G : WDigraph n) {a b : Fin n} {l : List (Fin n)} (h : G.IsWalkFrom a b l) :
    G.dist a b ≤ G.walkWeight l :=
  iInf₂_le l h

theorem walkWeight_le_cons (G : WDigraph n) (a : Fin n) (m : List (Fin n)) :
    G.walkWeight m ≤ G.walkWeight (a :: m) := by
  cases m with
  | nil => simp [WDigraph.walkWeight]
  | cons b m => rw [walkWeight_cons_cons]; exact le_add_self

theorem walkWeight_le_append (G : WDigraph n) (p q : List (Fin n)) :
    G.walkWeight q ≤ G.walkWeight (p ++ q) := by
  induction p with
  | nil => simp
  | cons a p ih => exact ih.trans (walkWeight_le_cons G a (p ++ q))

/-- Suffix of a walk starting at an occurrence of `c`. -/
theorem isWalkFrom_suffix (G : WDigraph n) {a b c : Fin n} (q : List (Fin n)) :
    ∀ (p : List (Fin n)), G.IsWalkFrom a b (p ++ c :: q) → G.IsWalkFrom c b (c :: q) := by
  intro p
  induction p generalizing a with
  | nil => intro h; exact ⟨h.1, rfl, h.2.2⟩
  | cons d p ih =>
    intro h
    cases p with
    | nil => exact ((isWalkFrom_cons_cons G a b d c q).1 h).2.2
    | cons e p =>
      have h' := ((isWalkFrom_cons_cons G a b d e (p ++ c :: q)).1 h).2.2
      exact ih h'

/-- Appending an arc at the end of a walk. -/
theorem isWalkFrom_append_single (G : WDigraph n) {b c : Fin n} (hbc : G.Adj b c) :
    ∀ (l : List (Fin n)) (a : Fin n), G.IsWalkFrom a b l →
      G.IsWalkFrom a c (l ++ [c]) ∧ G.walkWeight (l ++ [c]) = G.walkWeight l + G.ewt b c := by
  intro l
  induction l with
  | nil => intro a h; exact absurd rfl (walk_ne_nil h)
  | cons d l ih =>
    intro a h
    cases l with
    | nil =>
      obtain ⟨h1, h2⟩ := (isWalkFrom_singleton G a b d).1 h
      subst h1 h2
      exact ⟨(isWalkFrom_cons_cons G _ _ _ _ []).2 ⟨rfl, hbc, (isWalkFrom_singleton G _ _ _).2 ⟨rfl, rfl⟩⟩,
        by simp [WDigraph.walkWeight]⟩
    | cons e l =>
      obtain ⟨rfl, hde, hw⟩ := (isWalkFrom_cons_cons G a b d e l).1 h
      obtain ⟨h1, h2⟩ := ih e hw
      refine ⟨(isWalkFrom_cons_cons G a c a e (l ++ [c])).2 ⟨rfl, hde, h1⟩, ?_⟩
      change G.ewt a e + G.walkWeight ((e :: l) ++ [c]) = G.ewt a e + G.walkWeight (e :: l) + G.ewt b c
      rw [h2, add_assoc]

/-- Triangle inequality: `d(a,c) ≤ d(a,b) + w(b,c)`. -/
theorem dist_le_dist_add_ewt (G : WDigraph n) (a b c : Fin n) :
    G.dist a c ≤ G.dist a b + G.ewt b c := by
  by_cases hbc : G.Adj b c
  · unfold WDigraph.dist
    rw [ENNReal.iInf_add]
    refine le_iInf fun l => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hl => ?_
    obtain ⟨h1, h2⟩ := isWalkFrom_append_single G hbc l a hl
    rw [← h2]
    exact iInf₂_le (l ++ [c]) h1
  · rw [(adj_iff_ewt_ne_top G b c).not, not_not] at hbc
    rw [hbc]; simp

end ExactDynamicSSSP.ExpectedUpdate.GWalk

namespace ExactDynamicSSSP.ExpectedUpdate.PK

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem relaxArc_graph (allowed : Bool) (x y : Fin n)
    (acc : DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)) :
    (relaxArc allowed x y acc).1.graph = acc.1.graph := by
  unfold relaxArc; dsimp only; split_ifs <;> rfl

theorem foldl_graph {β : Type*} (F : DS n × β → Fin n → DS n × β)
    (hF : ∀ a y, (F a y).1.graph = a.1.graph) :
    ∀ (l : List (Fin n)) (a : DS n × β), (l.foldl F a).1.graph = a.1.graph := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons y l ih => intro a; rw [List.foldl_cons, ih, hF]

theorem relaxLoop_graph (inc : Bool) (A : Finset (Fin n)) :
    ∀ (fuel : ℕ) (ds : DS n) (S : Finset (Fin n)) (c : ℕ) (P : Finset (Fin n))
      (E : Finset (Fin n × Fin n)), (relaxLoop inc A fuel ds S c P E).ds.graph = ds.graph := by
  intro fuel
  induction fuel with
  | zero => intro ds S c P E; rfl
  | succ fuel ih =>
    intro ds S c P E
    simp only [relaxLoop]
    split
    · rfl
    · rw [ih]
      rw [foldl_graph _ (fun a y => relaxArc_graph _ _ _ _)]

theorem initDS_graph (G : WDigraph n) (s : Fin n) : (initDS G s).ds.graph = G := by
  unfold initDS
  dsimp only
  rw [relaxLoop_graph]

theorem spt_isSPT (G : WDigraph n) (s : Fin n) : IsSPT G s (spt G s) :=
  (reachable_inv G s (initDS G s).ds ⟨G, [], rfl, initDS_graph G s⟩).2.2.1

/-! ## Lists given by functions -/

theorem walkWeight_ofFn (G : WDigraph n) :
    ∀ (k : ℕ) (f : Fin (k + 1) → Fin n),
      G.walkWeight (List.ofFn f) = ∑ i : Fin k, G.ewt (f i.castSucc) (f i.succ) := by
  intro k
  induction k with
  | zero => intro f; simp [WDigraph.walkWeight]
  | succ k ih =>
    intro f
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    have := ih (fun i => f i.succ)
    rw [List.ofFn_succ] at this
    change G.ewt (f 0) (f (Fin.succ 0)) + G.walkWeight _ = _
    rw [this]
    rfl

theorem isWalk_ofFn (G : WDigraph n) (k : ℕ) (f : Fin (k + 1) → Fin n) :
    G.IsWalk (List.ofFn f) ↔ ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ) := by
  unfold WDigraph.IsWalk
  rw [List.isChain_ofFn]
  constructor
  · rintro ⟨-, h⟩ i
    exact h i.1 (by omega)
  · intro h
    refine ⟨by simp, fun i hi => h ⟨i, by omega⟩⟩

theorem ofFn_get_eq (l : List (Fin n)) (k : ℕ) (hl : l.length = k + 1) :
    List.ofFn (fun i : Fin (k + 1) => l.get ⟨i, by omega⟩) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2; rw [List.getElem_ofFn]; rfl

/-- The tree path of a vertex whose ancestor chain reaches the source. -/
theorem tree_path {G : WDigraph n} {s : Fin n} {par : Fin n → Option (Fin n)}
    (hT : IsSPT G s par) (x : Fin n) (hx : ∃ k, anc par x k = some s) (k : ℕ)
    (hk : treeDepth par s x = k) :
    ∃ f : Fin (k + 1) → Fin n, Function.Injective f ∧ f 0 = s ∧ f (Fin.last k) = x ∧
      (∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) ∧
      ∑ i : Fin k, G.ewt (f i.castSucc) (f i.succ) = G.dist s x := by
  have hD : anc par x k = some s := hk ▸ S62.treeDepth_spec par s x hx
  have hmin : ∀ m < k, anc par x m ≠ some s := fun m hm =>
    S62.anc_ne_of_lt_treeDepth par s x (hk ▸ hm)
  obtain ⟨-, hw, hwt, -⟩ := QL.chain_facts G s par hT k x hD hmin
  obtain ⟨hnd, -⟩ := QL.ancList_nodup s par hT.src_none k x hD hmin
  have hlen := QL.ancList_length par s k x hD
  set l := (QL.ancList par x k).reverse with hl
  have hll : l.length = k + 1 := by rw [hl, List.length_reverse, hlen]
  have hlnd : l.Nodup := List.nodup_reverse.2 hnd
  set f : Fin (k + 1) → Fin n := fun i => l.get ⟨i, by omega⟩ with hf
  have hof : List.ofFn f = l := ofFn_get_eq l k hll
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← List.nodup_ofFn, hof]; exact hlnd
  · have h1 := hw.2.1
    rw [← hof, List.ofFn_succ, List.head?_cons] at h1
    exact Option.some.inj h1
  · have h1 := hw.2.2
    rw [← hof, List.getLast?_eq_getElem?] at h1
    simp only [List.length_ofFn, add_tsub_cancel_right, List.getElem?_ofFn] at h1
    simp at h1
    exact h1
  · rw [← isWalk_ofFn, hof]; exact hw.1
  · rw [← walkWeight_ofFn, hof, hwt]

theorem treeDepth_zero_of_not {par : Fin n → Option (Fin n)} {s x : Fin n}
    (h : ¬ ∃ k, anc par x k = some s) : treeDepth par s x = 0 :=
  S62.treeDepth_eq_zero_of_not par s x h

/-- Every vertex of a walk from `s` given by a function is reachable. -/
theorem reach_ofFn (G : WDigraph n) (s : Fin n) (k : ℕ) (f : Fin (k + 1) → Fin n)
    (h0 : f 0 = s) (hadj : ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) :
    ∀ i : Fin (k + 1), G.Reach s (f i) := by
  intro i
  induction i using Fin.induction with
  | zero => rw [h0]; exact ⟨[s], by simp [WDigraph.IsWalkFrom, WDigraph.IsWalk]⟩
  | succ i ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨_, (GWalk.isWalkFrom_append_single G (hadj i) l s hl).1⟩

end ExactDynamicSSSP.ExpectedUpdate.PK

namespace ExactDynamicSSSP.ExpectedUpdate.PK

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem hop_le_reach (s : Fin n) (g : Sample n) (x : Fin n) :
    hop s g x ≤ reachCount s g ∧ (hop s g x ≠ 0 → g.graph.Reach s x) := by
  classical
  have hT := spt_isSPT g.graph s
  unfold hop
  by_cases hx : ∃ k, anc (spt g.graph s) x k = some s
  · obtain ⟨f, hfi, hf0, hfl, hadj, -⟩ := tree_path hT x hx _ rfl
    have hr := reach_ofFn g.graph s _ f hf0 hadj
    refine ⟨?_, fun _ => hfl ▸ hr _⟩
    have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun y => g.graph.Reach s y) := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
      obtain ⟨i, rfl⟩ := hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hr i
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin] at this
    unfold reachCount
    convert (Nat.le_succ _).trans this
  · rw [treeDepth_zero_of_not hx]
    exact ⟨Nat.zero_le _, fun h => absurd rfl h⟩

theorem sum_hop_le_sq (s : Fin n) (g : Sample n) :
    ∑ x, hop s g x ≤ reachCount s g ^ 2 := by
  classical
  have h1 : ∀ x, hop s g x ≤ if g.graph.Reach s x then reachCount s g else 0 := by
    intro x
    obtain ⟨h1, h2⟩ := hop_le_reach s g x
    split_ifs with h
    · exact h1
    · by_contra hc; exact h (h2 (by omega))
  calc ∑ x, hop s g x ≤ ∑ x, (if g.graph.Reach s x then reachCount s g else 0) :=
        Finset.sum_le_sum (fun x _ => h1 x)
    _ = (Finset.univ.filter fun x => g.graph.Reach s x).card * reachCount s g := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    _ = reachCount s g ^ 2 := by
        rw [sq]; congr 1

theorem totalHop_le_reach_sq' {n : ℕ} (C : ℝ) (s : Fin n) (j : ℕ) :
    totalHop n C s j ≤ ∫⁻ g, ((reachCount s g : ℝ≥0∞)) ^ 2 ∂(gnm n C j) := by
  unfold totalHop
  split_ifs
  · exact zero_le
  · apply lintegral_mono
    intro g
    have := sum_hop_le_sq s g
    show ((∑ x, hop s g x : ℕ) : ℝ≥0∞) ≤ (reachCount s g : ℝ≥0∞) ^ 2
    exact_mod_cast this

end ExactDynamicSSSP.ExpectedUpdate.PK

theorem solution {n : ℕ} (C : ℝ) (s : Fin n) (j : ℕ) :
    ExactDynamicSSSP.ExpectedUpdate.totalHop n C s j ≤
      ∫⁻ g, ((ExactDynamicSSSP.ExpectedUpdate.reachCount s g : ℝ≥0∞)) ^ 2
        ∂(ExactDynamicSSSP.ExpectedUpdate.gnm n C j) :=
  ExactDynamicSSSP.ExpectedUpdate.PK.totalHop_le_reach_sq' C s j

