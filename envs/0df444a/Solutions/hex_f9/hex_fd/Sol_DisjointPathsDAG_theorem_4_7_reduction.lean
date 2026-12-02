-- Prove2me | solution 1 for DisjointPathsDAG.theorem_4_7_reduction
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:56:35.138691+00:00
-- url     : https://prove2.me/submissions/045fc4ed-ea8c-4f0f-98b2-88adffb6c3f2

import Mathlib
import Definitions.hex_83.hex_7f.Def_DisjointPathsDAG_Graph

section
set_option autoImplicit false

namespace DisjointPathsDAG.Dev.Red

variable {n m k : ℕ}

theorem walk_append (G : Digraph n m) (H : Finset (Fin m)) {a b c : Fin n}
    {p q : List (Fin m)} (hp : G.IsWalk H a b p) (hq : G.IsWalk H b c q) :
    G.IsWalk H a c (p ++ q) := by
  induction p generalizing a with
  | nil =>
    have : a = b := hp
    subst this
    exact hq
  | cons e p ih =>
    obtain ⟨h1, h2, h3⟩ := hp
    exact ⟨h1, h2, ih h3⟩

theorem walk_mono (G : Digraph n m) {H H' : Finset (Fin m)} (hH : H ⊆ H') {a b : Fin n}
    (p : List (Fin m)) (hp : G.IsWalk H a b p) : G.IsWalk H' a b p := by
  induction p generalizing a with
  | nil => exact hp
  | cons e p ih =>
    obtain ⟨h1, h2, h3⟩ := hp
    exact ⟨hH h1, h2, ih h3⟩

theorem path_mono (G : Digraph n m) {H H' : Finset (Fin m)} (hH : H ⊆ H') {a b : Fin n}
    {p : List (Fin m)} (hp : G.IsPath H a b p) : G.IsPath H' a b p :=
  ⟨walk_mono G hH p hp.1, hp.2⟩

theorem mem_listsUpTo {α : Type} [Fintype α] (L : ℕ) (p : List α) :
    p ∈ listsUpTo α L ↔ p.length ≤ L := by
  classical
  unfold listsUpTo
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, hl, v, rfl⟩
    simp only [List.Vector.toList_length]
    omega
  · intro h
    exact ⟨p.length, by omega, ⟨p, rfl⟩, rfl⟩

theorem mem_pathsOf (G : Digraph n m) (s t : Fin n) (p : List (Fin m)) :
    p ∈ pathsOf G.tail G.head (· ∈ (Finset.univ : Finset (Fin m))) s t ↔
      G.IsPath Finset.univ s t p := by
  classical
  unfold pathsOf
  rw [Finset.mem_filter, mem_listsUpTo]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have := h.2.length_le_card
    simp [walkVerts, Fintype.card_fin] at this
    rw [Fintype.card_fin]
    omega

/-! ### Part 1 -/

theorem exists_rep (G : Digraph n m) (wt : Fin m → ℝ) (e : Fin m) :
    ∃ e' ∈ lightestCopies G wt, G.tail e' = G.tail e ∧ G.head e' = G.head e ∧ wt e' ≤ wt e := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun e' => G.tail e' = G.tail e ∧ G.head e' = G.head e
  have hS : S.Nonempty := ⟨e, by simp [S]⟩
  obtain ⟨e', he', hmin⟩ := Finset.exists_min_image S (fun x => toLex (wt x, x)) hS
  have he'S : G.tail e' = G.tail e ∧ G.head e' = G.head e := by simpa [S] using he'
  refine ⟨e', ?_, he'S.1, he'S.2, ?_⟩
  · unfold lightestCopies
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro e'' h1 h2
    have := hmin e'' (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1.trans he'S.1, h2.trans he'S.2⟩)
    rw [Prod.Lex.toLex_le_toLex] at this
    exact this
  · have := hmin e (by simp [S])
    rw [Prod.Lex.toLex_le_toLex] at this
    rcases this with h | h
    · exact h.le
    · exact h.1.le


noncomputable def rep (G : Digraph n m) (wt : Fin m → ℝ) (e : Fin m) : Fin m :=
  Classical.choose (exists_rep G wt e)

theorem rep_spec (G : Digraph n m) (wt : Fin m → ℝ) (e : Fin m) :
    rep G wt e ∈ lightestCopies G wt ∧ G.tail (rep G wt e) = G.tail e ∧
      G.head (rep G wt e) = G.head e ∧ wt (rep G wt e) ≤ wt e :=
  Classical.choose_spec (exists_rep G wt e)

theorem rep_walk (G : Digraph n m) (wt : Fin m → ℝ) {a b : Fin n} (p : List (Fin m))
    (h : G.IsWalk Finset.univ a b p) : G.IsWalk (lightestCopies G wt) a b (p.map (rep G wt)) := by
  induction p generalizing a with
  | nil => exact h
  | cons e p ih =>
    obtain ⟨_, h2, h3⟩ := h
    obtain ⟨r1, r2, r3, _⟩ := rep_spec G wt e
    refine ⟨r1, r2.trans h2, ?_⟩
    rw [r3]
    exact ih h3

theorem rep_verts (G : Digraph n m) (wt : Fin m → ℝ) (a : Fin n) (p : List (Fin m)) :
    walkVerts G.head a (p.map (rep G wt)) = walkVerts G.head a p := by
  unfold walkVerts
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  exact (rep_spec G wt e).2.2.1

theorem rep_weight (G : Digraph n m) (wt : Fin m → ℝ) (p : List (Fin m)) :
    pathWeight wt (p.map (rep G wt)) ≤ pathWeight wt p := by
  unfold pathWeight
  induction p with
  | nil => simp
  | cons e p ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (rep_spec G wt e).2.2.2 ih

theorem rep_path (G : Digraph n m) (wt : Fin m → ℝ) {s t : Fin n} {p : List (Fin m)}
    (hp : G.IsPath Finset.univ s t p) :
    ∃ p', G.IsPath (lightestCopies G wt) s t p' ∧ walkVerts G.head s p' = walkVerts G.head s p ∧
      pathWeight wt p' ≤ pathWeight wt p :=
  ⟨p.map (rep G wt), ⟨rep_walk G wt p hp.1, by rw [rep_verts]; exact hp.2⟩, rep_verts G wt s p,
    rep_weight G wt p⟩

theorem card_lt (G : Digraph n m) (wt : Fin m → ℝ) (hG : G.IsAcyclic) (hn : 1 ≤ n) :
    (lightestCopies G wt).card < n ^ 2 := by
  classical
  let t : Finset (Fin n × Fin n) := Finset.univ.filter fun x => x.1 ≠ x.2
  have hmaps : ∀ e ∈ lightestCopies G wt, (fun e => (G.tail e, G.head e)) e ∈ t := by
    intro e _
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    have := hG (G.tail e) [e] ⟨Finset.mem_univ _, rfl, h.symm⟩
    simp at this
  have hinj : Set.InjOn (fun e => (G.tail e, G.head e)) (lightestCopies G wt : Set (Fin m)) := by
    intro e1 h1 e2 h2 h
    simp only [Prod.mk.injEq] at h
    have h1' := (by simpa [lightestCopies] using h1 :
      ∀ e', G.tail e' = G.tail e1 → G.head e' = G.head e1 →
        wt e1 < wt e' ∨ (wt e1 = wt e' ∧ e1 ≤ e'))
    have h2' := (by simpa [lightestCopies] using h2 :
      ∀ e', G.tail e' = G.tail e2 → G.head e' = G.head e2 →
        wt e2 < wt e' ∨ (wt e2 = wt e' ∧ e2 ≤ e'))
    have a1 := h1' e2 h.1.symm h.2.symm
    have a2 := h2' e1 h.1 h.2
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
    · linarith
    · linarith [a2.1]
    · linarith [a1.1]
    · exact le_antisymm a1.2 a2.2
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  have hlt : t.card < (Finset.univ : Finset (Fin n × Fin n)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    refine ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _, ?_⟩
    simp [t]
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hlt
  calc _ ≤ t.card := hc
    _ < n * n := hlt
    _ = n ^ 2 := (sq n).symm

theorem part1_sol (G : Digraph n m) (wt : Fin m → ℝ) (pairs : Fin k → Fin n × Fin n)
    (P : Fin k → List (Fin m)) (h : IsDSPSolutionIn G (lightestCopies G wt) wt pairs P) :
    IsDSPSolution G wt pairs P := by
  obtain ⟨⟨hpath, hdisj⟩, hsh⟩ := h
  refine ⟨⟨fun i => path_mono G (Finset.subset_univ _) (hpath i), hdisj⟩, fun i => ?_⟩
  refine ⟨path_mono G (Finset.subset_univ _) (hpath i), fun p' hp' => ?_⟩
  obtain ⟨p'', hp'', _, hw⟩ := rep_path G wt hp'
  have := (hsh i).2 p'' hp''
  exact le_trans this hw

theorem part1_feas (G : Digraph n m) (wt : Fin m → ℝ) (pairs : Fin k → Fin n × Fin n) :
    DSPFeasible G wt pairs ↔ DSPFeasibleIn G (lightestCopies G wt) wt pairs := by
  constructor
  · rintro ⟨P, ⟨hpath, hdisj⟩, hsh⟩
    choose P' hP' hv hw using fun i => rep_path G wt (hpath i)
    refine ⟨P', ⟨hP', ?_⟩, fun i => ⟨hP' i, fun q hq => ?_⟩⟩
    · intro i j hij
      have := hdisj i j hij
      unfold Digraph.vertSet at this ⊢
      rw [hv i, hv j]
      exact this
    · have := (hsh i).2 q (path_mono G (Finset.subset_univ _) hq)
      exact le_trans (hw i) this
  · rintro ⟨P, hP⟩
    exact ⟨P, part1_sol G wt pairs P hP⟩

end DisjointPathsDAG.Dev.Red
end

section
set_option autoImplicit false

namespace DisjointPathsDAG.Dev.Red

variable {n m k : ℕ}

theorem walk_vert_prefix (G : Digraph n m) (H : Finset (Fin m)) {b : Fin n}
    (p : List (Fin m)) : ∀ (a : Fin n), G.IsWalk H a b p → ∀ y ∈ walkVerts G.head a p,
    ∃ q, G.IsWalk H a y q := by
  induction p with
  | nil =>
    intro a _ y hy
    have : y = a := by simpa [walkVerts] using hy
    subst this
    exact ⟨[], rfl⟩
  | cons e p ih =>
    intro a h y hy
    obtain ⟨h1, h2, h3⟩ := h
    have hy' : y = a ∨ y ∈ walkVerts G.head (G.head e) p := by
      have : walkVerts G.head a (e :: p) = a :: walkVerts G.head (G.head e) p := rfl
      rw [this] at hy
      simpa using hy
    rcases hy' with rfl | hy'
    · exact ⟨[], rfl⟩
    · obtain ⟨q, hq⟩ := ih _ h3 y hy'
      exact ⟨e :: q, h1, h2, hq⟩

theorem walk_nodup (G : Digraph n m) (hG : G.IsAcyclic) {b : Fin n} (p : List (Fin m)) :
    ∀ (a : Fin n), G.IsWalk Finset.univ a b p → (walkVerts G.head a p).Nodup := by
  induction p with
  | nil => intro a _; simp [walkVerts]
  | cons e p ih =>
    intro a h
    obtain ⟨h1, ht, hw⟩ := h
    have : walkVerts G.head a (e :: p) = a :: walkVerts G.head (G.head e) p := rfl
    rw [this, List.nodup_cons]
    refine ⟨fun hy => ?_, ih _ hw⟩
    obtain ⟨q, hq⟩ := walk_vert_prefix G _ p _ hw a hy
    have := hG a (e :: q) ⟨h1, ht, hq⟩
    simp at this

theorem path_of_walk (G : Digraph n m) (hG : G.IsAcyclic) {a b : Fin n} {p : List (Fin m)}
    (h : G.IsWalk Finset.univ a b p) : G.IsPath Finset.univ a b p :=
  ⟨h, walk_nodup G hG p a h⟩

section Dist

variable (G : Digraph n m) (wt : Fin m → ℝ)

theorem dist_le (s v : Fin n) (p : List (Fin m)) (hp : G.IsPath Finset.univ s v p) :
    dist G wt s v ≤ ((pathWeight wt p : ℝ) : WithTop ℝ) := by
  unfold dist
  exact Finset.inf_le ((mem_pathsOf G s v p).2 hp)

theorem dist_ne_top (s v : Fin n) (p : List (Fin m)) (hp : G.IsPath Finset.univ s v p) :
    dist G wt s v ≠ ⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top (dist_le G wt s v p hp)

theorem exists_min (s v : Fin n) (h : dist G wt s v ≠ ⊤) :
    ∃ p, G.IsPath Finset.univ s v p ∧ dist G wt s v = ((pathWeight wt p : ℝ) : WithTop ℝ) := by
  unfold dist at h ⊢
  by_cases hne : (pathsOf G.tail G.head (· ∈ (Finset.univ : Finset (Fin m))) s v).Nonempty
  · obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf _ hne
      (fun p => ((pathWeight wt p : ℝ) : WithTop ℝ))
    exact ⟨p, (mem_pathsOf G s v p).1 hp, he⟩
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at h
    simp at h

theorem pathWeight_append (p q : List (Fin m)) :
    pathWeight wt (p ++ q) = pathWeight wt p + pathWeight wt q := by
  simp [pathWeight]

theorem pathWeight_cons (e : Fin m) (p : List (Fin m)) :
    pathWeight wt (e :: p) = wt e + pathWeight wt p := by
  simp [pathWeight]

theorem dist_self (hG : G.IsAcyclic) (s : Fin n) : dist G wt s s = 0 := by
  have hp : G.IsPath Finset.univ s s [] := ⟨rfl, by simp [walkVerts]⟩
  obtain ⟨p, hp', he⟩ := exists_min G wt s s (dist_ne_top G wt s s [] hp)
  have := hG s p hp'.1
  subst this
  rw [he]
  simp [pathWeight]

theorem tri (hG : G.IsAcyclic) (s u v : Fin n) (q : List (Fin m))
    (hd : dist G wt s u ≠ ⊤) (hq : G.IsWalk Finset.univ u v q) :
    dist G wt s v ≤ dist G wt s u + ((pathWeight wt q : ℝ) : WithTop ℝ) := by
  obtain ⟨r, hr, he⟩ := exists_min G wt s u hd
  have hw := walk_append G _ hr.1 hq
  have := dist_le G wt s v _ (path_of_walk G hG hw)
  rw [he, ← WithTop.coe_add, ← pathWeight_append]
  exact this

theorem tele (s : Fin n) (p : List (Fin m)) : ∀ (u v : Fin n),
    G.IsWalk (tightEdges G wt s) u v p → dist G wt s u ≠ ⊤ →
      dist G wt s v = dist G wt s u + ((pathWeight wt p : ℝ) : WithTop ℝ) := by
  induction p with
  | nil =>
    intro u v h _
    have : u = v := h
    subst this
    simp [pathWeight]
  | cons e p ih =>
    intro u v h hd
    obtain ⟨he, ht, hw⟩ := h
    subst ht
    have he' : dist G wt s (G.tail e) ≠ ⊤ ∧
        dist G wt s (G.head e) = dist G wt s (G.tail e) + ((wt e : ℝ) : WithTop ℝ) := by
      simpa [tightEdges] using he
    have hne : dist G wt s (G.head e) ≠ ⊤ := by
      rw [he'.2]
      exact WithTop.add_ne_top.2 ⟨hd, WithTop.coe_ne_top⟩
    rw [ih _ _ hw hne, he'.2, add_assoc, ← WithTop.coe_add, pathWeight_cons]

theorem tight_of (hG : G.IsAcyclic) (s : Fin n) (p : List (Fin m)) : ∀ (u v : Fin n),
    G.IsWalk Finset.univ u v p → dist G wt s u ≠ ⊤ →
      dist G wt s v = dist G wt s u + ((pathWeight wt p : ℝ) : WithTop ℝ) →
      G.IsWalk (tightEdges G wt s) u v p := by
  induction p with
  | nil =>
    intro u v h _ _
    exact h
  | cons e p ih =>
    intro u v h hd hv
    obtain ⟨he, ht, hw⟩ := h
    subst ht
    have h1 : dist G wt s (G.head e) ≤
        dist G wt s (G.tail e) + ((wt e : ℝ) : WithTop ℝ) := by
      have := tri G wt hG s (G.tail e) (G.head e) [e] hd ⟨Finset.mem_univ _, rfl, rfl⟩
      simpa [pathWeight] using this
    have hne1 : dist G wt s (G.head e) ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.add_ne_top.2 ⟨hd, WithTop.coe_ne_top⟩) h1
    have h2 := tri G wt hG s (G.head e) v p hne1 hw
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hd
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 hne1
    rw [← ha, ← hb] at h1
    rw [← hb] at h2
    rw [← ha] at hv
    have h1' : b ≤ a + wt e := by
      rw [← WithTop.coe_add, WithTop.coe_le_coe] at h1
      exact h1
    have hle : ((a + pathWeight wt (e :: p) : ℝ) : WithTop ℝ) ≤
        ((b + pathWeight wt p : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_add, WithTop.coe_add, ← hv]
      exact h2
    rw [WithTop.coe_le_coe, pathWeight_cons] at hle
    have hbe : b = a + wt e := by linarith
    have htight : e ∈ tightEdges G wt s := by
      simp only [tightEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hd, ?_⟩
      rw [← ha, ← hb, hbe, WithTop.coe_add]
    refine ⟨htight, rfl, ih _ _ hw hne1 ?_⟩
    rw [hv, ← hb, hbe, pathWeight_cons, WithTop.coe_add, WithTop.coe_add, add_assoc]

theorem part2_path (hG : G.IsAcyclic) (s t : Fin n) (p : List (Fin m)) :
    G.IsPath (tightEdges G wt s) s t p ↔ G.IsShortestIn Finset.univ wt s t p := by
  constructor
  · intro hp
    have hpu : G.IsPath Finset.univ s t p :=
      path_mono G (Finset.subset_univ _) hp
    have hs : dist G wt s s ≠ ⊤ := by rw [dist_self G wt hG]; exact WithTop.zero_ne_top
    have ht := tele G wt s p s t hp.1 hs
    rw [dist_self G wt hG, zero_add] at ht
    refine ⟨hpu, fun p' hp' => ?_⟩
    have := dist_le G wt s t p' hp'
    rw [ht] at this
    exact WithTop.coe_le_coe.1 this
  · intro hp
    have hs : dist G wt s s ≠ ⊤ := by rw [dist_self G wt hG]; exact WithTop.zero_ne_top
    have hdt : dist G wt s t = ((pathWeight wt p : ℝ) : WithTop ℝ) := by
      obtain ⟨r, hr, he⟩ := exists_min G wt s t (dist_ne_top G wt s t p hp.1)
      rw [he]
      have h2 := dist_le G wt s t p hp.1
      rw [he] at h2
      have h3 : pathWeight wt r ≤ pathWeight wt p := WithTop.coe_le_coe.1 h2
      have h4 : pathWeight wt p ≤ pathWeight wt r := hp.2 r hr
      rw [le_antisymm h3 h4]
    refine ⟨tight_of G wt hG s p s t hp.1.1 hs ?_, hp.1.2⟩
    rw [dist_self G wt hG, zero_add]
    exact hdt

theorem part2_sol (hG : G.IsAcyclic) (pairs : Fin k → Fin n × Fin n) (P : Fin k → List (Fin m)) :
    IsDSPSolution G wt pairs P ↔
      G.IsSolutionIn (fun i => tightEdges G wt (pairs i).1) pairs P := by
  constructor
  · rintro ⟨⟨hpath, hdisj⟩, hsh⟩
    exact ⟨fun i => (part2_path G wt hG _ _ (P i)).2 (hsh i), hdisj⟩
  · rintro ⟨hpath, hdisj⟩
    refine ⟨⟨fun i => ?_, hdisj⟩, fun i => (part2_path G wt hG _ _ (P i)).1 (hpath i)⟩
    exact ((part2_path G wt hG _ _ (P i)).1 (hpath i)).1

end Dist

end DisjointPathsDAG.Dev.Red
end

section
set_option autoImplicit false

namespace DisjointPathsDAG.Dev.Red

theorem two_k_le (k : ℕ) (hk : 3 ≤ k) (q : ℕ)
    (hq : ⌈Real.logb 2 (2 * (k : ℝ))⌉₊ ≤ q) : 2 * k ≤ 2 ^ q := by
  have hpos : (0 : ℝ) < 2 * k := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  have h1 : 2 * (k : ℝ) ≤ 2 ^ q := by
    calc 2 * (k : ℝ) = (2 : ℝ) ^ (Real.logb 2 (2 * k)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (2 * (k : ℝ))⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ ⌈Real.logb 2 (2 * (k : ℝ))⌉₊ := Real.rpow_natCast _ _
      _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
  exact_mod_cast h1

theorem pow_ge (n' : ℕ) (c : ℝ) (q : ℕ)
    (hq : ⌈(c + 1) * Real.logb 2 ((n' : ℝ) + 1)⌉₊ ≤ q) :
    ((n' : ℝ) + 1) ^ (c + 1) ≤ 2 ^ q := by
  have hpos : (0 : ℝ) < (n' : ℝ) + 1 := by positivity
  calc ((n' : ℝ) + 1) ^ (c + 1)
      = ((2 : ℝ) ^ (Real.logb 2 ((n' : ℝ) + 1))) ^ (c + 1) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]
    _ = (2 : ℝ) ^ ((c + 1) * Real.logb 2 ((n' : ℝ) + 1)) := by
        rw [← Real.rpow_mul (by norm_num), mul_comm]
    _ ≤ (2 : ℝ) ^ ((⌈(c + 1) * Real.logb 2 ((n' : ℝ) + 1)⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = (2 : ℝ) ^ ⌈(c + 1) * Real.logb 2 ((n' : ℝ) + 1)⌉₊ := Real.rpow_natCast _ _
    _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq

theorem div_bound (n' : ℕ) (hn : 1 ≤ n') (c : ℝ) (hc : 0 < c) (q : ℕ)
    (hq : ((n' : ℝ) + 1) ^ (c + 1) ≤ 2 ^ q) : (n' : ℝ) / 2 ^ q ≤ (n' : ℝ) ^ (-c) := by
  have hn0 : (0 : ℝ) < n' := by exact_mod_cast hn
  have hX : (0 : ℝ) < 2 ^ q := by positivity
  rw [Real.rpow_neg hn0.le, div_le_iff₀ hX, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have h2 : (n' : ℝ) ^ (c + 1) ≤ ((n' : ℝ) + 1) ^ (c + 1) :=
    Real.rpow_le_rpow hn0.le (by linarith) (by linarith)
  rw [Real.rpow_add_one hn0.ne'] at h2
  nlinarith

theorem clog_bound (c : ℝ) (hc : 0 < c) (A : ℕ) :
    ∃ D : ℕ, ∀ n' : ℕ, A + ⌈(c + 1) * Real.logb 2 ((n' : ℝ) + 1)⌉₊ ≤ D * Nat.clog 2 (n' + 2) := by
  refine ⟨A + ⌈c + 1⌉₊, fun n' => ?_⟩
  have hcl : 1 ≤ Nat.clog 2 (n' + 2) := Nat.clog_pos (by norm_num) (by omega)
  have h1 : (n' + 2 : ℕ) ≤ 2 ^ Nat.clog 2 (n' + 2) := Nat.le_pow_clog (by norm_num) _
  have h2 : Real.logb 2 ((n' : ℝ) + 1) ≤ (Nat.clog 2 (n' + 2) : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    have : ((n' + 2 : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 (n' + 2) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  have h3 : ⌈(c + 1) * Real.logb 2 ((n' : ℝ) + 1)⌉₊ ≤ ⌈c + 1⌉₊ * Nat.clog 2 (n' + 2) := by
    apply Nat.ceil_le.mpr
    push_cast
    have hc1 : c + 1 ≤ (⌈c + 1⌉₊ : ℝ) := Nat.le_ceil _
    have hcl' : (0 : ℝ) ≤ (Nat.clog 2 (n' + 2) : ℝ) := Nat.cast_nonneg _
    have hl0 : (0 : ℝ) ≤ Real.logb 2 ((n' : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by have : (0:ℝ) ≤ n' := Nat.cast_nonneg _; linarith)
    calc (c + 1) * Real.logb 2 ((n' : ℝ) + 1)
        ≤ (c + 1) * (Nat.clog 2 (n' + 2) : ℝ) := by
          apply mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ (⌈c + 1⌉₊ : ℝ) * (Nat.clog 2 (n' + 2) : ℝ) := by
          apply mul_le_mul_of_nonneg_right hc1 hcl'
  calc A + ⌈(c + 1) * Real.logb 2 ((n' : ℝ) + 1)⌉₊
      ≤ A * Nat.clog 2 (n' + 2) + ⌈c + 1⌉₊ * Nat.clog 2 (n' + 2) := by
        have : A ≤ A * Nat.clog 2 (n' + 2) := Nat.le_mul_of_pos_right _ hcl
        omega
    _ = (A + ⌈c + 1⌉₊) * Nat.clog 2 (n' + 2) := by ring

end DisjointPathsDAG.Dev.Red
end

section
set_option autoImplicit false

namespace DisjointPathsDAG

theorem chk_theorem_4_7_reduction {n m k : ℕ} (hk : 3 ≤ k) (G : Digraph n m) (wt : Fin m → ℝ)
    (pairs : Fin k → Fin n × Fin n) (hG : G.IsAcyclic) :
    ((lightestCopies G wt).card < n ^ 2 ∧
      (∀ P, IsDSPSolutionIn G (lightestCopies G wt) wt pairs P → IsDSPSolution G wt pairs P) ∧
      (DSPFeasible G wt pairs ↔ DSPFeasibleIn G (lightestCopies G wt) wt pairs)) ∧
    ((∀ (s t : Fin n) (p : List (Fin m)),
        G.IsPath (tightEdges G wt s) s t p ↔ G.IsShortestIn Finset.univ wt s t p) ∧
      (∀ P : Fin k → List (Fin m), IsDSPSolution G wt pairs P ↔
        G.IsSolutionIn (fun i => tightEdges G wt (pairs i).1) pairs P)) ∧
    (∀ c : ℝ, 0 < c →
      (∀ n' : ℕ, 1 ≤ n' →
        2 * k ≤ 2 ^ (⌈Real.logb 2 (2 * k)⌉₊ + ⌈(c + 1) * Real.logb 2 (n' + 1)⌉₊) ∧
        (n' : ℝ) / 2 ^ (⌈Real.logb 2 (2 * k)⌉₊ + ⌈(c + 1) * Real.logb 2 (n' + 1)⌉₊) ≤
          (n' : ℝ) ^ (-c)) ∧
      ∃ D : ℕ, ∀ n' : ℕ, ⌈Real.logb 2 (2 * k)⌉₊ + ⌈(c + 1) * Real.logb 2 (n' + 1)⌉₊ ≤
        D * Nat.clog 2 (n' + 2)) := by
  have hn : 1 ≤ n := by
    have := (pairs ⟨0, by omega⟩).1
    exact Nat.pos_of_ne_zero (by rintro rfl; exact this.elim0)
  refine ⟨⟨Dev.Red.card_lt G wt hG hn, Dev.Red.part1_sol G wt pairs,
    Dev.Red.part1_feas G wt pairs⟩,
    ⟨Dev.Red.part2_path G wt hG, Dev.Red.part2_sol G wt hG pairs⟩, ?_⟩
  intro c hc
  refine ⟨fun n' hn' => ⟨Dev.Red.two_k_le k hk _ (Nat.le_add_right _ _), ?_⟩, ?_⟩
  · exact Dev.Red.div_bound n' hn' c hc _
      (Dev.Red.pow_ge n' c _ (Nat.le_add_left _ _))
  · exact Dev.Red.clog_bound c hc _

end DisjointPathsDAG

end

theorem solution : type_of% @DisjointPathsDAG.chk_theorem_4_7_reduction := @DisjointPathsDAG.chk_theorem_4_7_reduction
