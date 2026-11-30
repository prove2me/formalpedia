-- Prove2me | solution 1 for PivotADO.OneHop.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:23:26.193598+00:00
-- url     : https://prove2.me/submissions/4e3b9169-229f-47fb-9860-f2ffd745deb7

import Definitions.hex_aa.hex_27.Def_PivotADO_OneHop_PathSystem

set_option autoImplicit false
open scoped Classical

namespace PivotADO.OneHop.SolL6

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {g : ℕ}

abbrev GirthGe (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ a (w : G.Walk a a), w.IsCycle → g ≤ w.length

theorem girthGe_of {g : ℕ} (hg : G.egirth = (g : ℕ∞)) : GirthGe G g := by
  intro a w hw
  have := SimpleGraph.egirth_le_length hw
  rw [hg] at this
  exact_mod_cast this

theorem detour (hG : GirthGe G g) {x y : V} (h : G.Adj x y) (w : G.Walk x y)
    (hw : s(x, y) ∉ w.edges) : g ≤ w.length + 1 := by
  have hp := w.bypass_isPath
  have hne : s(y, x) ∉ w.bypass.edges := by
    intro hm; apply hw; rw [Sym2.eq_swap]; exact w.edges_bypass_subset_edges hm
  have hc : (Walk.cons h.symm w.bypass).IsCycle := (Walk.cons_isCycle_iff _ _).2 ⟨hp, hne⟩
  have h1 := hG _ _ hc
  simp only [Walk.length_cons] at h1
  have := w.length_bypass_le_length
  omega

theorem fin_of_le {e : ℕ∞} {n : ℕ} (h : e ≤ n) : ∃ m : ℕ, e = m ∧ m ≤ n := by
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
  exact ⟨m, rfl, by exact_mod_cast h⟩

theorem edist_adj {x y : V} (h : G.Adj x y) : G.edist x y = 1 := edist_eq_one_iff_adj.2 h

theorem tri_le {x y z : V} {i j : ℕ} (h1 : G.edist x y = i) (h2 : G.edist y z = j) :
    ∃ k : ℕ, G.edist x z = k ∧ k ≤ i + j := by
  have t := G.edist_triangle (u := x) (v := y) (w := z)
  rw [h1, h2] at t
  exact fin_of_le (by exact_mod_cast t)

theorem tri_nat {x y z : V} {i j k : ℕ} (h1 : G.edist x y = i) (h2 : G.edist y z = j)
    (h3 : G.edist x z = k) : k ≤ i + j := by
  have t := G.edist_triangle (u := x) (v := y) (w := z)
  rw [h1, h2, h3] at t
  exact_mod_cast t

theorem adj_lvl {b x y : V} (h : G.Adj x y) {m : ℕ} (hx : G.edist b x = m) :
    ∃ n : ℕ, G.edist b y = n ∧ n ≤ m + 1 ∧ m ≤ n + 1 := by
  obtain ⟨n, hn, hle⟩ := tri_le hx (edist_adj h)
  refine ⟨n, hn, hle, ?_⟩
  exact tri_nat hn (edist_adj h.symm) hx

theorem walk_of_edist {x y : V} {n : ℕ} (h : G.edist x y = n) :
    ∃ p : G.Walk x y, p.length = n := by
  have hr : G.Reachable x y := reachable_of_edist_ne_top (by rw [h]; exact ENat.natCast_ne_top n)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
  exact ⟨p, by rw [h] at hp; exact_mod_cast hp⟩

theorem edist_le_len {x y : V} (p : G.Walk x y) : G.edist x y ≤ p.length := SimpleGraph.edist_le p

theorem split_shortest {b x y : V} (p : G.Walk b x) {L : ℕ} (hpL : p.length = L)
    (hL : G.edist b x = L) (hy : y ∈ p.support) :
    ∃ i j : ℕ, G.edist b y = i ∧ G.edist y x = j ∧ i + j = L := by
  have hs := congrArg Walk.length (p.take_spec hy)
  rw [Walk.length_append] at hs
  obtain ⟨i, hi, hile⟩ := fin_of_le (edist_le_len (p.takeUntil y hy))
  obtain ⟨j, hj, hjle⟩ := fin_of_le (edist_le_len (p.dropUntil y hy))
  have := tri_nat hi hj hL
  exact ⟨i, j, hi, hj, by omega⟩

theorem isPath_of_shortest {x y : V} (p : G.Walk x y) (hp : G.edist x y = p.length) :
    p.IsPath := by
  have : p.bypass = p := by
    apply Walk.bypass_eq_self_of_length_le_length_bypass
    have := edist_le_len p.bypass
    rw [hp] at this
    exact_mod_cast this
  rw [← this]; exact p.bypass_isPath

theorem path_unique (hG : GirthGe G g) {u v : V} (p q : G.Walk u v) (hp : p.IsPath)
    (hq : q.IsPath) (hlen : p.length + q.length < g) : p = q := by
  induction p with
  | nil =>
    exact ((Walk.isPath_iff_eq_nil).1 hq).symm
  | @cons u a v h p' ih =>
    cases q with
    | nil =>
      exact absurd ((Walk.isPath_iff_eq_nil).1 hp) (by simp)
    | @cons _ b _ h2 q' =>
      rw [Walk.cons_isPath_iff] at hp hq
      by_cases hab : a = b
      · subst hab
        have := ih q' hp.1 hq.1 (by simp only [Walk.length_cons] at hlen; omega)
        rw [this]
      · exfalso
        let W : G.Walk u a := (Walk.cons h2 q').append p'.reverse
        have hW : s(u, a) ∉ W.edges := by
          simp only [W, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, List.mem_append,
            List.mem_cons, List.mem_reverse, not_or]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro he
            rcases Sym2.eq_iff.1 he with ⟨_, h'⟩ | ⟨h1, _⟩
            · exact hab h'
            · exact h.ne (by rename_i h3; exact h3.symm)
          · intro he; exact hq.2 (q'.fst_mem_support_of_mem_edges he)
          · intro he; exact hp.2 (p'.fst_mem_support_of_mem_edges he)
        have := detour hG h W hW
        simp only [W, Walk.length_append, Walk.length_cons, Walk.length_reverse] at this hlen
        omega


theorem par_exists {b y : V} {R : ℕ} (hy : G.edist b y = ((R + 1 : ℕ) : ℕ∞)) :
    ∃ x, G.Adj x y ∧ G.edist b x = R := by
  have hy' : G.edist y b = ((R + 1 : ℕ) : ℕ∞) := by rw [edist_comm]; exact hy
  obtain ⟨p, hp⟩ := walk_of_edist hy'
  cases p with
  | nil => simp at hp
  | @cons _ x _ h q =>
    simp only [Walk.length_cons] at hp
    obtain ⟨m, hm, hmle⟩ := fin_of_le (edist_le_len q.reverse)
    obtain ⟨n, hn, h1, h2⟩ := adj_lvl h.symm hm
    rw [hy] at hn
    have : R + 1 = n := by exact_mod_cast hn
    refine ⟨x, h.symm, ?_⟩
    rw [hm]; congr 1; simp only [Walk.length_reverse] at hmle; omega

theorem no_same (hG : GirthGe G g) {b x y : V} (h : G.Adj x y) {R : ℕ}
    (hx : G.edist b x = R) (hy : G.edist b y = R) (hR : 2 * R + 1 < g) : False := by
  obtain ⟨p, hp⟩ := walk_of_edist hx
  obtain ⟨q, hq⟩ := walk_of_edist hy
  have hW : s(x, y) ∉ (p.reverse.append q).edges := by
    simp only [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse, not_or]
    constructor
    · intro he
      obtain ⟨i, j, hi, hj, hij⟩ := split_shortest p hp hx (p.snd_mem_support_of_mem_edges he)
      rw [hy] at hi; rw [edist_adj h.symm] at hj
      have : R = i := by exact_mod_cast hi
      have : j = 1 := by exact_mod_cast hj.symm
      omega
    · intro he
      obtain ⟨i, j, hi, hj, hij⟩ := split_shortest q hq hy (q.fst_mem_support_of_mem_edges he)
      rw [hx] at hi; rw [edist_adj h] at hj
      have : R = i := by exact_mod_cast hi
      have : j = 1 := by exact_mod_cast hj.symm
      omega
  have := detour hG h _ hW
  simp only [Walk.length_append, Walk.length_reverse] at this
  omega

theorem uniq_par (hG : GirthGe G g) {b x x' y : V} (h : G.Adj x y) (h' : G.Adj x' y) {R : ℕ}
    (hx : G.edist b x = R) (hx' : G.edist b x' = R) (hy : G.edist b y = ((R + 1 : ℕ) : ℕ∞))
    (hR : 2 * R + 2 < g) : x = x' := by
  by_contra hne
  obtain ⟨p, hp⟩ := walk_of_edist hx
  obtain ⟨q, hq⟩ := walk_of_edist hx'
  have hW : s(x, y) ∉ (p.reverse.append (q.concat h')).edges := by
    simp only [Walk.edges_append, Walk.edges_reverse, Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_reverse, List.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro he
      obtain ⟨i, j, hi, hj, hij⟩ := split_shortest p hp hx (p.snd_mem_support_of_mem_edges he)
      rw [hy] at hi
      have : R + 1 = i := by exact_mod_cast hi
      omega
    · intro he
      obtain ⟨i, j, hi, hj, hij⟩ := split_shortest q hq hx' (q.snd_mem_support_of_mem_edges he)
      rw [hy] at hi
      have : R + 1 = i := by exact_mod_cast hi
      omega
    · intro he
      rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne h1
      · exact h.ne h1
  have := detour hG h _ hW
  simp only [Walk.length_append, Walk.length_reverse, Walk.length_concat] at this
  omega

theorem children_card [Fintype V] (hG : GirthGe G g) {d : ℕ} (hd : G.IsRegularOfDegree d)
    {b x : V} {R : ℕ} (hx : G.edist b x = ((R + 1 : ℕ) : ℕ∞)) (hR : 2 * R + 3 < g) :
    ((G.neighborFinset x).filter (fun y => G.edist b y = ((R + 2 : ℕ) : ℕ∞))).card = d - 1 := by
  have htot := Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset x) (fun y => G.edist b y = ((R + 2 : ℕ) : ℕ∞))
  rw [G.card_neighborFinset_eq_degree x, hd x] at htot
  obtain ⟨z, hz, hzR⟩ := par_exists hx
  have h1 : ((G.neighborFinset x).filter (fun y => ¬ G.edist b y = ((R + 2 : ℕ) : ℕ∞))).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨z, ?_⟩
    ext y
    simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hxy, hne⟩
      obtain ⟨n, hn, hn1, hn2⟩ := adj_lvl hxy hx
      have hn' : n ≠ R + 2 := by intro e; apply hne; rw [hn, e]
      rcases (show n = R ∨ n = R + 1 by omega) with e | e
      · subst e
        exact uniq_par hG hxy.symm hz hn hzR hx (by omega)
      · subst e
        exact (no_same hG hxy hx hn (by omega)).elim
    · rintro rfl
      refine ⟨hz.symm, ?_⟩
      rw [hzR]; intro e; have : R = R + 2 := by exact_mod_cast e
      omega
  omega

noncomputable def S (G : SimpleGraph V) [Fintype V] (b : V) (n : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.edist b v = (n : ℕ∞))

theorem sphere_succ [Fintype V] (hG : GirthGe G g) (b : V) (R : ℕ) (hR : 2 * R + 2 < g) :
    (S G b (R + 1)).card = ∑ x ∈ S G b R,
      ((G.neighborFinset x).filter (fun y => G.edist b y = ((R + 1 : ℕ) : ℕ∞))).card := by
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S G b R) (t := S G b (R + 1)) (r := G.Adj)
  have hL : ∀ x ∈ S G b R, (Finset.bipartiteAbove G.Adj (S G b (R + 1)) x) =
      (G.neighborFinset x).filter (fun y => G.edist b y = ((R + 1 : ℕ) : ℕ∞)) := by
    intro x _
    ext y
    simp [Finset.bipartiteAbove, S, mem_neighborFinset, and_comm]
  have hRt : ∀ y ∈ S G b (R + 1), (Finset.bipartiteBelow G.Adj (S G b R) y).card = 1 := by
    intro y hy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨z, hz, hzR⟩ := par_exists hy
    rw [Finset.card_eq_one]
    refine ⟨z, ?_⟩
    ext x
    simp only [Finset.bipartiteBelow, S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxy⟩
      exact uniq_par hG hxy hz hx hzR hy hR
    · rintro rfl; exact ⟨hzR, hz⟩
  rw [Finset.sum_congr rfl (fun x hx => by rw [hL x hx])] at key
  rw [key, Finset.sum_congr rfl hRt]
  simp

theorem S_zero [Fintype V] (b : V) : S G b 0 = {b} := by
  ext v
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Nat.cast_zero, edist_eq_zero_iff]
  exact eq_comm

theorem sphere_card [Fintype V] (hG : GirthGe G g) {d : ℕ} (hd : G.IsRegularOfDegree d)
    (b : V) (R : ℕ) (hR1 : 1 ≤ R) (hR : 2 * R + 2 ≤ g) :
    (S G b R).card = d * (d - 1) ^ (R - 1) := by
  induction R, hR1 using Nat.le_induction with
  | base =>
    rw [sphere_succ hG b 0 (by omega), S_zero, Finset.sum_singleton]
    have : (G.neighborFinset b).filter (fun y => G.edist b y = ((0 + 1 : ℕ) : ℕ∞)) =
        G.neighborFinset b := by
      apply Finset.filter_true_of_mem
      intro y hy; rw [mem_neighborFinset] at hy; simpa using edist_adj hy
    rw [this, G.card_neighborFinset_eq_degree, hd b]; simp
  | succ n hn ih =>
    rw [sphere_succ hG b n (by omega)]
    rw [Finset.sum_const_nat (m := d - 1)]
    · rw [ih (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [pow_succ]; ring
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact children_card hG hd hx (by omega)


noncomputable def T (G : SimpleGraph V) [Fintype V] (a b : V) (s R : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.edist a v = (R : ℕ∞) ∧ G.edist b v = ((s + R : ℕ) : ℕ∞))

theorem T_zero [Fintype V] {a b : V} {s : ℕ} (hab : G.edist b a = s) : T G a b s 0 = {a} := by
  ext v
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Nat.cast_zero, edist_eq_zero_iff, add_zero]
  constructor
  · rintro ⟨h, _⟩; exact h.symm
  · rintro rfl; exact ⟨rfl, hab⟩

theorem T_succ [Fintype V] (hG : GirthGe G g) {d : ℕ} (hd : G.IsRegularOfDegree d) {a b : V}
    {s : ℕ} (hab : G.edist b a = s) (hs : 1 ≤ s) (R : ℕ) (hR : 2 * (s + R) + 2 < g) :
    (T G a b s (R + 1)).card = (T G a b s R).card * (d - 1) := by
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := T G a b s R) (t := T G a b s (R + 1)) (r := G.Adj)
  have hL : ∀ x ∈ T G a b s R,
      (Finset.bipartiteAbove G.Adj (T G a b s (R + 1)) x).card = d - 1 := by
    intro x hx
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have e : s + R = (s - 1 + R) + 1 := by omega
    have hxb : G.edist b x = ((s - 1 + R + 1 : ℕ) : ℕ∞) := by rw [← e]; exact hx.2
    rw [← children_card hG hd hxb (by omega)]
    congr 1
    ext y
    simp only [Finset.bipartiteAbove, T, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_neighborFinset]
    have e2 : s - 1 + R + 2 = s + (R + 1) := by omega
    rw [e2]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩
      refine ⟨⟨?_, h2⟩, h3⟩
      obtain ⟨n, hn, hn1, hn2⟩ := adj_lvl h3 hx.1
      have := tri_nat hab hn h2
      rw [hn]; congr 1; omega
  have hRt : ∀ y ∈ T G a b s (R + 1),
      (Finset.bipartiteBelow G.Adj (T G a b s R) y).card = 1 := by
    intro y hy
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨z, hz, hzR⟩ := par_exists hy.1
    obtain ⟨k, hk, hkle⟩ := tri_le hab hzR
    obtain ⟨n, hn, hn1, hn2⟩ := adj_lvl hz hk
    rw [hy.2] at hn
    have hn' : s + (R + 1) = n := by exact_mod_cast hn
    have hk' : k = s + R := by omega
    subst hk'
    rw [Finset.card_eq_one]
    refine ⟨z, ?_⟩
    ext x
    simp only [Finset.bipartiteBelow, T, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    have hy2 : G.edist b y = ((s + R + 1 : ℕ) : ℕ∞) := by rw [hy.2, Nat.add_assoc]
    constructor
    · rintro ⟨⟨_, hx2⟩, hxy⟩
      exact uniq_par hG hxy hz hx2 hk hy2 hR
    · rintro rfl; exact ⟨⟨hzR, hk⟩, hz⟩
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hRt] at key
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at key
  exact key.symm

theorem T_card [Fintype V] (hG : GirthGe G g) {d : ℕ} (hd : G.IsRegularOfDegree d) {a b : V}
    {s : ℕ} (hab : G.edist b a = s) (hs : 1 ≤ s) (R : ℕ) (hR : 2 * (s + R) + 2 ≤ g) :
    (T G a b s R).card = (d - 1) ^ R := by
  induction R with
  | zero => rw [T_zero hab]; simp
  | succ n ih => rw [T_succ hG hd hab hs n (by omega), ih (by omega), pow_succ]

theorem charac (hG : GirthGe G g) (P : PathSystem G) {a b v : V} {s R : ℕ}
    (hab : G.edist b a = s) (hsR : 2 * (s + R) < g) :
    (G.edist a v = R ∧ ∃ h : G.Reachable b v, a ∈ (P.path b v h).support) ↔
      (G.edist a v = R ∧ G.edist b v = ((s + R : ℕ) : ℕ∞)) := by
  constructor
  · rintro ⟨h1, h, hm⟩
    refine ⟨h1, ?_⟩
    have hL := (P.shortest b v h).symm
    obtain ⟨i, j, hi, hj, hij⟩ := split_shortest (P.path b v h) rfl hL hm
    rw [hab] at hi; rw [h1] at hj
    have : s = i := by exact_mod_cast hi
    have : R = j := by exact_mod_cast hj
    rw [hL]; congr 1; omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hr : G.Reachable b v :=
      reachable_of_edist_ne_top (by rw [h2]; exact ENat.natCast_ne_top _)
    refine ⟨hr, ?_⟩
    obtain ⟨p1, hp1⟩ := walk_of_edist hab
    obtain ⟨p2, hp2⟩ := walk_of_edist h1
    have hq : (p1.append p2).IsPath :=
      isPath_of_shortest _ (by rw [h2, Walk.length_append, hp1, hp2])
    have hP : (P.path b v hr).IsPath := isPath_of_shortest _ (P.shortest b v hr).symm
    have hlen : (P.path b v hr).length = s + R := by
      have := P.shortest b v hr; rw [h2] at this; exact_mod_cast this
    have := path_unique hG _ _ hP hq (by rw [hlen, Walk.length_append, hp1, hp2]; omega)
    rw [this, Walk.mem_support_append_iff]
    left; exact p1.end_mem_support

theorem unique_walk (hG : GirthGe G g) {u v : V} {R : ℕ} (h : G.edist u v = R)
    (hR : 2 * R < g) : ∃! p : G.Walk u v, p.length = R := by
  obtain ⟨p, hp⟩ := walk_of_edist h
  refine ⟨p, hp, fun q hq => ?_⟩
  have h1 := isPath_of_shortest p (by rw [h, hp])
  have h2 := isPath_of_shortest q (by rw [h, hq])
  exact path_unique hG q p h2 h1 (by omega)


theorem ball_tree [Fintype V] (hG : GirthGe G g) (u : V) (R : ℕ) (hR : 2 * R + 2 ≤ g) :
    (G.induce {v | G.edist u v ≤ (R : ℕ∞)}).IsTree := by
  set B : Set V := {v | G.edist u v ≤ (R : ℕ∞)} with hB
  have hu : u ∈ B := by simp [hB]
  have : Nonempty B := ⟨⟨u, hu⟩⟩
  have hreach : ∀ n : ℕ, ∀ v (hv : v ∈ B), G.edist u v = n →
      (G.induce B).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro n
    induction n with
    | zero =>
      intro v hv h0
      have : u = v := by simpa [edist_eq_zero_iff] using h0
      subst this; rfl
    | succ n ih =>
      intro v hv hn
      obtain ⟨x, hxv, hx⟩ := par_exists hn
      have h1 : n + 1 ≤ R := by
        have := hv; simp only [hB, Set.mem_setOf_eq] at this; rw [hn] at this
        exact_mod_cast this
      have hxB : x ∈ B := by
        simp only [hB, Set.mem_setOf_eq]; rw [hx]; exact_mod_cast (by omega : n ≤ R)
      have hadj : (G.induce B).Adj ⟨x, hxB⟩ ⟨v, hv⟩ := induce_adj.2 hxv
      exact (ih x hxB hx).trans hadj.reachable
  have hconn : (G.induce B).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨u, hu⟩, fun y => ?_⟩
    obtain ⟨n, hn, _⟩ := fin_of_le y.2
    exact hreach n y.1 y.2 hn
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  set r : B := ⟨u, hu⟩ with hr
  have hlvl : ∀ y : B, ∃ n : ℕ, G.edist u y.1 = n ∧ n ≤ R := fun y => fin_of_le y.2
  have hpar_ex : ∀ y : {y : B // y ≠ r}, ∃ x : B, G.Adj x.1 y.1.1 ∧
      ∃ m : ℕ, G.edist u x.1 = m ∧ G.edist u y.1.1 = ((m + 1 : ℕ) : ℕ∞) := by
    intro y
    obtain ⟨n, hn, hnR⟩ := hlvl y.1
    have hn0 : n ≠ 0 := by
      rintro rfl
      apply y.2
      apply Subtype.ext
      have h0 : G.edist u y.1.1 = 0 := by rw [hn]; rfl
      exact ((edist_eq_zero_iff).1 h0).symm
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨x, hxy, hx⟩ := par_exists hn
    have hxB : x ∈ B := by
      simp only [hB, Set.mem_setOf_eq]; rw [hx]; exact_mod_cast (by omega : m ≤ R)
    exact ⟨⟨x, hxB⟩, hxy, m, hx, hn⟩
  choose par hpar using hpar_ex
  let φ : {y : B // y ≠ r} → (G.induce B).edgeSet := fun y =>
    ⟨s(par y, y.1), (mem_edgeSet _).2 (induce_adj.2 (hpar y).1)⟩
  have hinj : Function.Injective φ := by
    intro y y' heq
    have h := congrArg Subtype.val heq
    simp only [φ] at h
    rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h2
    · exfalso
      obtain ⟨_, m, hm1, hm2⟩ := hpar y
      obtain ⟨_, m', hm1', hm2'⟩ := hpar y'
      rw [h1] at hm1; rw [h2] at hm2
      rw [hm1] at hm2'; rw [hm2] at hm1'
      have e1 : m = m' + 1 := by have := hm2'; norm_cast at this <;> omega
      have e2 : m + 1 = m' := by have := hm1'; norm_cast at this <;> omega
      omega
  have hsurj : Function.Surjective φ := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a c =>
      have hac : G.Adj a.1 c.1 := induce_adj.1 ((mem_edgeSet _).1 he)
      obtain ⟨i, hi, hiR⟩ := hlvl a
      obtain ⟨j, hj, hj1, hj2⟩ := adj_lvl hac hi
      obtain ⟨j', hj', hjR⟩ := hlvl c
      rw [hj] at hj'
      have ejj : j = j' := by exact_mod_cast hj'
      subst ejj
      have hij : i ≠ j := by
        rintro rfl; exact no_same hG hac hi hj (by omega)
      rcases (show j = i + 1 ∨ i = j + 1 by omega) with e | e
      · subst e
        have hcr : c ≠ r := by
          rintro rfl
          have h0 : G.edist u u = ((i + 1 : ℕ) : ℕ∞) := hj
          rw [SimpleGraph.edist_self] at h0
          exact (Nat.succ_ne_zero i) (by exact_mod_cast h0.symm)
        refine ⟨⟨c, hcr⟩, ?_⟩
        obtain ⟨hpa, m, hm1, hm2⟩ := hpar ⟨c, hcr⟩
        rw [hj] at hm2
        have em : i = m := by have := hm2; norm_cast at this <;> omega
        subst em
        have : (par ⟨c, hcr⟩).1 = a.1 := uniq_par hG hpa hac hm1 hi hj (by omega)
        apply Subtype.ext
        simp only [φ]
        rw [Subtype.ext this]
      · subst e
        have har : a ≠ r := by
          rintro rfl
          have h0 : G.edist u u = ((j + 1 : ℕ) : ℕ∞) := hi
          rw [SimpleGraph.edist_self] at h0
          exact (Nat.succ_ne_zero j) (by exact_mod_cast h0.symm)
        refine ⟨⟨a, har⟩, ?_⟩
        obtain ⟨hpa, m, hm1, hm2⟩ := hpar ⟨a, har⟩
        rw [hi] at hm2
        have em : j = m := by have := hm2; norm_cast at this <;> omega
        subst em
        have : (par ⟨a, har⟩).1 = c.1 := uniq_par hG hpa hac.symm hm1 hj hi (by omega)
        apply Subtype.ext
        simp only [φ]
        rw [Subtype.ext this, Sym2.eq_swap]
  have hcard := Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)
  rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card B := Fintype.card_pos
  omega

end PivotADO.OneHop.SolL6

open PivotADO.OneHop PivotADO.OneHop.SolL6

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (d g : ℕ)
    (hd : G.IsRegularOfDegree d) (hg : G.egirth = (g : ℕ∞)) (P : PathSystem G) :
    (∀ (u : V) (R : ℕ), R ≤ treeRadius g →
      (G.induce {v | G.edist u v ≤ (R : ℕ∞)}).IsTree ∧
      (∀ v : V, G.edist u v = (R : ℕ∞) → ∃! p : G.Walk u v, p.length = R) ∧
      (1 ≤ R → Nat.card {v : V // G.edist u v = (R : ℕ∞)} = d * (d - 1) ^ (R - 1))) ∧
    (∀ (a b : V) (R : ℕ), a ≠ b →
      G.edist b a + (R : ℕ∞) ≤ (treeRadius g : ℕ∞) →
      Nat.card {v : V // G.edist a v = (R : ℕ∞) ∧
        ∃ h : G.Reachable b v, a ∈ (P.path b v h).support} = (d - 1) ^ R) := by
  have hG : GirthGe G g := girthGe_of hg
  have hg3 : 3 ≤ g := by
    have := G.three_le_egirth; rw [hg] at this; exact_mod_cast this
  refine ⟨fun u R hR => ⟨?_, ?_, ?_⟩, fun a b R hab hR => ?_⟩
  · exact ball_tree hG u R (by unfold treeRadius at hR; omega)
  · intro v hv; exact unique_walk hG hv (by unfold treeRadius at hR; omega)
  · intro h1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact sphere_card hG hd u R h1 (by unfold treeRadius at hR; omega)
  · obtain ⟨s, hs, _⟩ := fin_of_le (le_trans le_self_add hR)
    rw [hs] at hR
    have hsR : s + R ≤ treeRadius g := by exact_mod_cast hR
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0
        exfalso; apply hab
        have : G.edist b a = 0 := by rw [hs]; rfl
        exact ((SimpleGraph.edist_eq_zero_iff).1 this).symm
      · exact h0
    have hg2 : 2 * (s + R) + 2 ≤ g := by unfold treeRadius at hsR; omega
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : (Finset.univ.filter fun v => G.edist a v = (R : ℕ∞) ∧
        ∃ h : G.Reachable b v, a ∈ (P.path b v h).support) = T G a b s R := by
      ext v
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact charac hG P hs (by omega)
    rw [this]
    exact T_card hG hd hs hs1 R hg2
