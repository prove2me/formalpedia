-- Prove2me | solution 1 for ForgetAlt.lemma_3_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:32:08.804398+00:00
-- url     : https://prove2.me/submissions/fe1e2549-b414-404c-97e1-f9cf7700bbb3

import Mathlib
import Definitions.hex_4a.hex_07.Def_ForgetAlt_DoublePathABD
import Definitions.hex_ed.hex_91.Def_ForgetAlt_Postdom
import Theorems.hex_5d.hex_3d.Thm_ForgetAlt_Postdom_cl_spec
import Theorems.hex_e2.hex_00.Thm_ForgetAlt_Postdom_cl_cl
import Theorems.hex_bb.hex_13.Thm_ForgetAlt_Postdom_cl_succ
import Theorems.hex_75.hex_c6.Thm_ForgetAlt_lemma_3_13
import Theorems.hex_99.hex_96.Thm_ForgetAlt_lemma_3_15
namespace ForgetAlt.DU
open BergeMatching.Core SimpleGraph
section general
variable {W : Type} {H : SimpleGraph W} (S : Set (Sym2 W))
def AltOff : ∀ {u v : W}, ℕ → H.Walk u v → Prop
  | _, _, _, .nil => True
  | u, _, c, .cons (v := v) _ q => (s(u, v) ∈ S ↔ c % 2 = 1) ∧ AltOff (c + 1) q
variable {S}
theorem altOff_nil {u : W} (c : ℕ) : AltOff S c (Walk.nil : H.Walk u u) := trivial
theorem altOff_cons {u v w : W} (h : H.Adj u v) (q : H.Walk v w) (c : ℕ) :
    AltOff S c (Walk.cons h q) ↔ (s(u, v) ∈ S ↔ c % 2 = 1) ∧ AltOff S (c + 1) q := Iff.rfl
theorem altOff_congr {u v : W} (p : H.Walk u v) {c c' : ℕ} (hc : c % 2 = c' % 2) :
    AltOff S c p ↔ AltOff S c' p := by
  induction p generalizing c c' with
  | nil => exact Iff.rfl
  | cons h q ih =>
    rw [altOff_cons, altOff_cons, hc, ih (c := c + 1) (c' := c' + 1) (by omega)]
theorem altOff_append {u v w : W} (p : H.Walk u v) (q : H.Walk v w) (c : ℕ) :
    AltOff S c (p.append q) ↔ AltOff S c p ∧ AltOff S (c + p.length) q := by
  induction p generalizing c with
  | nil => simp [AltOff]
  | cons h p ih =>
    rw [Walk.cons_append, altOff_cons, altOff_cons, ih, Walk.length_cons]
    have : c + 1 + p.length = c + (p.length + 1) := by omega
    rw [this, and_assoc]
theorem altOff_concat {u v w : W} (p : H.Walk u v) (h : H.Adj v w) (c : ℕ) :
    AltOff S c (p.concat h) ↔ AltOff S c p ∧ (s(v, w) ∈ S ↔ (c + p.length) % 2 = 1) := by
  rw [Walk.concat_eq_append, altOff_append, altOff_cons]
  simp [AltOff]
theorem altOff_reverse {u v : W} (p : H.Walk u v) (c : ℕ) :
    AltOff S c p.reverse ↔ AltOff S (c + p.length + 1) p := by
  induction p generalizing c with
  | nil => simp [AltOff]
  | @cons a b _ h q ih =>
    rw [Walk.reverse_cons, altOff_append, ih, altOff_cons, Walk.length_reverse, Walk.length_cons]
    simp only [AltOff]
    rw [Sym2.eq_swap]
    constructor
    · rintro ⟨h1, h2, -⟩
      refine ⟨?_, (altOff_congr q (by omega)).1 h1⟩
      rw [h2]; omega
    · rintro ⟨h1, h2⟩
      refine ⟨(altOff_congr q (by omega)).1 h2, ?_, trivial⟩
      rw [h1]; omega
theorem altOff_of_chain {u v : W} (p : H.Walk u v) (c : ℕ)
    (hch : p.edges.IsChain (fun e e' => (e ∈ S ↔ e' ∉ S)))
    (hhd : ∀ e ∈ p.edges.head?, e ∈ S ↔ c % 2 = 1) : AltOff S c p := by
  induction p generalizing c with
  | nil => trivial
  | @cons a b _ h q ih =>
    refine ⟨hhd _ (by simp), ih (c + 1) ?_ ?_⟩
    · rw [Walk.edges_cons] at hch
      exact hch.tail
    · intro e he
      rw [Walk.edges_cons] at hch
      cases hq : q.edges with
      | nil => simp [hq] at he
      | cons e' es =>
        rw [hq] at hch he
        simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at he
        subst he
        have h1 := hhd s(a, b) (by simp)
        have h2 := (List.isChain_cons_cons.1 hch).1
        rw [← not_iff_not, ← h2, h1]
        omega
theorem chain_of_altOff {u v : W} (p : H.Walk u v) (c : ℕ) (h : AltOff S c p) :
    p.edges.IsChain (fun e e' => (e ∈ S ↔ e' ∉ S)) := by
  induction p generalizing c with
  | nil => simp
  | @cons a b _ hab q ih =>
    obtain ⟨h1, h2⟩ := h
    rw [Walk.edges_cons]
    have ihq := ih (c + 1) h2
    cases q with
    | nil => simp
    | @cons b' d _ hbd q' =>
      rw [Walk.edges_cons] at ihq ⊢
      refine List.IsChain.cons_cons ?_ ihq
      obtain ⟨h3, -⟩ := h2
      rw [h1, h3]; omega
theorem isAlternatingWrt_iff_of_head {u v : W} (p : H.Walk u v)
    (hhd : ∀ e ∈ p.edges.head?, e ∉ S) :
    IsAlternatingWrt S p ↔ p.IsTrail ∧ AltOff S 0 p := by
  constructor
  · rintro ⟨ht, hch⟩
    exact ⟨ht, altOff_of_chain p 0 hch (fun e he => by simp [hhd e he])⟩
  · rintro ⟨ht, ha⟩
    exact ⟨ht, chain_of_altOff p 0 ha⟩
theorem isAlternatingWrt_altOff {u v : W} (p : H.Walk u v) (h : IsAlternatingWrt S p) :
    ∃ c, AltOff S c p := by
  by_cases hh : ∃ e ∈ p.edges.head?, e ∈ S
  · obtain ⟨e0, he0, hS0⟩ := hh
    refine ⟨1, altOff_of_chain p _ h.2 (fun e he => ?_)⟩
    rw [Option.mem_def] at he he0; rw [he] at he0; cases he0; simp [hS0]
  · refine ⟨0, altOff_of_chain p _ h.2 (fun e he => ?_)⟩
    simp only [Nat.zero_mod, zero_ne_one, iff_false]
    exact fun hS => hh ⟨e, he, hS⟩
theorem exists_decomp_of_dart {u v : W} (p : H.Walk u v) (d : H.Dart) (hd : d ∈ p.darts) :
    ∃ (p1 : H.Walk u d.fst) (p2 : H.Walk d.snd v), p = p1.append (Walk.cons d.adj p2) := by
  induction p with
  | nil => simp at hd
  | @cons a b c h q ih =>
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact ⟨Walk.nil, q, rfl⟩
    · obtain ⟨p1, p2, rfl⟩ := ih hd
      exact ⟨Walk.cons h p1, p2, rfl⟩
theorem last_entry {u v : W} (T : Set W) (p : H.Walk u v) (hv : v ∈ T) :
    (∀ w ∈ p.support, w ∈ T) ∨
      ∃ (y z : W) (p1 : H.Walk u y) (h : H.Adj y z) (p2 : H.Walk z v),
        p = p1.append (Walk.cons h p2) ∧ y ∉ T ∧ ∀ w ∈ p2.support, w ∈ T := by
  induction p with
  | nil => left; simpa using hv
  | @cons a b c h q ih =>
    rcases ih hv with hq | ⟨y, z, p1, h', p2, rfl, hy, hp2⟩
    · by_cases ha : a ∈ T
      · left; intro w hw
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact ha
        · exact hq w hw
      · right; exact ⟨a, b, Walk.nil, h, q, rfl, ha, hq⟩
    · right; exact ⟨y, z, Walk.cons h p1, h', p2, rfl, hy, hp2⟩
end general
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
abbrev EG (G : SimpleGraph V) (M : G.Subgraph) := extGraph G M
abbrev EM (G : SimpleGraph V) (M : G.Subgraph) := extMatching G M
def AP {x : ExtV V} (p : (extGraph G M).Walk .f x) : Prop :=
  p.IsPath ∧ AltOff (extMatching G M) 0 p
theorem f_edge_not_mem {y : ExtV V} : s(ExtV.f, y) ∉ extMatching G M := by
  rintro (⟨a, b, -, h⟩ | ⟨u, -, h⟩) <;> simp at h
theorem isAltPath_iff_AP {x : ExtV V} (p : (extGraph G M).Walk .f x) :
    IsAltPath (extMatching G M) p ↔ AP p := by
  have hhd : ∀ e ∈ p.edges.head?, e ∉ extMatching G M := by
    intro e he
    cases p with
    | nil => simp at he
    | cons h q =>
      simp only [Walk.edges_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he; exact f_edge_not_mem
  unfold IsAltPath AP
  rw [isAlternatingWrt_iff_of_head p hhd]
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, h1.isTrail, h3⟩⟩
theorem rho_eq_odd_iff (e : Sym2 (ExtV V)) : rho G M e = .odd ↔ e ∈ extMatching G M := by
  unfold rho; split_ifs with h <;> simp [h]
theorem parityOf_eq_odd_iff (k : ℕ) : parityOf k = .odd ↔ k % 2 = 1 := by
  unfold parityOf; split_ifs with h <;> simp [h]
theorem rho_eq_parityOf_iff (e : Sym2 (ExtV V)) (k : ℕ) :
    rho G M e = parityOf k ↔ (e ∈ extMatching G M ↔ k % 2 = 1) := by
  rw [← rho_eq_odd_iff, ← parityOf_eq_odd_iff]
  cases rho G M e <;> cases parityOf k <;> simp
theorem parity_ne_flip (θ : Parity) : θ ≠ θ.flip := by cases θ <;> simp [Parity.flip]
theorem flip_flip (θ : Parity) : θ.flip.flip = θ := by cases θ <;> rfl
theorem parityOf_succ (k : ℕ) : parityOf (k + 1) = (parityOf k).flip := by
  unfold parityOf Parity.flip; split_ifs <;> first | rfl | omega
theorem parity_eq_or (θ : Parity) (θ' : Parity) (h : θ ≠ θ') : θ' = θ.flip := by
  cases θ <;> cases θ' <;> simp_all [Parity.flip]
theorem AP.isPath {x : ExtV V} {p : (extGraph G M).Walk .f x} (h : AP p) : p.IsPath := h.1
theorem AP_append_left {x y : ExtV V} {p : (extGraph G M).Walk .f x}
    {q : (extGraph G M).Walk x y} (h : AP (p.append q)) : AP p :=
  ⟨h.1.of_append_left, ((altOff_append p q 0).1 h.2).1⟩
theorem AP_concat_iff {x y : ExtV V} (p : (extGraph G M).Walk .f x) (h : (extGraph G M).Adj x y) :
    AP (p.concat h) ↔ AP p ∧ y ∉ p.support ∧ rho G M s(x, y) = parityOf p.length := by
  unfold AP
  rw [altOff_concat, rho_eq_parityOf_iff, Walk.isPath_def, Walk.isPath_def, Walk.support_concat]
  rw [List.nodup_append]
  simp only [zero_add, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
    and_self, List.mem_singleton, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, fun hy => h2 y hy y rfl rfl, h4⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    exact ⟨⟨h1, fun a ha b hb hab => h2 (by subst hb; subst hab; exact ha)⟩, h3, h4⟩
theorem AP_nil : AP (Walk.nil : (extGraph G M).Walk .f .f) := ⟨Walk.IsPath.nil, trivial⟩
theorem iInf_attain {ι : Sort*} {P : ι → Prop} (g : ι → ℕ)
    (h : (⨅ (i : ι) (_ : P i), (g i : ℕ∞)) < ⊤) :
    ∃ i, P i ∧ (g i : ℕ∞) = ⨅ (i : ι) (_ : P i), (g i : ℕ∞) := by
  have hne : ∃ n, ∃ i, P i ∧ g i = n := by
    by_contra hc
    push Not at hc
    apply (lt_irrefl (⊤ : ℕ∞))
    calc (⊤ : ℕ∞) = ⨅ (i : ι) (_ : P i), (g i : ℕ∞) := by
            symm; apply le_antisymm le_top
            refine le_iInf fun i => le_iInf fun hi => ?_
            exact absurd rfl (hc (g i) i hi)
      _ < ⊤ := h
  classical
  obtain ⟨i, hi, hgi⟩ := Nat.find_spec hne
  refine ⟨i, hi, le_antisymm ?_ (iInf₂_le i hi)⟩
  refine le_iInf fun j => le_iInf fun hj => ?_
  rw [hgi]; exact_mod_cast Nat.find_min' hne ⟨j, hj, rfl⟩
theorem dist_def' (θ : Parity) (x : ExtV V) :
    dist G M θ x = ⨅ (p : (extGraph G M).Walk .f x) (_ : AP p ∧ parityOf p.length = θ),
      (p.length : ℕ∞) := by
  unfold dist
  congr 1; funext p
  rw [isAltPath_iff_AP]
theorem dist_le {θ : Parity} {x : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hθ : parityOf p.length = θ) : dist G M θ x ≤ p.length := by
  rw [dist_def']; exact iInf₂_le p ⟨hp, hθ⟩
theorem dist_attain {θ : Parity} {x : ExtV V} (h : dist G M θ x < ⊤) :
    ∃ p : (extGraph G M).Walk .f x, AP p ∧ parityOf p.length = θ ∧
      (p.length : ℕ∞) = dist G M θ x := by
  rw [dist_def'] at h ⊢
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := iInf_attain (fun p : (extGraph G M).Walk .f x => p.length) h
  exact ⟨p, h1, h2, h3⟩
theorem dist_parity {θ : Parity} {x : ExtV V} {n : ℕ} (h : dist G M θ x = n) : parityOf n = θ := by
  obtain ⟨p, -, h2, h3⟩ := dist_attain (θ := θ) (x := x) (by rw [h]; exact ENat.natCast_lt_top n)
  rw [h] at h3; norm_cast at h3; rw [← h3]; exact h2
theorem distA_le_dist (θ : Parity) (x : ExtV V) : distA G M x ≤ dist G M θ x := by
  cases θ
  · exact min_le_left _ _
  · exact min_le_right _ _
theorem dist_le_distB (θ : Parity) (x : ExtV V) : dist G M θ x ≤ distB G M x := by
  cases θ
  · exact le_max_left _ _
  · exact le_max_right _ _
theorem distA_le_length {x : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p) :
    distA G M x ≤ p.length :=
  (distA_le_dist _ x).trans (dist_le p hp rfl)
theorem dist_alpha (x : ExtV V) : dist G M (alpha G M x) x = distA G M x := by
  unfold alpha distA
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.1 h)).symm
theorem dist_beta (x : ExtV V) : dist G M (beta G M x) x = distB G M x := by
  unfold beta alpha distB
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.1 h)).symm
theorem dist_odd_ne_even {x : ExtV V} (h : dist G M .odd x < ⊤) : dist G M .odd x ≠ dist G M .even x := by
  intro he
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
  have h1 := dist_parity (G := G) (M := M) (θ := .odd) (x := x) hn.symm
  have h2 := dist_parity (G := G) (M := M) (θ := .even) (x := x) (he ▸ hn.symm)
  rw [h1] at h2; cases h2
theorem distA_lt_distB {x : ExtV V} (h : distA G M x < ⊤) : distA G M x < distB G M x := by
  unfold distA distB at *
  rcases lt_trichotomy (dist G M .odd x) (dist G M .even x) with hl | he | hl
  · rw [min_eq_left hl.le, max_eq_right hl.le]; exact hl
  · exfalso
    rw [he, min_self] at h
    exact dist_odd_ne_even (he ▸ h) he
  · rw [min_eq_right hl.le, max_eq_left hl.le]; exact hl
theorem parity_eq_alpha {x : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hl : (p.length : ℕ∞) = distA G M x) : parityOf p.length = alpha G M x := by
  by_contra hne
  have h1 : parityOf p.length = beta G M x := parity_eq_or _ _ (Ne.symm hne)
  have h2 := dist_le p hp h1
  rw [dist_beta] at h2
  have h3 : distA G M x < ⊤ := hl ▸ ENat.natCast_lt_top _
  have := distA_lt_distB h3
  rw [← hl] at this
  exact absurd (lt_of_lt_of_le this h2) (lt_irrefl _)
theorem exists_prefix {x w : ExtV V} (p : (extGraph G M).Walk .f x) (hw : w ∈ p.support) :
    ∃ (q : (extGraph G M).Walk .f w) (r : (extGraph G M).Walk w x), p = q.append r := by
  classical
  exact ⟨p.takeUntil w hw, p.dropUntil w hw, (p.take_spec hw).symm⟩
theorem length_append_pos {x w y : ExtV V} (q : (extGraph G M).Walk x w)
    (r : (extGraph G M).Walk w y) (hne : w ≠ y) : q.length < (q.append r).length := by
  rw [Walk.length_append]
  have : r.length ≠ 0 := fun h0 => hne (Walk.eq_of_length_eq_zero h0)
  omega
theorem distA_le_of_mem {x w : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hw : w ∈ p.support) : distA G M w ≤ p.length := by
  obtain ⟨q, r, rfl⟩ := exists_prefix p hw
  refine (distA_le_length q (AP_append_left hp)).trans ?_
  rw [Walk.length_append]; exact_mod_cast Nat.le_add_right _ _
theorem distA_lt_of_mem {x w : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hw : w ∈ p.support) (hne : w ≠ x) : distA G M w < p.length := by
  obtain ⟨q, r, rfl⟩ := exists_prefix p hw
  refine (distA_le_length q (AP_append_left hp)).trans_lt ?_
  exact_mod_cast length_append_pos q r hne
theorem dist_odd_f : dist G M .odd (.f : ExtV V) = ⊤ := by
  rw [dist_def']
  refine le_antisymm le_top (le_iInf fun p => le_iInf fun ⟨hp, hpar⟩ => ?_)
  have : p.length = 0 := by
    have := hp.1
    cases p with
    | nil => rfl
    | cons h q =>
      exfalso
      have hm : (ExtV.f : ExtV V) ∈ q.support := q.end_mem_support
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at this
      exact this.1 hm
  rw [this] at hpar; cases hpar
theorem dist_even_f : dist G M .even (.f : ExtV V) = 0 := by
  apply le_antisymm _ (by simp)
  have := dist_le (G := G) (M := M) (θ := .even) Walk.nil AP_nil rfl
  simpa using this
theorem distB_f : distB G M (.f : ExtV V) = ⊤ := by
  unfold distB; rw [dist_odd_f]; simp
theorem vlevelV_eq (x : ExtV V) : vlevelV G M x = dist G M .odd x + dist G M .even x := by
  unfold vlevelV distA distB
  rcases le_total (dist G M .odd x) (dist G M .even x) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]
theorem vlevelE_mk (y z : ExtV V) :
    vlevelE G M s(y, z) = dist G M (rho G M s(y, z)) y + dist G M (rho G M s(y, z)) z + 1 := rfl
theorem parityOf_eq_iff (a b : ℕ) : parityOf a = parityOf b ↔ a % 2 = b % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [parityOf, ha, hb]
theorem orig_adj {a b : V} (h : G.Adj a b) : (extGraph G M).Adj (.orig a) (.orig b) := h
theorem orig_mem_extMatching {a b : V} :
    s(ExtV.orig a, ExtV.orig b) ∈ extMatching G M ↔ s(a, b) ∈ M.edgeSet := by
  constructor
  · rintro (⟨a', b', h, he⟩ | ⟨u, -, he⟩)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [ExtV.orig.injEq] at h1 h2; subst h1; subst h2
        exact (SimpleGraph.Subgraph.mem_edgeSet).2 h
      · simp only [ExtV.orig.injEq] at h1 h2; subst h1; subst h2
        exact (SimpleGraph.Subgraph.mem_edgeSet).2 h.symm
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, -⟩ | ⟨-, h1⟩ <;> cases h1
  · intro h; exact Or.inl ⟨a, b, (SimpleGraph.Subgraph.mem_edgeSet).1 h, rfl⟩
theorem f_not_adj_orig (u : V) : ¬ (extGraph G M).Adj .f (.orig u) := by
  intro h; exact h
theorem exists_pref (u : V) (hu : IsNeutral M u) :
    ∃ p : (extGraph G M).Walk .f (.orig u), AP p ∧ p.length = 2 ∧
      ∀ w ∈ p.support, w = .f ∨ w = .aux u ∨ w = .orig u := by
  have h1 : (extGraph G M).Adj .f (.aux u) := hu
  have h2 : (extGraph G M).Adj (.aux u) (.orig u) := ⟨rfl, hu⟩
  refine ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), ⟨?_, ?_⟩, rfl, ?_⟩
  · rw [Walk.isPath_def]; simp
  · rw [altOff_cons, altOff_cons]
    refine ⟨?_, ?_, altOff_nil _⟩
    · simp only [Nat.zero_mod, zero_ne_one, iff_false]; exact f_edge_not_mem
    · simp only [zero_add, Nat.one_mod, iff_true]; exact Or.inr ⟨u, hu, rfl⟩
  · intro w hw; simp at hw; tauto
theorem exists_pref_aux (u : V) (hu : IsNeutral M u) :
    ∃ p : (extGraph G M).Walk .f (.aux u), AP p ∧ p.length = 1 := by
  have h1 : (extGraph G M).Adj .f (.aux u) := hu
  refine ⟨Walk.cons h1 Walk.nil, ⟨?_, ?_⟩, rfl⟩
  · rw [Walk.isPath_def]; simp
  · rw [altOff_cons]
    refine ⟨?_, altOff_nil _⟩
    simp only [Nat.zero_mod, zero_ne_one, iff_false]; exact f_edge_not_mem
theorem reach_orig_free {u : V} (hu : IsNeutral M u) : Reach G M (.orig u) ∧ distA G M (.orig u) ≤ 2 := by
  obtain ⟨p, hp, hl, -⟩ := exists_pref (G := G) u hu
  have := distA_le_length p hp
  rw [hl] at this
  exact ⟨lt_of_le_of_lt this (by decide), by exact_mod_cast this⟩
theorem reach_aux_free {u : V} (hu : IsNeutral M u) : Reach G M (.aux u) ∧ distA G M (.aux u) ≤ 1 := by
  obtain ⟨p, hp, hl⟩ := exists_pref_aux (G := G) u hu
  have := distA_le_length p hp
  rw [hl] at this
  exact ⟨lt_of_le_of_lt this (by decide), by exact_mod_cast this⟩
theorem cand_spec {u u' : ExtV V} (h : u' ∈ candParents G M u) :
    (extGraph G M).Adj u' u ∧ ∃ q : (extGraph G M).Walk .f u', AP q ∧
      ((q.length + 1 : ℕ) : ℕ∞) = distA G M u ∧ parityOf (q.length + 1) = alpha G M u ∧
      rho G M s(u', u) = parityOf q.length := by
  obtain ⟨q, hadj, hq, hpar, hlen⟩ := h
  rw [isAltPath_iff_AP, AP_concat_iff] at hq
  refine ⟨hadj, q, hq.1, ?_, ?_, hq.2.2⟩
  · rw [← hlen, Walk.length_concat]
  · rwa [Walk.length_concat] at hpar
theorem cand_rho {u u' : ExtV V} (h : u' ∈ candParents G M u) :
    rho G M s(u', u) = (alpha G M u).flip := by
  obtain ⟨-, q, -, -, hpar, hrho⟩ := cand_spec h
  rw [hrho, ← hpar, parityOf_succ, flip_flip]
theorem cand_lt {u u' : ExtV V} (h : u' ∈ candParents G M u) :
    distA G M u' < distA G M u := by
  obtain ⟨-, q, hq, hlen, -, -⟩ := cand_spec h
  refine lt_of_le_of_lt (distA_le_length q hq) ?_
  rw [← hlen]; exact_mod_cast Nat.lt_succ_self _
theorem cand_nonempty {v : ExtV V} (hv : Reach G M v) (hf : v ≠ .f) :
    ∃ w, w ∈ candParents G M v := by
  have h0 : dist G M (alpha G M v) v < ⊤ := by rw [dist_alpha]; exact hv
  obtain ⟨p, hp, hpar, hlen⟩ := dist_attain h0
  rw [dist_alpha] at hlen
  have hnil : ¬ p.Nil := fun hn => hf (Walk.Nil.eq hn).symm
  refine ⟨p.penultimate, p.dropLast, p.adj_penultimate hnil, ?_⟩
  rw [Walk.concat_dropLast]
  exact ⟨(isAltPath_iff_AP p).2 hp, hpar, hlen⟩
theorem cand_orig_free {u : V} (hu : IsNeutral M u) {w : ExtV V}
    (h : w ∈ candParents G M (.orig u)) : w = .aux u := by
  obtain ⟨hadj, q, -, hlen, -, -⟩ := cand_spec h
  have h2 := (reach_orig_free (G := G) hu).2
  rw [← hlen] at h2
  have hq : q.length + 1 ≤ 2 := by exact_mod_cast h2
  cases q with
  | nil => exact absurd hadj (f_not_adj_orig u)
  | cons h1 q' =>
    cases q' with
    | nil =>
      cases w with
      | f => exact absurd h1 ((extGraph G M).irrefl)
      | orig v => exact absurd h1 (f_not_adj_orig v)
      | aux v =>
        have : v = u ∧ IsNeutral M v := hadj
        rw [this.1]
    | cons h2 q'' => simp at hq
theorem cand_aux_free {u : V} (hu : IsNeutral M u) {w : ExtV V}
    (h : w ∈ candParents G M (.aux u)) : w = .f := by
  obtain ⟨-, q, -, hlen, -, -⟩ := cand_spec h
  have h2 := (reach_aux_free (G := G) hu).2
  rw [← hlen] at h2
  have hq : q.length + 1 ≤ 1 := by exact_mod_cast h2
  cases q with
  | nil => rfl
  | cons h1 q' => simp at hq
theorem parT_of_ne {par : ExtV V → ExtV V} {v : ExtV V} (hv : v ≠ .f) : parT par v = par v := by
  cases v with
  | f => exact absurd rfl hv
  | orig _ => rfl
  | aux _ => rfl
theorem iter_free {par : ExtV V → ExtV V} (hT : IsABT G M par) (u : V) (hu : IsNeutral M u) :
    ∀ n, (parT par)^[n] (.orig u) = .orig u ∨ (parT par)^[n] (.orig u) = .aux u ∨
      (parT par)^[n] (.orig u) = .f
  | 0 => Or.inl rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    rcases iter_free hT u hu n with h | h | h <;> rw [h]
    · right; left
      rw [parT_of_ne (by simp)]
      exact cand_orig_free hu (hT _ (by simp) (reach_orig_free hu).1)
    · right; right
      rw [parT_of_ne (by simp)]
      exact cand_aux_free hu (hT _ (by simp) (reach_aux_free hu).1)
    · right; right; rfl
theorem root_unique {par : ExtV V → ExtV V} (hT : IsABT G M par) {u u' : V} (hu : IsNeutral M u)
    (hu' : IsNeutral M u') {v : ExtV V}
    (h1 : InSubtree G M par (.orig u) v) (h2 : InSubtree G M par (.orig u') v) : u = u' := by
  obtain ⟨-, k, hk⟩ := h1
  obtain ⟨-, k', hk'⟩ := h2
  rcases le_total k k' with h | h
  · have : (parT par)^[k' - k] (.orig u) = .orig u' := by
      rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hk']
    rcases iter_free hT u hu (k' - k) with h3 | h3 | h3 <;> rw [h3] at this
    · exact (ExtV.orig.inj this)
    · cases this
    · cases this
  · have : (parT par)^[k - k'] (.orig u') = .orig u := by
      rw [← hk', ← Function.iterate_add_apply, Nat.sub_add_cancel h, hk]
    rcases iter_free hT u' hu' (k - k') with h3 | h3 | h3 <;> rw [h3] at this
    · exact (ExtV.orig.inj this).symm
    · cases this
    · cases this
theorem subtree_child {par : ExtV V → ExtV V} {t v : ExtV V} (hv : Reach G M v) (hf : v ≠ .f)
    (h : InSubtree G M par t (par v)) : InSubtree G M par t v := by
  obtain ⟨-, k, hk⟩ := h
  refine ⟨hv, k + 1, ?_⟩
  rw [Function.iterate_succ_apply, parT_of_ne hf, hk]
theorem exists_root {par : ExtV V → ExtV V} (hT : IsABT G M par) :
    ∀ (n : ℕ) (w : V), distA G M (.orig w) = n →
      ∃ u, IsNeutral M u ∧ InSubtree G M par (.orig u) (.orig w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    have hR : Reach G M (.orig w) := by unfold Reach; rw [hw]; exact ENat.natCast_lt_top n
    by_cases hn : IsNeutral M w
    · exact ⟨w, hn, hR, 0, rfl⟩
    have hc := hT (.orig w) (by simp) hR
    have hlt := cand_lt hc
    have hadj := (cand_spec hc).1
    generalize hp : par (.orig w) = p at hc hlt hadj
    cases p with
    | f => exact absurd hadj.symm (f_not_adj_orig (M := M) w)
    | aux v =>
      have : v = w ∧ IsNeutral M v := hadj
      exact absurd (this.1 ▸ this.2) hn
    | orig w' =>
      rw [hw] at hlt
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
      rw [← hm] at hlt
      obtain ⟨u, hu, -, k, hk⟩ := ih m (by exact_mod_cast hlt) w' hm.symm
      refine ⟨u, hu, hR, k + 1, ?_⟩
      rw [Function.iterate_succ_apply, parT_of_ne (by simp), hp, hk]
structure SAPData (G : SimpleGraph V) (M : G.Subgraph) (x : ℕ → V) (L : ℕ) : Prop where
  inj : ∀ i j, i ≤ L → j ≤ L → x i = x j → i = j
  adj : ∀ j, j < L → G.Adj (x j) (x (j + 1))
  mem : ∀ j, j < L → (s(x j, x (j + 1)) ∈ M.edgeSet ↔ j % 2 = 1)
  free0 : IsNeutral M (x 0)
  freeL : IsNeutral M (x L)
  pos : 0 < L
section SAP
variable {x : ℕ → V} {L : ℕ}
theorem SAPData.odd (D : SAPData G M x L) : L % 2 = 1 := by
  have h := D.mem (L - 1) (by have := D.pos; omega)
  rw [Nat.sub_add_cancel D.pos] at h
  have : s(x (L - 1), x L) ∉ M.edgeSet := fun hm => D.freeL _ hm (Sym2.mem_mk_right _ _)
  rw [h] at this
  have := D.pos
  omega
theorem SAPData.rho (D : SAPData G M x L) (j : ℕ) (hj : j < L) :
    rho G M s(.orig (x j), .orig (x (j + 1))) = parityOf j := by
  rw [rho_eq_parityOf_iff, orig_mem_extMatching]; exact D.mem j hj
theorem SAPData.rev (D : SAPData G M x L) : SAPData G M (fun j => x (L - j)) L where
  inj i j hi hj h := by
    have := D.inj _ _ (Nat.sub_le L i) (Nat.sub_le L j) h
    omega
  adj j hj := by
    have h := D.adj (L - (j + 1)) (by omega)
    have e : L - (j + 1) + 1 = L - j := by omega
    rw [e] at h
    exact h.symm
  mem j hj := by
    have h := D.mem (L - (j + 1)) (by omega)
    have e : L - (j + 1) + 1 = L - j := by omega
    rw [e, Sym2.eq_swap] at h
    rw [h]
    have := D.odd
    omega
  free0 := by simpa using D.freeL
  freeL := by simpa using D.free0
  pos := D.pos
theorem SAPData.prefix (D : SAPData G M x L) : ∀ k, k ≤ L →
    ∃ p : (extGraph G M).Walk .f (.orig (x k)), AP p ∧ p.length = k + 2 ∧
      ∀ w ∈ p.support, w = .f ∨ w = .aux (x 0) ∨ ∃ j, j ≤ k ∧ w = .orig (x j)
  | 0, _ => by
    obtain ⟨p, hp, hl, hs⟩ := exists_pref (G := G) (x 0) D.free0
    refine ⟨p, hp, hl, fun w hw => ?_⟩
    rcases hs w hw with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨0, le_refl _, h⟩)
  | k + 1, hk => by
    obtain ⟨p, hp, hl, hs⟩ := D.prefix k (by omega)
    have h := orig_adj (M := M) (D.adj k (by omega))
    refine ⟨p.concat h, (AP_concat_iff p h).2 ⟨hp, ?_, ?_⟩, by simp [hl], ?_⟩
    · intro hm
      rcases hs _ hm with h1 | h1 | ⟨j, hj, h1⟩
      · cases h1
      · cases h1
      · have := D.inj _ _ hk (by omega) (ExtV.orig.inj h1)
        omega
    · rw [D.rho k (by omega), hl, parityOf_eq_iff]; omega
    · intro w hw
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | hw
      · rcases hs w hw with h1 | h1 | ⟨j, hj, h1⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨j, by omega, h1⟩)
      · exact Or.inr (Or.inr ⟨k + 1, le_refl _, hw⟩)
theorem SAPData.dist_prefix (D : SAPData G M x L) (k : ℕ) (hk : k ≤ L) :
    dist G M (parityOf k) (.orig (x k)) ≤ ((k + 2 : ℕ) : ℕ∞) ∧
      distA G M (.orig (x k)) ≤ ((k + 2 : ℕ) : ℕ∞) := by
  obtain ⟨p, hp, hl, -⟩ := D.prefix k hk
  have h1 := dist_le p hp (θ := parityOf k) (by rw [hl, parityOf_eq_iff]; omega)
  rw [hl] at h1
  exact ⟨h1, (distA_le_dist _ _).trans h1⟩
theorem SAPData.reach (D : SAPData G M x L) (k : ℕ) (hk : k ≤ L) : Reach G M (.orig (x k)) :=
  lt_of_le_of_lt (D.dist_prefix k hk).2 (ENat.natCast_lt_top _)
theorem SAPData.dist_suffix (D : SAPData G M x L) (k : ℕ) (hk : k ≤ L) :
    dist G M (parityOf (L - k)) (.orig (x k)) ≤ ((L - k + 2 : ℕ) : ℕ∞) := by
  have h := (D.rev.dist_prefix (L - k) (Nat.sub_le _ _)).1
  have e : L - (L - k) = k := by omega
  simp only [e] at h
  exact h
theorem SAPData.vlevel_le (D : SAPData G M x L) (j : ℕ) (hj : j < L) :
    vlevelE G M s(.orig (x j), .orig (x (j + 1))) ≤ ((L + 4 : ℕ) : ℕ∞) := by
  rw [vlevelE_mk, D.rho j hj]
  have h1 := (D.dist_prefix j hj.le).1
  have h2 := D.dist_suffix (j + 1) hj
  have e : parityOf (L - (j + 1)) = parityOf j := by
    rw [parityOf_eq_iff]; have := D.odd; omega
  rw [e] at h2
  calc dist G M (parityOf j) (.orig (x j)) + dist G M (parityOf j) (.orig (x (j + 1))) + 1
      ≤ ((j + 2 : ℕ) : ℕ∞) + ((L - (j + 1) + 2 : ℕ) : ℕ∞) + 1 := by gcongr
    _ = ((L + 4 : ℕ) : ℕ∞) := by
      have : j + 2 + (L - (j + 1) + 2) + 1 = L + 4 := by omega
      exact_mod_cast this
end SAP
end ForgetAlt.DU
namespace ForgetAlt.DU
open BergeMatching.Core SimpleGraph
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph} {x : ℕ → V} {L : ℕ}
theorem SAPData.prefix' (D : SAPData G M x L) (k : ℕ) (hk : k ≤ L) (v : ExtV V)
    (hv : v = .orig (x k)) :
    ∃ p : (extGraph G M).Walk .f v, AP p ∧ p.length = k + 2 ∧
      ∀ w ∈ p.support, w = .f ∨ w = .aux (x 0) ∨ ∃ j, j ≤ k ∧ w = .orig (x j) := by
  subst hv; exact D.prefix k hk
theorem par_aux (k t dn a : ℕ) (h1 : dn % 2 = (k - 1) % 2) (h2 : a < k) (h3 : t + 1 ≤ k - a - 1) :
    (k - (t + 1)) % 2 = (dn + t) % 2 := by omega
theorem SAPData.caseA (D : SAPData G M x L) {a k : ℕ} (hak : a < k) (hkL : k < L)
    (hva : vlevelE G M s(.orig (x a), .orig (x (a + 1))) = ((L + 4 : ℕ) : ℕ∞))
    (hal : alpha G M (.orig (x k)) = parityOf (k - 1))
    (hmin : ∀ j, a + 1 ≤ j → j ≤ k → distA G M (.orig (x k)) ≤ distA G M (.orig (x j))) :
    ExtV.orig (x (k + 1)) ∈ candParents G M (.orig (x k)) ∧
      distA G M (.orig (x (k + 1))) < distA G M (.orig (x k)) := by
  have hL := D.odd
  obtain ⟨dn, hdn⟩ := ENat.ne_top_iff_exists.1 (D.reach k hkL.le).ne
  have h0 : dist G M (alpha G M (.orig (x k))) (.orig (x k)) < ⊤ := by
    rw [dist_alpha]; exact D.reach k hkL.le
  obtain ⟨W, hW, hWpar, hWlen⟩ := dist_attain h0
  rw [dist_alpha, ← hdn] at hWlen
  have hWl : W.length = dn := by exact_mod_cast hWlen
  have hdpar : dn % 2 = (k - 1) % 2 := by
    rw [← parityOf_eq_iff, ← hWl, hWpar, hal]
  have chain : ∀ t, t ≤ k - a - 1 → ∃ p : (extGraph G M).Walk .f (.orig (x (k - t))),
      AP p ∧ p.length = dn + t ∧
      ∀ w ∈ p.support, w ∈ W.support ∨ ∃ j, k - t ≤ j ∧ j ≤ k ∧ w = .orig (x j) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨W, hW, hWl, fun w hw => Or.inl hw⟩
    | succ t ih =>
      intro ht
      obtain ⟨p, hp, hl, hs⟩ := ih (by omega)
      have e : k - t = k - (t + 1) + 1 := by omega
      have hadj : (extGraph G M).Adj (.orig (x (k - t))) (.orig (x (k - (t + 1)))) := by
        have := D.adj (k - (t + 1)) (by omega)
        rw [← e] at this
        exact (orig_adj this).symm
      refine ⟨p.concat hadj, (AP_concat_iff p hadj).2 ⟨hp, ?_, ?_⟩,
        (by rw [Walk.length_concat, hl]; try omega), ?_⟩
      · intro hm
        rcases hs _ hm with h1 | ⟨j, hj1, hj2, h1⟩
        · have hne : (ExtV.orig (x (k - (t + 1))) : ExtV V) ≠ .orig (x k) := by
            intro h2; have := D.inj _ _ (by omega) (by omega) (ExtV.orig.inj h2); omega
          have h3 := distA_lt_of_mem W hW h1 hne
          rw [hWl, hdn] at h3
          have h4 := hmin (k - (t + 1)) (by omega) (by omega)
          exact absurd (lt_of_le_of_lt h4 h3) (lt_irrefl _)
        · have := D.inj _ _ (by omega) (by omega) (ExtV.orig.inj h1); omega
      · have hr := D.rho (k - (t + 1)) (by omega)
        rw [← e, Sym2.eq_swap] at hr
        rw [hr, hl, parityOf_eq_iff]
        exact par_aux k t dn a hdpar (by omega) ht
      · intro w hw
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | hw
        · rcases hs w hw with h1 | ⟨j, hj1, hj2, h1⟩
          · exact Or.inl h1
          · exact Or.inr ⟨j, by omega, hj2, h1⟩
        · exact Or.inr ⟨k - (t + 1), le_refl _, by omega, hw⟩
  obtain ⟨p, hp, hl, -⟩ := chain (k - a - 1) le_rfl
  have e1 : k - (k - a - 1) = a + 1 := by omega
  have hd1 : dist G M (parityOf a) (.orig (x (a + 1))) ≤ ((dn + (k - a - 1) : ℕ) : ℕ∞) := by
    have := dist_le p hp (θ := parityOf a) (by rw [hl, parityOf_eq_iff]; omega)
    rw [hl, e1] at this
    exact this
  have hd0 := (D.dist_prefix a (by omega)).1
  have hra := D.rho a (by omega)
  rw [vlevelE_mk, hra] at hva
  have hsum : ((L + 4 : ℕ) : ℕ∞) ≤ ((a + 2 + (dn + (k - a - 1)) + 1 : ℕ) : ℕ∞) := by
    rw [← hva]
    calc _ ≤ ((a + 2 : ℕ) : ℕ∞) + ((dn + (k - a - 1) : ℕ) : ℕ∞) + 1 := by gcongr
      _ = _ := by norm_cast
  have hsum' : L + 4 ≤ a + 2 + (dn + (k - a - 1)) + 1 := by exact_mod_cast hsum
  have hLk : L - k + 2 ≤ dn := by omega
  obtain ⟨p', hp', hl', hs'⟩ := D.rev.prefix' (L - (k + 1)) (by omega) (.orig (x (k + 1)))
    (by show _ = ExtV.orig (x (L - (L - (k + 1)))); rw [show L - (L - (k + 1)) = k + 1 by omega])
  have hadj : (extGraph G M).Adj (.orig (x (k + 1))) (.orig (x k)) :=
    (orig_adj (D.adj k hkL)).symm
  have hq : AP (p'.concat hadj) := by
    refine (AP_concat_iff p' hadj).2 ⟨hp', ?_, ?_⟩
    · intro hm
      rcases hs' _ hm with h1 | h1 | ⟨j, hj, h1⟩
      · cases h1
      · cases h1
      · have := D.inj _ _ hkL.le (by omega) (ExtV.orig.inj h1); omega
    · rw [Sym2.eq_swap, D.rho k hkL, hl', parityOf_eq_iff]; omega
  have hqlen : (p'.concat hadj).length = L - k + 2 := by
    rw [Walk.length_concat, hl']; try omega
  have hle : ((p'.concat hadj).length : ℕ∞) ≤ distA G M (.orig (x k)) := by
    rw [hqlen, ← hdn]; exact_mod_cast hLk
  have heq : ((p'.concat hadj).length : ℕ∞) = distA G M (.orig (x k)) :=
    le_antisymm hle (distA_le_length _ hq)
  refine ⟨⟨p', hadj, (isAltPath_iff_AP _).2 hq, parity_eq_alpha _ hq heq, heq⟩, ?_⟩
  calc distA G M (.orig (x (k + 1))) ≤ p'.length := distA_le_length p' hp'
    _ < distA G M (.orig (x k)) := by
      rw [hl', ← hdn]; exact_mod_cast (by omega : L - (k + 1) + 2 < dn)
theorem SAPData.claim (D : SAPData G M x L) {a b : ℕ} (hab : a < b) (hbL : b < L)
    (hva : vlevelE G M s(.orig (x a), .orig (x (a + 1))) = ((L + 4 : ℕ) : ℕ∞))
    (hvb : vlevelE G M s(.orig (x b), .orig (x (b + 1))) = ((L + 4 : ℕ) : ℕ∞)) :
    ExtV.orig (x a) ∈ candParents G M (.orig (x (a + 1))) ∨
      ExtV.orig (x (b + 1)) ∈ candParents G M (.orig (x b)) := by
  have hL := D.odd
  obtain ⟨k, hk, hkmin⟩ := (Finset.Icc (a + 1) b).exists_min_image
    (fun j => (distA G M (.orig (x j))).toNat) ⟨a + 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  rw [Finset.mem_Icc] at hk
  have hfin : ∀ j, j ≤ L → distA G M (.orig (x j)) ≠ ⊤ := fun j hj => (D.reach j hj).ne
  have hmin : ∀ j, a + 1 ≤ j → j ≤ b → distA G M (.orig (x k)) ≤ distA G M (.orig (x j)) := by
    intro j h1 h2
    have := hkmin j (Finset.mem_Icc.2 ⟨h1, h2⟩)
    rw [← ENat.natCast_toNat (hfin k (by omega)), ← ENat.natCast_toNat (hfin j (by omega))]
    exact_mod_cast this
  by_cases h : alpha G M (.orig (x k)) = parityOf (k - 1)
  · obtain ⟨hc, hlt⟩ := D.caseA (a := a) (k := k) (by omega) (by omega) hva h
      (fun j h1 h2 => hmin j h1 (by omega))
    by_cases hkb : k < b
    · exact absurd (lt_of_le_of_lt (hmin (k + 1) (by omega) (by omega)) hlt) (lt_irrefl _)
    · right; rwa [show b = k by omega]
  · have h' : alpha G M (.orig (x k)) = parityOf (L - k - 1) := by
      rw [parity_eq_or _ _ (Ne.symm h), ← parityOf_succ, parityOf_eq_iff]; omega
    have e5 : L - (L - k) = k := by omega
    have e6 : L - (L - k + 1) = k - 1 := by omega
    have := D.rev.caseA (a := L - 1 - b) (k := L - k) (by omega) (by omega)
      (by
        show vlevelE G M s(.orig (x (L - (L - 1 - b))), .orig (x (L - (L - 1 - b + 1)))) = _
        rw [show L - (L - 1 - b) = b + 1 by omega, show L - (L - 1 - b + 1) = b by omega,
          Sym2.eq_swap]
        exact hvb)
      (by show alpha G M (.orig (x (L - (L - k)))) = _; rw [e5]; exact h')
      (by
        intro j h1 h2
        show distA G M (.orig (x (L - (L - k)))) ≤ distA G M (.orig (x (L - j)))
        rw [e5]; exact hmin (L - j) (by omega) (by omega))
    beta_reduce at this
    rw [e5, e6] at this
    obtain ⟨hc, hlt⟩ := this
    by_cases hka : a + 1 < k
    · exact absurd (lt_of_le_of_lt (hmin (k - 1) (by omega) (by omega)) hlt) (lt_irrefl _)
    · left
      rw [show a = k - 1 by omega, show k - 1 + 1 = k by omega]
      exact hc
theorem SAPData.exists_ABT (D : SAPData G M x L) : ∃ par, IsABT G M par ∧
    ∀ j, j < L → InABD G M s(.orig (x j), .orig (x (j + 1))) →
      IsTreeEdge G M par s(.orig (x j), .orig (x (j + 1))) := by
  classical
  have hL := D.odd
  let adjX : ExtV V → ExtV V → Prop :=
    fun v w => ∃ j, j < L ∧ s(v, w) = s(.orig (x j), .orig (x (j + 1)))
  have uniq : ∀ v w w', adjX v w → adjX v w' → w ∈ candParents G M v →
      w' ∈ candParents G M v → w = w' := by
    rintro v w w' ⟨j, hj, hw⟩ ⟨j', hj', hw'⟩ hc hc'
    have r1 := cand_rho hc
    have r2 := cand_rho hc'
    rw [Sym2.eq_swap, hw, D.rho j hj] at r1
    rw [Sym2.eq_swap, hw', D.rho j' hj', ← r1, parityOf_eq_iff] at r2
    rw [Sym2.eq_iff] at hw hw'
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have := D.inj _ _ (by omega) (by omega) (ExtV.orig.inj (h1.symm.trans h3))
      subst this; rw [h2, h4]
    · have := D.inj _ _ (by omega) (by omega) (ExtV.orig.inj (h1.symm.trans h3)); omega
    · have := D.inj _ _ (by omega) (by omega) (ExtV.orig.inj (h1.symm.trans h3)); omega
    · have := D.inj _ _ (by omega) (by omega) (ExtV.orig.inj (h1.symm.trans h3))
      have : j = j' := by omega
      subst this; rw [h2, h4]
  have key : ∀ v, ∃ w, ((∃ w', adjX v w' ∧ w' ∈ candParents G M v) →
      adjX v w ∧ w ∈ candParents G M v) ∧
      ((∃ w', w' ∈ candParents G M v) → w ∈ candParents G M v) := by
    intro v
    by_cases h : ∃ w', adjX v w' ∧ w' ∈ candParents G M v
    · obtain ⟨w, hw⟩ := h; exact ⟨w, fun _ => hw, fun _ => hw.2⟩
    · by_cases h' : ∃ w', w' ∈ candParents G M v
      · obtain ⟨w, hw⟩ := h'; exact ⟨w, fun h2 => absurd h2 h, fun _ => hw⟩
      · exact ⟨v, fun h2 => absurd h2 h, fun h2 => absurd h2 h'⟩
  choose par hpar using key
  refine ⟨par, fun v hf hv => (hpar v).2 (cand_nonempty hv hf), ?_⟩
  rintro j hj ⟨u, u', ⟨hu, hc⟩, he⟩
  have hX : adjX u u' := ⟨j, hj, he.symm⟩
  obtain ⟨hX', hc'⟩ := (hpar u).1 ⟨u', hX, hc⟩
  have hpu := uniq u _ _ hX' hX hc' hc
  refine ⟨u, ?_, hu, by rw [hpu]; exact he⟩
  intro hf; subst hf
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, -⟩ | ⟨-, h1⟩ <;> cases h1
theorem altOff_getVert {W : Type} {H : SimpleGraph W} {S : Set (Sym2 W)} {u v : W}
    (p : H.Walk u v) (c : ℕ) (h : AltOff S c p) :
    ∀ j, j < p.length → (s(p.getVert j, p.getVert (j + 1)) ∈ S ↔ (c + j) % 2 = 1) := by
  induction p generalizing c with
  | nil => intro j hj; simp at hj
  | @cons a b w hab q ih =>
    intro j hj
    rw [altOff_cons] at h
    obtain ⟨h1, h2⟩ := h
    cases j with
    | zero =>
      rw [Walk.getVert_cons_succ, Walk.getVert_zero, Walk.getVert_zero]
      simpa using h1
    | succ j =>
      rw [Walk.getVert_cons_succ, Walk.getVert_cons_succ]
      rw [ih (c + 1) h2 j (by simp at hj; omega)]
      constructor <;> intro h <;> omega
theorem sapData_of {u₁ u₂ : V} (X : G.Walk u₁ u₂) (hX : IsShortestAugPath M X) :
    SAPData G M (fun j => X.getVert j) X.length ∧ 2 * ell M + 5 = X.length + 4 := by
  obtain ⟨⟨⟨hpath, halt⟩, hne, h1, h2⟩, hlen⟩ := hX
  have hhd : ∀ e ∈ X.edges.head?, e ∉ M.edgeSet := by
    intro e he
    cases X with
    | nil => simp at he
    | cons h q =>
      simp only [Walk.edges_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he; exact fun hm => h1 _ hm (Sym2.mem_mk_left _ _)
  have hA : AltOff M.edgeSet 0 X := ((isAlternatingWrt_iff_of_head X hhd).1 halt).2
  have D : SAPData G M (fun j => X.getVert j) X.length := {
    inj := fun i j hi hj h => by
      rw [Walk.getVert_eq_support_getElem X hi, Walk.getVert_eq_support_getElem X hj] at h
      exact (List.Nodup.getElem_inj_iff ((Walk.isPath_def _).1 hpath)).1 h
    adj := fun j hj => X.adj_getVert_succ hj
    mem := fun j hj => by have := altOff_getVert X 0 hA j hj; simpa using this
    free0 := by simpa using h1
    freeL := by simpa using h2
    pos := by
      rcases Nat.eq_zero_or_pos X.length with h | h
      · exact absurd (Walk.eq_of_length_eq_zero h) hne
      · exact h }
  refine ⟨D, ?_⟩
  have := D.odd
  unfold ell; rw [← hlen, ENat.toNat_natCast]; omega
theorem support_getElem?_iff {u v : V} (X : G.Walk u v) (i : ℕ) (y : V) :
    X.support[i]? = some y ↔ i ≤ X.length ∧ X.getVert i = y := by
  constructor
  · intro h
    by_cases hi : i ≤ X.length
    · rw [← Walk.getVert_eq_support_getElem? X hi] at h
      exact ⟨hi, Option.some.inj h⟩
    · rw [List.getElem?_eq_none (by rw [Walk.length_support]; omega)] at h; cases h
  · rintro ⟨hi, rfl⟩; exact (Walk.getVert_eq_support_getElem? X hi).symm
end ForgetAlt.DU
namespace ForgetAlt.DU.Post
open ForgetAlt
section
variable {W : Type} {adj : W → W → Prop}
theorem chain_transGen : ∀ (l : List W) (a b : W), l.IsChain adj → l.head? = some a →
    b ∈ l.tail → Relation.TransGen adj a b
  | [], _, _, _, h, _ => by simp at h
  | [_], _, _, _, _, hb => by simp at hb
  | c :: d :: l, a, b, hc, ha, hb => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.isChain_cons_cons] at hc
    simp only [List.tail_cons, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact Relation.TransGen.single hc.1
    · exact Relation.TransGen.head hc.1 (chain_transGen (d :: l) d b hc.2 rfl hb)
theorem head?_append_cons (A t : List W) (r : W) : (A ++ r :: t).head? = (A ++ [r]).head? := by
  cases A <;> simp
variable (hac : ∀ a, ¬ Relation.TransGen adj a a)
include hac
theorem exists_pathToSink (μ : W → ℕ) (hμ : ∀ a b, adj a b → μ b < μ a) :
    ∀ x, ∃ l, IsPathToSink adj x l := by
  classical
  intro x
  induction hx : μ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hs : IsSink adj x
    · exact ⟨[x], ⟨by simp, by simp, by simp⟩, rfl, x, rfl, hs⟩
    · simp only [IsSink, not_forall, not_not] at hs
      obtain ⟨y, hy⟩ := hs
      obtain ⟨l, ⟨hne, hnd, hch⟩, hhd, s, hl, hsink⟩ := ih (μ y) (hx ▸ hμ x y hy) y rfl
      cases l with
      | nil => exact absurd rfl hne
      | cons c t =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        refine ⟨x :: c :: t, ⟨by simp, ?_, ?_⟩, rfl, s, ?_, hsink⟩
        · refine List.nodup_cons.2 ⟨?_, hnd⟩
          intro hm
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact hac _ (Relation.TransGen.single hy)
          · exact hac _ (Relation.TransGen.head hy
              (chain_transGen (c :: t) c x hch rfl hm))
        · exact List.IsChain.cons_cons hy hch
        · rw [List.getLast?_cons_cons]; exact hl
variable [Finite W]
theorem sink_cl {u : W} (hu : IsSink adj u) : cl adj u = u := by
  have h := (Postdom.cl_spec adj hac u).1 [u] ⟨⟨by simp, by simp, by simp⟩, rfl, u, rfl, hu⟩
  simpa using h
theorem cls_along (r : W) (hr : cl adj r = r) : ∀ A : List W, (A ++ [r]).IsChain adj → r ∉ A →
    (∀ h ∈ (A ++ [r]).head?, cl adj h = r) → ∀ w ∈ A ++ [r], cl adj w = r
  | [], _, _, _, w, hw => by simp at hw; rw [hw]; exact hr
  | h :: A, hc, hnot, hhd, w, hw => by
    have hh : cl adj h = r := hhd h rfl
    have hne : h ≠ r := fun e => hnot (e ▸ List.mem_cons_self)
    simp only [List.mem_cons, not_or] at hnot
    have hnext : ∀ n ∈ (A ++ [r]).head?, cl adj n = r := by
      intro n hn
      have hadj : adj h n := by
        rw [List.cons_append, List.isChain_cons] at hc
        exact hc.1 n hn
      rw [Postdom.cl_succ adj hac h n hadj (by rw [hh]; exact Ne.symm hne), hh]
    rw [List.cons_append, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hh
    · rw [List.cons_append, List.isChain_cons] at hc
      exact cls_along r hr A hc.2 hnot.2 hnext w hw
theorem prefix_to_root (μ : W → ℕ) (hμ : ∀ a b, adj a b → μ b < μ a) (x : W) :
    ∃ A : List W, IsDPath adj (A ++ [cl adj x]) ∧ (A ++ [cl adj x]).head? = some x ∧
      cl adj x ∉ A ∧ ∀ w ∈ A ++ [cl adj x], cl adj w = cl adj x := by
  obtain ⟨S, hS⟩ := exists_pathToSink hac μ hμ x
  have hmem := (Postdom.cl_spec adj hac x).1 S hS
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hmem
  obtain ⟨⟨-, hnd, hch⟩, hhd, -⟩ := hS
  have hnA : cl adj x ∉ A := by
    intro h
    rw [List.nodup_append] at hnd
    exact hnd.2.2 _ h _ List.mem_cons_self rfl
  rw [List.isChain_append] at hch
  have hch' : (A ++ [cl adj x]).IsChain adj :=
    List.isChain_append.2 ⟨hch.1, List.isChain_singleton _, fun a ha b hb => hch.2.2 a ha b
      (by simpa using hb)⟩
  have hhd' : (A ++ [cl adj x]).head? = some x := by rw [← head?_append_cons A B]; exact hhd
  refine ⟨A, ⟨by simp, ?_, hch'⟩, hhd', hnA, ?_⟩
  · have : (A ++ [cl adj x]).Sublist (A ++ cl adj x :: B) :=
      List.Sublist.append_left (by simp) A
    exact hnd.sublist this
  · refine cls_along hac (cl adj x) (Postdom.cl_cl adj hac x) A hch' hnA ?_
    intro h hh; rw [hhd'] at hh; cases hh; rfl
theorem no_return (μ : W → ℕ) (hμ : ∀ a b, adj a b → μ b < μ a) {r : W} {t : List W}
    (hp : IsDPath adj (r :: t)) (hr : cl adj r = r) {w : W} (hw : w ∈ t) : cl adj w ≠ r := by
  intro hcl
  obtain ⟨S, hS⟩ := exists_pathToSink hac μ hμ w
  have hmem := (Postdom.cl_spec adj hac w).1 S hS
  rw [hcl] at hmem
  have hrw : r ≠ w := fun e => (List.nodup_cons.1 hp.2.1).1 (e ▸ hw)
  obtain ⟨⟨hne, -, hch⟩, hhd, -⟩ := hS
  cases S with
  | nil => exact hne rfl
  | cons c S' =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rcases List.mem_cons.1 hmem with e | hm
    · exact hrw e
    have h1 := chain_transGen (c :: S') c r hch rfl hm
    have h2 := chain_transGen (r :: t) r c hp.2.2 rfl hw
    exact hac _ (h2.trans h1)
theorem left_struct (y : ℕ → W) (n : ℕ)
    (hinj : ∀ i j, i ≤ n → j ≤ n → y i = y j → i = j)
    (hH : ∀ j, j < n → cl adj (y j) ≠ cl adj (y (j + 1)) → adj (y (j + 1)) (y j))
    (h0 : cl adj (y 0) = y 0) :
    ∀ k, k ≤ n → ∃ a, a ≤ k ∧ cl adj (y k) = y a ∧
      ∀ m, a ≤ m → m ≤ k → cl adj (y m) = y a := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, le_rfl, h0, fun m h1 h2 => by rw [show m = 0 by omega]; exact h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨a, ha, hka, hall⟩ := ih (by omega)
    by_cases hc : cl adj (y (k + 1)) = cl adj (y k)
    · refine ⟨a, by omega, by rw [hc, hka], fun m h1 h2 => ?_⟩
      rcases Nat.lt_or_ge m (k + 1) with h | h
      · exact hall m h1 (by omega)
      · rw [show m = k + 1 by omega, hc, hka]
    · have hadj := hH k (by omega) (Ne.symm hc)
      have hroot : cl adj (y (k + 1)) = y (k + 1) := by
        by_contra h
        exact hc (Postdom.cl_succ adj hac _ _ hadj h).symm
      exact ⟨k + 1, le_rfl, hroot, fun m h1 h2 => by rw [show m = k + 1 by omega]; exact hroot⟩
theorem left_convex (y : ℕ → W) (n : ℕ)
    (hinj : ∀ i j, i ≤ n → j ≤ n → y i = y j → i = j)
    (hH : ∀ j, j < n → cl adj (y j) ≠ cl adj (y (j + 1)) → adj (y (j + 1)) (y j))
    (h0 : cl adj (y 0) = y 0) {k k' : ℕ} (hkk : k ≤ k') (hk' : k' ≤ n)
    (heq : cl adj (y k) = cl adj (y k')) : ∀ m, k ≤ m → m ≤ k' → cl adj (y m) = cl adj (y k) := by
  obtain ⟨a, ha, hka, -⟩ := left_struct hac y n hinj hH h0 k (by omega)
  obtain ⟨a', ha', hka', hall'⟩ := left_struct hac y n hinj hH h0 k' hk'
  have : a = a' := hinj a a' (by omega) (by omega) (by rw [← hka, ← hka', heq])
  subst this
  intro m h1 h2
  rw [hall' m (by omega) h2, hka]
theorem left_path (μ : W → ℕ) (hμ : ∀ a b, adj a b → μ b < μ a) (y : ℕ → W) (n : ℕ)
    (hinj : ∀ i j, i ≤ n → j ≤ n → y i = y j → i = j)
    (hH : ∀ j, j < n → cl adj (y j) ≠ cl adj (y (j + 1)) → adj (y (j + 1)) (y j))
    (h0 : cl adj (y 0) = y 0) :
    ∀ k, k ≤ n → ∃ Y : List W, IsDPath adj Y ∧ Y.head? = some (y k) ∧ Y.getLast? = some (y 0) ∧
      ∀ w ∈ Y, ∃ m, m ≤ k ∧ cl adj w = cl adj (y m) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    cases k with
    | zero => exact ⟨[y 0], ⟨by simp, by simp, by simp⟩, rfl, rfl,
        fun w hw => ⟨0, le_rfl, by simp at hw; rw [hw]⟩⟩
    | succ k =>
      by_cases hc : cl adj (y (k + 1)) = cl adj (y k)
      · obtain ⟨a, ha, hka, -⟩ := left_struct hac y n hinj hH h0 k (by omega)
        obtain ⟨Ya, hYa, hhd, hlast, hcls⟩ := ih a (by omega) (by omega)
        obtain ⟨A, hA, hAhd, hnA, hAcl⟩ := prefix_to_root hac μ hμ (y (k + 1))
        have hr : cl adj (y (k + 1)) = y a := by rw [hc, hka]
        rw [hr] at hA hAhd hnA hAcl
        cases Ya with
        | nil => simp at hhd
        | cons c t =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          rw [← hhd] at hA hAhd hnA hAcl
          have hroot : cl adj c = c := by rw [hhd, ← hka, Postdom.cl_cl adj hac]
          refine ⟨A ++ c :: t, ⟨by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨(List.nodup_append.1 hA.2.1).1, hYa.2.1, ?_⟩
            intro w hw w' hw' e
            subst e
            rcases List.mem_cons.1 hw' with e | hwt
            · exact hnA (e ▸ hw)
            · exact no_return hac μ hμ hYa hroot hwt (hAcl w (List.mem_append_left _ hw))
          · have h1 := List.isChain_append.1 hA.2.2
            exact List.isChain_append.2 ⟨h1.1, hYa.2.2, fun a1 ha1 b hb => h1.2.2 a1 ha1 b
              (by simpa using hb)⟩
          · rw [head?_append_cons]; exact hAhd
          · rw [List.getLast?_append_of_ne_nil _ (by simp)]; exact hlast
          · intro w hw
            rcases List.mem_append.1 hw with hw | hw
            · exact ⟨k + 1, le_rfl, by rw [hAcl w (List.mem_append_left _ hw), hr, hhd]⟩
            · obtain ⟨m, hm, hm'⟩ := hcls w hw
              exact ⟨m, by omega, hm'⟩
      · have hadj := hH k (by omega) (Ne.symm hc)
        obtain ⟨Yk, hYk, hhd, hlast, hcls⟩ := ih k (by omega) (by omega)
        refine ⟨y (k + 1) :: Yk, ⟨by simp, List.nodup_cons.2 ⟨?_, hYk.2.1⟩, ?_⟩, rfl, ?_, ?_⟩
        · intro hm
          obtain ⟨m, hm1, hm2⟩ := hcls _ hm
          have := left_convex hac y n hinj hH h0 (k := m) (k' := k + 1) (by omega) hk hm2.symm
            k hm1 (by omega)
          exact hc (by rw [this, hm2])
        · rw [List.isChain_cons]
          refine ⟨fun b hb => ?_, hYk.2.2⟩
          rw [hhd] at hb; cases hb; exact hadj
        · cases Yk with
          | nil => simp at hhd
          | cons c t => rw [List.getLast?_cons_cons]; exact hlast
        · intro w hw
          rcases List.mem_cons.1 hw with rfl | hw
          · exact ⟨k + 1, le_rfl, rfl⟩
          · obtain ⟨m, hm, hm'⟩ := hcls w hw
            exact ⟨m, by omega, hm'⟩
end
end ForgetAlt.DU.Post
namespace ForgetAlt.DU
open BergeMatching.Core SimpleGraph
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
theorem h0_lt {a b : V} (h : h0Adj G M a b) : distA G M (.orig b) < distA G M (.orig a) :=
  cand_lt h.2
theorem h0_acyclic : ∀ a, ¬ Relation.TransGen (h0Adj G M) a a := by
  have key : ∀ a b, Relation.TransGen (h0Adj G M) a b →
      distA G M (.orig b) < distA G M (.orig a) := by
    intro a b h
    induction h with
    | single h => exact h0_lt h
    | tail _ h ih => exact (h0_lt h).trans ih
  intro a h; exact lt_irrefl _ (key a a h)
theorem h0_mu : ∀ a b, h0Adj G M a b →
    (distA G M (.orig b)).toNat < (distA G M (.orig a)).toNat := by
  intro a b h
  have h1 := h0_lt h
  have ha : distA G M (.orig a) ≠ ⊤ := h.1.ne
  have hb : distA G M (.orig b) ≠ ⊤ := (lt_top_of_lt h1).ne
  rw [← ENat.natCast_toNat ha, ← ENat.natCast_toNat hb] at h1
  exact_mod_cast h1
theorem free_sink {u : V} (hu : IsNeutral M u) : IsSink (h0Adj G M) u := by
  intro b h
  have := cand_orig_free hu h.2
  cases this
end ForgetAlt.DU
open ForgetAlt BergeMatching.Core
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    {u₁ u₂ : V} (P : G.Walk u₁ u₂) (hP : IsShortestAugPath M P) :
    (∃ (i : ℕ) (y z : V), P.support[i]? = some y ∧ P.support[i + 1]? = some z ∧
      InEstar G M y z ∧
      (∀ (j : ℕ) (w w' : V), j ≠ i → P.support[j]? = some w → P.support[j + 1]? = some w' →
        ¬ InEstar G M w w') ∧
      ∃ Y Z : List V, IsDoublePathABD G M (InEstar G M) (Y, Z, y, z) ∧
        Y.getLast? = some u₁ ∧ Z.getLast? = some u₂ ∧
        ∀ w ∈ Y ++ Z, ∃ w' ∈ P.support, cl (h0Adj G M) w = cl (h0Adj G M) w') ∧
    (∀ r : V, (∃ w ∈ P.support, cl (h0Adj G M) w = r) →
      r ∈ P.support ∧ ∃ i j : ℕ, ∀ k : ℕ,
        (∃ w, P.support[k]? = some w ∧ cl (h0Adj G M) w = r) ↔ (i ≤ k ∧ k ≤ j)) := by
  classical
  obtain ⟨D, hell⟩ := DU.sapData_of P hP
  have hA : HasAugPath M := ⟨u₁, u₂, P, hP.1⟩
  obtain ⟨i, y, z, hy, hz, -, -, hstar, hrest⟩ := lemma_3_15 G M hM P hP
  obtain ⟨hiL', rfl⟩ := (DU.support_getElem?_iff P _ _).1 hy
  obtain ⟨hiL, rfl⟩ := (DU.support_getElem?_iff P _ _).1 hz
  have supp : ∀ k, k ≤ P.length → P.support[k]? = some (P.getVert k) :=
    fun k hk => (DU.support_getElem?_iff P _ _).2 ⟨hk, rfl⟩
  have hac := DU.h0_acyclic (G := G) (M := M)
  have hμ := DU.h0_mu (G := G) (M := M)
  have hcross : ∀ j, j < P.length →
      cl (h0Adj G M) (P.getVert j) ≠ cl (h0Adj G M) (P.getVert (j + 1)) →
      vlevelE G M s(.orig (P.getVert j), .orig (P.getVert (j + 1))) =
        ((2 * ell M + 5 : ℕ) : ℕ∞) := by
    intro j hj hc
    refine le_antisymm (by rw [hell]; exact D.vlevel_le j hj) ?_
    exact lemma_3_13 G M hM hA _ _ (D.adj j hj) (D.reach j hj.le) (D.reach (j + 1) hj) hc
  have hfree0 : cl (h0Adj G M) (P.getVert 0) = P.getVert 0 :=
    DU.Post.sink_cl hac (DU.free_sink D.free0)
  have hfreeL : cl (h0Adj G M) (P.getVert (P.length - 0)) = P.getVert (P.length - 0) :=
    DU.Post.sink_cl hac (DU.free_sink D.rev.free0)
  have hleft : ∀ j, j < i → cl (h0Adj G M) (P.getVert j) ≠ cl (h0Adj G M) (P.getVert (j + 1)) →
      h0Adj G M (P.getVert (j + 1)) (P.getVert j) := by
    intro j hj hc
    have := (hrest j _ _ (by omega) (supp j (by omega)) (supp (j + 1) (by omega))
      (hcross j (by omega) hc)).2.1 hj
    exact ⟨D.reach (j + 1) (by omega), this⟩
  have hright : ∀ j, j < P.length - 1 - i →
      cl (h0Adj G M) (P.getVert (P.length - j)) ≠ cl (h0Adj G M) (P.getVert (P.length - (j + 1))) →
      h0Adj G M (P.getVert (P.length - (j + 1))) (P.getVert (P.length - j)) := by
    intro j hj hc
    have e : P.length - (j + 1) + 1 = P.length - j := by omega
    have := (hrest (P.length - (j + 1)) _ _ (by omega) (supp _ (by omega)) (supp _ (by omega))
      (hcross _ (by omega) (by rw [e]; exact Ne.symm hc))).2.2 (by omega)
    rw [e] at this
    exact ⟨D.reach _ (by omega), this⟩
  have hinjL : ∀ a b, a ≤ i → b ≤ i → P.getVert a = P.getVert b → a = b :=
    fun a b ha hb h => D.inj a b (by omega) (by omega) h
  have hinjR : ∀ a b, a ≤ P.length - 1 - i → b ≤ P.length - 1 - i →
      P.getVert (P.length - a) = P.getVert (P.length - b) → a = b :=
    fun a b ha hb h => D.rev.inj a b (by omega) (by omega) h
  have LS := DU.Post.left_struct hac (fun j => P.getVert j) i hinjL hleft hfree0
  have RS := DU.Post.left_struct hac (fun j => P.getVert (P.length - j)) (P.length - 1 - i)
    hinjR hright hfreeL
  have hsep : ∀ m m', m ≤ i → i < m' → m' ≤ P.length →
      cl (h0Adj G M) (P.getVert m) ≠ cl (h0Adj G M) (P.getVert m') := by
    intro m m' hm hm' hm'L h
    obtain ⟨a, ha, hma, -⟩ := LS m hm
    obtain ⟨b, hb, hmb, -⟩ := RS (P.length - m') (by omega)
    simp only [show P.length - (P.length - m') = m' by omega] at hmb
    rw [hma, hmb] at h
    have := D.inj a (P.length - b) (by omega) (by omega) h
    omega
  have hconv : ∀ k m k', k ≤ m → m ≤ k' → k' ≤ P.length →
      cl (h0Adj G M) (P.getVert k) = cl (h0Adj G M) (P.getVert k') →
      cl (h0Adj G M) (P.getVert m) = cl (h0Adj G M) (P.getVert k) := by
    intro k m k' h1 h2 h3 heq
    by_cases hk' : k' ≤ i
    · exact DU.Post.left_convex hac (fun j => P.getVert j) i hinjL hleft hfree0
        (le_trans h1 h2) hk' heq m h1 h2
    by_cases hk : i < k
    · have := DU.Post.left_convex hac (fun j => P.getVert (P.length - j)) (P.length - 1 - i)
        hinjR hright hfreeL (k := P.length - k') (k' := P.length - k) (by omega) (by omega)
        (by
          simp only [show P.length - (P.length - k') = k' by omega,
            show P.length - (P.length - k) = k by omega]
          exact heq.symm) (P.length - m) (by omega) (by omega)
      simp only [show P.length - (P.length - m) = m by omega,
        show P.length - (P.length - k') = k' by omega] at this
      rw [this, heq]
    · exact absurd heq (hsep k k' (by omega) (by omega) h3)
  have hpos : ∀ k, k ≤ P.length → ∃ c, cl (h0Adj G M) (P.getVert k) = P.getVert c := by
    intro k hk
    by_cases hki : k ≤ i
    · obtain ⟨a, -, ha, -⟩ := LS k hki
      exact ⟨a, ha⟩
    · obtain ⟨b, -, hb, -⟩ := RS (P.length - k) (by omega)
      simp only [show P.length - (P.length - k) = k by omega] at hb
      exact ⟨P.length - b, hb⟩
  refine ⟨⟨i, P.getVert i, P.getVert (i + 1), supp i (by omega), supp (i + 1) hiL, hstar,
    fun j w w' hji hw hw' hst => (hrest j w w' hji hw hw' hst.2.1).1 hst.1, ?_⟩, ?_⟩
  · obtain ⟨Y, hY, hYhd, hYlast, hYcls⟩ :=
      DU.Post.left_path hac _ hμ (fun j => P.getVert j) i hinjL hleft hfree0 i le_rfl
    obtain ⟨Z, hZ, hZhd, hZlast, hZcls⟩ :=
      DU.Post.left_path hac _ hμ (fun j => P.getVert (P.length - j)) (P.length - 1 - i)
        hinjR hright hfreeL (P.length - 1 - i) le_rfl
    simp only [show P.length - (P.length - 1 - i) = i + 1 by omega] at hZhd
    simp only [SimpleGraph.Walk.getVert_zero] at hYlast
    simp only [Nat.sub_zero, SimpleGraph.Walk.getVert_length] at hZlast
    refine ⟨Y, Z, ⟨hstar, ⟨hY, hYhd, u₁, hYlast, hP.1.2.2.1⟩, ⟨hZ, hZhd, u₂, hZlast, hP.1.2.2.2⟩,
      ?_⟩, hYlast, hZlast, ?_⟩
    · intro w hwY hwZ
      obtain ⟨m, hm, hmc⟩ := hYcls w hwY
      obtain ⟨m', hm', hmc'⟩ := hZcls w hwZ
      exact hsep m (P.length - m') hm (by omega) (by omega) (hmc.symm.trans hmc')
    · intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨m, -, hmc⟩ := hYcls w hw
        exact ⟨_, P.getVert_mem_support m, hmc⟩
      · obtain ⟨m, -, hmc⟩ := hZcls w hw
        exact ⟨_, P.getVert_mem_support _, hmc⟩
  · rintro r ⟨w, hw, rfl⟩
    obtain ⟨k0, rfl, hk0L⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hw
    obtain ⟨c, hc⟩ := hpos k0 hk0L
    refine ⟨by rw [hc]; exact P.getVert_mem_support c, ?_⟩
    have hex : ∃ k, k ≤ P.length ∧
        cl (h0Adj G M) (P.getVert k) = cl (h0Adj G M) (P.getVert k0) := ⟨k0, hk0L, rfl⟩
    refine ⟨Nat.find hex, Nat.findGreatest (fun k => cl (h0Adj G M) (P.getVert k) =
      cl (h0Adj G M) (P.getVert k0)) P.length, fun k => ⟨?_, ?_⟩⟩
    · rintro ⟨w, hw, hcl⟩
      obtain ⟨hk, rfl⟩ := (DU.support_getElem?_iff P _ _).1 hw
      exact ⟨Nat.find_min' hex ⟨hk, hcl⟩, Nat.le_findGreatest hk hcl⟩
    · rintro ⟨h1, h2⟩
      have hlo := Nat.find_spec hex
      have hhi : cl (h0Adj G M) (P.getVert (Nat.findGreatest (fun k => cl (h0Adj G M)
          (P.getVert k) = cl (h0Adj G M) (P.getVert k0)) P.length)) =
          cl (h0Adj G M) (P.getVert k0) :=
        Nat.findGreatest_spec (P := fun k => cl (h0Adj G M) (P.getVert k) =
          cl (h0Adj G M) (P.getVert k0)) hk0L rfl
      have hhiL := Nat.findGreatest_le (P := fun k => cl (h0Adj G M) (P.getVert k) =
          cl (h0Adj G M) (P.getVert k0)) P.length
      refine ⟨P.getVert k, supp k (by omega), ?_⟩
      rw [hconv _ k _ h1 h2 hhiL (hlo.2.trans hhi.symm), hlo.2]
