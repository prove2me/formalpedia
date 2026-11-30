-- Prove2me | solution 1 for ForgetAlt.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:25:22.058656+00:00
-- url     : https://prove2.me/submissions/125e4173-9654-4eab-b21e-4f94cdec8529

import Mathlib
import Definitions.hex_d9.hex_47.Def_ForgetAlt_ABT
namespace ForgetAlt.IKYA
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
theorem hlevelE_mk (y z : ExtV V) :
    hlevelE G M s(y, z) = max (dist G M (rho G M s(y, z)) y) (dist G M (rho G M s(y, z)) z) := rfl
theorem level_of_ne_top {e : Sym2 (ExtV V)} (h : vlevelE G M e ≠ ⊤) :
    level G M e = ((toLex ((vlevelE G M e).toNat, (hlevelE G M e).toNat) : ℕ ×ₗ ℕ) :
      WithTop (ℕ ×ₗ ℕ)) := by
  unfold level; rw [if_neg h]
theorem level_of_top {e : Sym2 (ExtV V)} (h : vlevelE G M e = ⊤) : level G M e = ⊤ := by
  unfold level; rw [if_pos h]
theorem hlevelE_ne_top {e : Sym2 (ExtV V)} (h : vlevelE G M e ≠ ⊤) : hlevelE G M e ≠ ⊤ := by
  induction e using Sym2.ind with
  | _ y z =>
    rw [vlevelE_mk] at h; rw [hlevelE_mk]
    have h1 : dist G M (rho G M s(y, z)) y ≠ ⊤ := fun h' => h (by simp [h'])
    have h2 : dist G M (rho G M s(y, z)) z ≠ ⊤ := fun h' => h (by simp [h'])
    exact max_ne_top h1 h2
theorem vlevelE_le_of_level_le {a b : Sym2 (ExtV V)} (h : level G M a ≤ level G M b) :
    vlevelE G M a ≤ vlevelE G M b := by
  by_cases hb : vlevelE G M b = ⊤
  · rw [hb]; exact le_top
  by_cases ha : vlevelE G M a = ⊤
  · rw [level_of_top ha, level_of_ne_top hb] at h
    exact absurd h (by simp)
  rw [level_of_ne_top ha, level_of_ne_top hb, WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex] at h
  have : (vlevelE G M a).toNat ≤ (vlevelE G M b).toNat := by
    rcases h with h | ⟨h, -⟩ <;> omega
  rwa [← ENat.natCast_toNat ha, ← ENat.natCast_toNat hb, Nat.cast_le]
theorem level_lt_of_vlevelE_lt {a b : Sym2 (ExtV V)} (h : vlevelE G M a < vlevelE G M b) :
    level G M a < level G M b := by
  have ha : vlevelE G M a ≠ ⊤ := ne_top_of_lt h
  by_cases hb : vlevelE G M b = ⊤
  · rw [level_of_top hb, level_of_ne_top ha]; exact WithTop.coe_lt_top _
  rw [level_of_ne_top ha, level_of_ne_top hb, WithTop.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
  left
  rw [← ENat.natCast_toNat ha, ← ENat.natCast_toNat hb, Nat.cast_lt] at h
  exact h
theorem level_lt_of_eq_hlevel_lt {a b : Sym2 (ExtV V)} (hv : vlevelE G M a = vlevelE G M b)
    (hb : vlevelE G M b ≠ ⊤) (hh : hlevelE G M a < hlevelE G M b) :
    level G M a < level G M b := by
  have ha : vlevelE G M a ≠ ⊤ := hv ▸ hb
  rw [level_of_ne_top ha, level_of_ne_top hb, WithTop.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
  right
  refine ⟨by rw [hv], ?_⟩
  have h1 := hlevelE_ne_top ha
  have h2 := hlevelE_ne_top hb
  rw [← ENat.natCast_toNat h1, ← ENat.natCast_toNat h2, Nat.cast_lt] at hh
  exact hh
end ForgetAlt.IKYA
namespace ForgetAlt.IKYA
open BergeMatching.Core SimpleGraph
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
theorem lt_top_of_add_one_lt {a b : ℕ∞} (h : a + 1 = b) (hb : b < ⊤) : a < ⊤ := by
  rw [← h] at hb
  exact lt_of_le_of_lt le_self_add hb
theorem concat_or_short {u' u : ExtV V} (q : (extGraph G M).Walk .f u') (hq : AP q)
    (h : (extGraph G M).Adj u' u) (hr : rho G M s(u', u) = parityOf q.length) :
    distA G M u < q.length ∨ AP (q.concat h) := by
  by_cases hu : u ∈ q.support
  · left; exact distA_lt_of_mem q hq hu (h.ne).symm
  · right; exact (AP_concat_iff q h).2 ⟨hq, hu, hr⟩
theorem mem_candParents_iff {u u' : ExtV V} :
    u' ∈ candParents G M u ↔ ∃ (q : (extGraph G M).Walk .f u') (h : (extGraph G M).Adj u' u),
      AP (q.concat h) ∧ parityOf (q.length + 1) = alpha G M u ∧
        ((q.length + 1 : ℕ) : ℕ∞) = distA G M u := by
  unfold candParents
  simp only [Set.mem_ofPred_eq, isAltPath_iff_AP, Walk.length_concat]
theorem parityOf_eq_flip_iff (k : ℕ) (θ : Parity) : parityOf (k + 1) = θ ↔ parityOf k = θ.flip := by
  rw [parityOf_succ]; cases parityOf k <;> cases θ <;> simp [Parity.flip]
theorem candParents_dist_lt {u u' : ExtV V} (hu' : u' ∈ candParents G M u) :
    distA G M u' < distA G M u := by
  obtain ⟨q, h, hap, -, hl⟩ := mem_candParents_iff.1 hu'
  rw [← hl]
  have hq : AP q := ((AP_concat_iff q h).1 hap).1
  exact (distA_le_length q hq).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
theorem candParents_iff {u u' : ExtV V} (hu : Reach G M u) (h : (extGraph G M).Adj u' u) :
    u' ∈ candParents G M u ↔
      rho G M s(u', u) = (alpha G M u).flip ∧ dist G M (alpha G M u).flip u' + 1 = distA G M u := by
  constructor
  · intro hc
    obtain ⟨q, h', hap, hpar, hl⟩ := mem_candParents_iff.1 hc
    obtain ⟨hq, -, hr⟩ := (AP_concat_iff q h').1 hap
    have hpq : parityOf q.length = (alpha G M u).flip := (parityOf_eq_flip_iff _ _).1 hpar
    refine ⟨hr.trans hpq, ?_⟩
    have hle := dist_le q hq hpq
    apply le_antisymm
    · rw [← hl]; push_cast; exact add_le_add_left hle 1
    · by_contra hlt
      push Not at hlt
      have hfin : dist G M (alpha G M u).flip u' < ⊤ := by
        refine lt_of_le_of_lt (le_self_add) (lt_of_lt_of_le hlt ?_)
        rw [← hl]; exact le_top
      obtain ⟨q', hq', hpar', hl'⟩ := dist_attain hfin
      rw [← hl'] at hlt
      rcases concat_or_short q' hq' h (by rw [hpar', hr, hpq]) with hs | hs
      · have : distA G M u < (q'.length : ℕ∞) + 1 := lt_of_lt_of_le hs le_self_add
        exact absurd (lt_trans hlt this) (lt_irrefl _)
      · have := distA_le_length _ hs
        rw [Walk.length_concat] at this
        push_cast at this
        exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)
  · rintro ⟨hr, hd⟩
    have hfin : dist G M (alpha G M u).flip u' < ⊤ := lt_top_of_add_one_lt hd hu
    obtain ⟨q, hq, hpar, hl⟩ := dist_attain hfin
    rw [← hl] at hd
    rcases concat_or_short q hq h (by rw [hpar, hr]) with hs | hs
    · have : distA G M u < (q.length : ℕ∞) + 1 := lt_of_lt_of_le hs le_self_add
      rw [hd] at this; exact absurd this (lt_irrefl _)
    · refine mem_candParents_iff.2 ⟨q, h, hs, ?_, by push_cast; exact hd⟩
      rw [parityOf_eq_flip_iff, hpar]
theorem distA_le_dist_rho_add_one {u u' : ExtV V} (h : (extGraph G M).Adj u' u) :
    distA G M u ≤ dist G M (rho G M s(u', u)) u' + 1 := by
  by_cases hfin : dist G M (rho G M s(u', u)) u' < ⊤
  · obtain ⟨q, hq, hpar, hl⟩ := dist_attain hfin
    rw [← hl]
    rcases concat_or_short q hq h hpar.symm with hs | hs
    · exact hs.le.trans le_self_add
    · have := distA_le_length _ hs
      rw [Walk.length_concat] at this; push_cast at this; exact this
  · rw [not_lt_top_iff.1 hfin]; simp
theorem distA_lt_dist_rho_add_one {u u' : ExtV V} (hu : Reach G M u)
    (h : (extGraph G M).Adj u' u) (he : s(u', u) ∉ EplusH G M u) :
    distA G M u < dist G M (rho G M s(u', u)) u' + 1 := by
  refine lt_of_le_of_ne (distA_le_dist_rho_add_one h) (fun heq => he ?_)
  have hfin : dist G M (rho G M s(u', u)) u' < ⊤ := lt_top_of_add_one_lt heq.symm hu
  obtain ⟨q, hq, hpar, hl⟩ := dist_attain hfin
  rw [← hl] at heq
  rcases concat_or_short q hq h hpar.symm with hs | hs
  · have : distA G M u < (q.length : ℕ∞) + 1 := lt_of_lt_of_le hs le_self_add
    rw [heq] at this; exact absurd this (lt_irrefl _)
  · have hlen : ((q.concat h).length : ℕ∞) = distA G M u := by
      rw [Walk.length_concat, heq]; push_cast; rfl
    refine ⟨u', ⟨hu, ?_⟩, Sym2.eq_swap⟩
    exact mem_candParents_iff.2 ⟨q, h, hs, by
      rw [← Walk.length_concat q h]; exact parity_eq_alpha _ hs hlen, by
      rw [← hlen, Walk.length_concat]⟩
theorem lemma_3_3_aux (u : ExtV V) (hu : Reach G M u) :
    (∀ u' ∈ candParents G M u, distA G M u' < distA G M u) ∧
    (∀ u', (extGraph G M).Adj u' u →
      (u' ∈ candParents G M u ↔
        rho G M s(u', u) = (alpha G M u).flip ∧ dist G M (alpha G M u).flip u' + 1 = distA G M u)) ∧
    (∀ u', (extGraph G M).Adj u' u →
      distA G M u ≤ dist G M (rho G M s(u', u)) u' + 1 ∧
      (s(u', u) ∉ EplusH G M u → distA G M u < dist G M (rho G M s(u', u)) u' + 1)) :=
  ⟨fun _ hu' => candParents_dist_lt hu', fun _ h => candParents_iff hu h,
    fun _ h => ⟨distA_le_dist_rho_add_one h, distA_lt_dist_rho_add_one hu h⟩⟩
end ForgetAlt.IKYA
namespace ForgetAlt.IKYA
open BergeMatching.Core SimpleGraph
section paths
variable {W : Type} {H : SimpleGraph W}
theorem isPath_append_of {a b c : W} {p : H.Walk a b} {q : H.Walk b c} (hp : p.IsPath)
    (hq : q.IsPath) (hd : ∀ w ∈ p.support, w ∈ q.support → w = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  have hqn := hq.support_nodup
  rw [← Walk.cons_tail_support, List.nodup_cons] at hqn
  refine ⟨hp.support_nodup, hqn.2, fun x hx y hy hxy => ?_⟩
  subst hxy
  have hxq : x ∈ q.support := by rw [← Walk.cons_tail_support]; exact List.mem_cons_of_mem _ hy
  have := hd x hx hxq
  subst this
  exact hqn.1 hy
end paths
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
theorem parT_f (par : ExtV V → ExtV V) : parT par .f = .f := rfl
theorem parT_of_ne (par : ExtV V → ExtV V) {v : ExtV V} (hv : v ≠ .f) : parT par v = par v := by
  cases v
  · exact absurd rfl hv
  · rfl
  · rfl
theorem reach_of_candParents {u u' : ExtV V} (h : u' ∈ candParents G M u) : Reach G M u' :=
  lt_top_of_lt (candParents_dist_lt h)
theorem parT_iterate {par : ExtV V → ExtV V} (hT : IsABT G M par) (k : ℕ) {w : ExtV V}
    (hw : Reach G M w) :
    Reach G M ((parT par)^[k] w) ∧
      ((parT par)^[k] w = w ∨ distA G M ((parT par)^[k] w) < distA G M w) := by
  induction k with
  | zero => exact ⟨hw, Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hr, hor⟩ := ih
    set w' := (parT par)^[k] w
    by_cases hf : w' = .f
    · rw [hf, parT_f]; rw [hf] at hr hor; exact ⟨hr, hor⟩
    · rw [parT_of_ne par hf]
      have hc := hT w' hf hr
      have hlt := candParents_dist_lt hc
      refine ⟨reach_of_candParents hc, Or.inr ?_⟩
      rcases hor with h | h
      · exact lt_of_lt_of_eq hlt (by rw [h])
      · exact hlt.trans h
theorem inSubtree_distA {par : ExtV V → ExtV V} (hT : IsABT G M par) {t z : ExtV V}
    (hz : InSubtree G M par t z) : distA G M t ≤ distA G M z ∧ (z ≠ t → distA G M t < distA G M z) := by
  obtain ⟨hr, k, hk⟩ := hz
  obtain ⟨-, hor⟩ := parT_iterate hT k hr
  rw [hk] at hor
  rcases hor with h | h
  · subst h; exact ⟨le_rfl, fun h => absurd rfl h⟩
  · exact ⟨h.le, fun _ => h⟩
theorem inSubtree_self {par : ExtV V → ExtV V} {t : ExtV V} (ht : Reach G M t) :
    InSubtree G M par t t := ⟨ht, 0, rfl⟩
theorem inSubtree_of_parT {par : ExtV V → ExtV V} {t y : ExtV V} (hy : Reach G M y)
    (h : InSubtree G M par t (parT par y)) : InSubtree G M par t y := by
  obtain ⟨-, k, hk⟩ := h
  exact ⟨hy, k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
theorem not_inSubtree_f {par : ExtV V → ExtV V} {t : ExtV V} (ht : t ≠ .f) :
    ¬ InSubtree G M par t .f := by
  rintro ⟨-, k, hk⟩
  rw [Function.iterate_fixed (parT_f par)] at hk
  exact ht hk.symm
theorem reach_of_distB {t : ExtV V} (ht : distB G M t < ⊤) : Reach G M t := by
  unfold Reach distA; unfold distB at ht
  exact lt_of_le_of_lt (min_le_max) ht
theorem ne_f_of_distB {t : ExtV V} (ht : distB G M t < ⊤) : t ≠ .f := by
  rintro rfl; rw [distB_f] at ht; exact lt_irrefl _ ht
theorem parityOf_eq_iff (a b : ℕ) : parityOf a = parityOf b ↔ a % 2 = b % 2 := by
  unfold parityOf; split_ifs <;> simp <;> omega
theorem distA_ne_top {t : ExtV V} (ht : Reach G M t) : distA G M t ≠ ⊤ := ht.ne
theorem dist_ne_top_of_le {θ : Parity} {x : ExtV V} {b : ℕ∞} (h : dist G M θ x ≤ b) (hb : b < ⊤) :
    dist G M θ x ≠ ⊤ := (lt_of_le_of_lt h hb).ne
theorem alpha_ne_beta (t : ExtV V) : alpha G M t ≠ beta G M t := by
  unfold beta; exact parity_ne_flip _
theorem last_edge_not_cand {t y : ExtV V} (p1 : (extGraph G M).Walk .f y) (h : (extGraph G M).Adj y t)
    (hP : AP (p1.concat h)) (hpar : parityOf (p1.concat h).length = beta G M t)
    (ht : Reach G M t) (hy : y ∈ candParents G M t) : False := by
  obtain ⟨-, -, hr⟩ := (AP_concat_iff p1 h).1 hP
  obtain ⟨hr', -⟩ := (candParents_iff ht h).1 hy
  rw [Walk.length_concat, parityOf_succ] at hpar
  unfold beta at hpar
  have : parityOf p1.length = alpha G M t := by
    rw [← flip_flip (parityOf p1.length), hpar, flip_flip]
  rw [this] at hr
  exact parity_ne_flip _ (hr.symm.trans hr')
theorem exists_good_incoming {par : ExtV V → ExtV V} (hT : IsABT G M par) {t : ExtV V}
    (ht : distB G M t < ⊤) :
    ∃ e, IsIncoming G M par t e ∧ e ∉ EplusH G M t ∧ vlevelE G M e ≤ vlevelV G M t := by
  have htr := reach_of_distB ht
  have htf := ne_f_of_distB ht
  obtain ⟨P, hP, hPpar, hPl⟩ := dist_attain (θ := beta G M t) (x := t) (by rw [dist_beta]; exact ht)
  obtain ⟨Q, hQ, hQpar, hQl⟩ := dist_attain (θ := alpha G M t) (x := t)
    (by rw [dist_alpha]; exact htr)
  rw [dist_beta] at hPl
  rw [dist_alpha] at hQl
  rcases last_entry {w | InSubtree G M par t w} P (inSubtree_self htr) with hall | hdec
  · exact absurd (hall _ P.start_mem_support) (not_inSubtree_f htf)
  obtain ⟨y, z, p1, h, p2, hPeq, hy, hp2⟩ := hdec
  have hz : InSubtree G M par t z := hp2 z p2.start_mem_support
  simp only [Set.mem_ofPred_eq] at hy hp2
  have hPpath := hP.1
  have hPalt := hP.2
  rw [hPeq] at hPpath hPalt
  rw [altOff_append, altOff_cons] at hPalt
  obtain ⟨hp1alt, hrho, hp2alt⟩ := hPalt
  have hp1 : AP p1 := ⟨hPpath.of_append_left, hp1alt⟩
  have hp2path : p2.IsPath := (hPpath.of_append_right).of_cons
  have hρ : rho G M s(y, z) = parityOf p1.length := by
    rw [rho_eq_parityOf_iff, zero_add] at *; exact hrho
  have key : ¬ (z = t ∧ y ∈ candParents G M t) := by
    rintro ⟨rfl, hyc⟩
    have hnil : p2 = Walk.nil := Walk.eq_nil_iff_nil.2 (Walk.isPath_iff_nil.1 hp2path)
    subst hnil
    have hPc : P = p1.concat h := by rw [hPeq]; rfl
    subst hPc
    exact last_edge_not_cand p1 h hP hPpar htr hyc
  refine ⟨s(y, z), ⟨h, ?_, y, z, rfl, hy, hz⟩, ?_, ?_⟩
  · 
    rintro ⟨v, hvf, hvr, hv⟩
    rcases Sym2.eq_iff.1 hv with ⟨hvy, hpz⟩ | ⟨hpy, hvz⟩
    · subst hvy
      apply hy
      refine inSubtree_of_parT hvr ?_
      rw [parT_of_ne par hvf, ← hpz]; exact hz
    · subst hvz
      have hc := hT z hvf hvr
      rw [← hpy] at hc
      by_cases hzt : z = t
      · exact key ⟨hzt, hzt ▸ hc⟩
      · obtain ⟨-, k, hk⟩ := hz
        cases k with
        | zero => exact hzt hk
        | succ k =>
          apply hy
          refine ⟨reach_of_candParents hc, k, ?_⟩
          rw [Function.iterate_succ_apply, parT_of_ne par hvf, ← hpy] at hk
          exact hk
  · 
    rintro ⟨u', ⟨-, hu'⟩, he⟩
    rcases Sym2.eq_iff.1 he with ⟨hyt, -⟩ | ⟨hyu, hzt⟩
    · subst hyt; exact hy (inSubtree_self htr)
    · subst hyu; exact key ⟨hzt, hu'⟩
  · 
    set ρ := rho G M s(y, z)
    have hdy : dist G M ρ y ≤ p1.length := dist_le p1 hp1 hρ.symm
    have hQsupp : ∀ w ∈ Q.support, w ∈ p2.reverse.support → w = t := by
      intro w hwQ hw2
      rw [Walk.support_reverse, List.mem_reverse] at hw2
      by_contra hwt
      have h1 := distA_lt_of_mem Q hQ hwQ hwt
      rw [hQl] at h1
      have h2 := (inSubtree_distA hT (hp2 w hw2)).2 hwt
      exact lt_asymm h1 h2
    have hWpath : (Q.append p2.reverse).IsPath :=
      isPath_append_of hQ.1 hp2path.reverse hQsupp
    have hlenP : P.length = p1.length + 1 + p2.length := by
      rw [hPeq, Walk.length_append, Walk.length_cons]; ring
    have hmod : (P.length + Q.length) % 2 = 1 := by
      have : parityOf P.length ≠ parityOf Q.length := by
        rw [hPpar, hQpar]; exact (alpha_ne_beta t).symm
      rw [Ne, parityOf_eq_iff] at this; omega
    have hWalt : AltOff (extMatching G M) 0 (Q.append p2.reverse) := by
      rw [altOff_append, altOff_reverse]
      refine ⟨hQ.2, (altOff_congr p2 ?_).1 hp2alt⟩
      omega
    have hWpar : parityOf (Q.append p2.reverse).length = ρ := by
      rw [hρ, parityOf_eq_iff, Walk.length_append, Walk.length_reverse]; omega
    have hdz := dist_le _ ⟨hWpath, hWalt⟩ hWpar
    rw [Walk.length_append, Walk.length_reverse] at hdz
    rw [vlevelE_mk, vlevelV, ← hQl, ← hPl]
    calc dist G M ρ y + dist G M ρ z + 1 ≤ (p1.length : ℕ∞) + ((Q.length + p2.length : ℕ) : ℕ∞) + 1 := by
          gcongr
      _ = ((Q.length + P.length : ℕ) : ℕ∞) := by rw [hlenP]; push_cast; ring
theorem exists_nat_of_le {a b : ℕ∞} (h : a ≤ b) (hb : b < ⊤) : ∃ n : ℕ, a = n :=
  ⟨a.toNat, (ENat.natCast_toNat (lt_of_le_of_lt h hb).ne).symm⟩
theorem lemma_3_6_M1 {par : ExtV V → ExtV V} (hT : IsABT G M par) {t : ExtV V}
    (ht : distB G M t < ⊤) (e : Sym2 (ExtV V)) (hinc : IsIncoming G M par t e)
    (hE : e ∉ EplusH G M t) (hv : vlevelE G M e ≤ vlevelV G M t) :
    hlevelE G M e < distB G M t := by
  obtain ⟨hedge, -, y, z, rfl, hy, hz⟩ := hinc
  have hadj : (extGraph G M).Adj y z := hedge
  have htr := reach_of_distB ht
  obtain ⟨b, hb⟩ := exists_nat_of_le le_rfl ht
  obtain ⟨a, ha⟩ := exists_nat_of_le (le_refl (distA G M t)) htr
  have hab : a < b := by
    have := distA_lt_distB htr; rw [ha, hb] at this; exact_mod_cast this
  have hvt : vlevelV G M t = ((a + b : ℕ) : ℕ∞) := by rw [vlevelV, ha, hb]; push_cast; rfl
  rw [hvt, vlevelE_mk] at hv
  have hfin : ((a + b : ℕ) : ℕ∞) < ⊤ := ENat.natCast_lt_top _
  obtain ⟨dy, hdy⟩ := exists_nat_of_le (le_trans (le_trans le_self_add le_self_add) hv) hfin
  obtain ⟨dz, hdz⟩ := exists_nat_of_le
    (le_trans (le_trans (le_add_self) le_self_add) hv) hfin
  rw [hdy, hdz] at hv
  have hv' : dy + dz + 1 ≤ a + b := by exact_mod_cast hv
  obtain ⟨hz1, hz2⟩ := inSubtree_distA hT hz
  have hzA := distA_le_dist (G := G) (M := M) (rho G M s(y, z)) z
  rw [hdz] at hzA
  obtain ⟨cz, hcz⟩ := exists_nat_of_le hzA (ENat.natCast_lt_top _)
  rw [ha, hcz] at hz1 hz2
  rw [hcz] at hzA
  have hzr : Reach G M z := hz.1
  have hP3 := distA_le_dist_rho_add_one (G := G) (M := M) hadj
  rw [hcz, hdy] at hP3
  have h1 : a ≤ cz := by exact_mod_cast hz1
  have h2 : cz ≤ dz := by exact_mod_cast hzA
  have h3 : cz ≤ dy + 1 := by exact_mod_cast hP3
  have h4 : a ≤ dy := by
    by_cases hzt : z = t
    · subst hzt
      have := distA_lt_dist_rho_add_one hzr hadj hE
      rw [hcz, hdy] at this
      have : cz < dy + 1 := by exact_mod_cast this
      omega
    · have : a < cz := by exact_mod_cast hz2 hzt
      omega
  rw [hlevelE_mk, hdy, hdz, hb]
  exact max_lt (by exact_mod_cast (by omega : dy < b)) (by exact_mod_cast (by omega : dz < b))
theorem lemma_3_6_aux [Finite V] (par : ExtV V → ExtV V) (hT : IsABT G M par)
    (mie : ExtV V → Sym2 (ExtV V))
    (hmie : MIEChoice G M par mie) (t : ExtV V) (ht : distB G M t < ⊤) :
    (∀ e, IsIncoming G M par t e → e ∉ EplusH G M t → vlevelE G M e ≤ vlevelV G M t →
      hlevelE G M e < distB G M t) ∧
    vlevelE G M (mie t) ≤ vlevelV G M t ∧
    (∀ e' ∈ (extGraph G M).edgeSet, t ∈ e' → ¬ IsTreeEdge G M par e' →
      (¬ (e' ∉ EplusH G M t ∧ rho G M e' = alpha G M t) → level G M (mie t) < level G M e') ∧
      (e' ∉ EplusH G M t → rho G M e' = beta G M t → vlevelE G M (mie t) < vlevelE G M e')) ∧
    (∀ e, IsMIE G M par t e → e ∉ EplusH G M t) ∧ hlevelE G M (mie t) < distB G M t := by
  have htr := reach_of_distB ht
  obtain ⟨e0, hinc0, hE0, hv0⟩ := exists_good_incoming hT ht
  have hMIE := hmie t ⟨e0, hinc0⟩
  have M1 := lemma_3_6_M1 hT ht
  have M2 : vlevelE G M (mie t) ≤ vlevelV G M t :=
    (vlevelE_le_of_level_le (hMIE.2 e0 hinc0)).trans hv0
  obtain ⟨b, hb⟩ := exists_nat_of_le le_rfl ht
  obtain ⟨a, ha⟩ := exists_nat_of_le (le_refl (distA G M t)) htr
  have hab : a < b := by
    have := distA_lt_distB htr; rw [ha, hb] at this; exact_mod_cast this
  have hvt : vlevelV G M t = ((a + b : ℕ) : ℕ∞) := by rw [vlevelV, ha, hb]; push_cast; rfl
  have M3b : ∀ x, (extGraph G M).Adj t x → s(t, x) ∉ EplusH G M t →
      rho G M s(t, x) = beta G M t → vlevelE G M (mie t) < vlevelE G M s(t, x) := by
    intro x hadj hE hρ
    have hE' : s(x, t) ∉ EplusH G M t := by rwa [Sym2.eq_swap]
    have hP3 := distA_lt_dist_rho_add_one htr hadj.symm hE'
    rw [Sym2.eq_swap, hρ] at hP3
    refine lt_of_le_of_lt M2 ?_
    rw [vlevelE_mk, hρ, dist_beta, hb, hvt]
    rcases eq_or_ne (dist G M (beta G M t) x) ⊤ with htop | hne
    · rw [htop]; simp
    · obtain ⟨dx, hdx⟩ := ENat.ne_top_iff_exists.1 hne
      rw [← hdx] at hP3 ⊢; rw [ha] at hP3
      have : a < dx + 1 := by exact_mod_cast hP3
      exact_mod_cast (by omega : a + b < b + dx + 1)
  have M3 : ∀ e' ∈ (extGraph G M).edgeSet, t ∈ e' → ¬ IsTreeEdge G M par e' →
      (¬ (e' ∉ EplusH G M t ∧ rho G M e' = alpha G M t) → level G M (mie t) < level G M e') ∧
      (e' ∉ EplusH G M t → rho G M e' = beta G M t → vlevelE G M (mie t) < vlevelE G M e') := by
    intro e' he' hte' _
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hte'
    have hadj : (extGraph G M).Adj t x := he'
    refine ⟨fun hnot => ?_, M3b x hadj⟩
    by_cases hE : s(t, x) ∈ EplusH G M t
    · obtain ⟨u', ⟨-, hu'⟩, he⟩ := hE
      have hxu : x = u' := Sym2.congr_right.1 he
      subst hxu
      obtain ⟨hρ, hd⟩ := (candParents_iff htr hadj.symm).1 hu'
      have hρ' : rho G M s(t, x) = beta G M t := by rw [Sym2.eq_swap]; exact hρ
      have hdx : dist G M (beta G M t) x + 1 = distA G M t := hd
      obtain ⟨dx, hdx'⟩ := exists_nat_of_le (le_self_add.trans hdx.le) htr
      rw [hdx', ha] at hdx
      have hdxa : dx + 1 = a := by exact_mod_cast hdx
      have hve : vlevelE G M s(t, x) = ((a + b : ℕ) : ℕ∞) := by
        rw [vlevelE_mk, hρ', dist_beta, hb, hdx', ← hdxa]; push_cast; ring
      have hhe : hlevelE G M s(t, x) = (b : ℕ∞) := by
        rw [hlevelE_mk, hρ', dist_beta, hb, hdx']
        exact max_eq_left (by exact_mod_cast (by omega : dx ≤ b))
      have hh0 := M1 e0 hinc0 hE0 hv0
      rw [hb] at hh0
      have hlt : level G M e0 < level G M s(t, x) := by
        rcases lt_or_eq_of_le (hv0.trans_eq (hvt.trans hve.symm)) with hl | hl
        · exact level_lt_of_vlevelE_lt hl
        · refine level_lt_of_eq_hlevel_lt hl (by rw [hve]; exact ENat.natCast_ne_top _) ?_
          rw [hhe]; exact hh0
      exact lt_of_le_of_lt (hMIE.2 e0 hinc0) hlt
    · have hρ : rho G M s(t, x) = beta G M t := by
        have : rho G M s(t, x) ≠ alpha G M t := fun h => hnot ⟨hE, h⟩
        exact parity_eq_or _ _ (Ne.symm this)
      exact level_lt_of_vlevelE_lt (M3b x hadj hE hρ)
  have M4a : ∀ e, IsMIE G M par t e → e ∉ EplusH G M t := by
    intro e he hE
    have hE' := hE
    obtain ⟨u', -, rfl⟩ := hE'
    have h1 := (M3 s(t, u') he.1.1 (Sym2.mem_mk_left _ _) he.1.2.1).1 (fun h => h.1 hE)
    exact absurd (he.2 _ hMIE.1) (not_le.2 h1)
  exact ⟨M1, M2, M3, M4a, M1 _ hMIE.1 (M4a _ hMIE) M2⟩
end ForgetAlt.IKYA
open ForgetAlt BergeMatching.Core
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (par : ExtV V → ExtV V) (hT : IsABT G M par) (mie : ExtV V → Sym2 (ExtV V))
    (hmie : MIEChoice G M par mie) (t : ExtV V) (ht : distB G M t < ⊤) :
    (∀ e, IsIncoming G M par t e → e ∉ EplusH G M t → vlevelE G M e ≤ vlevelV G M t →
      hlevelE G M e < distB G M t) ∧
    vlevelE G M (mie t) ≤ vlevelV G M t ∧
    (∀ e' ∈ (extGraph G M).edgeSet, t ∈ e' → ¬ IsTreeEdge G M par e' →
      (¬ (e' ∉ EplusH G M t ∧ rho G M e' = alpha G M t) → level G M (mie t) < level G M e') ∧
      (e' ∉ EplusH G M t → rho G M e' = beta G M t → vlevelE G M (mie t) < vlevelE G M e')) ∧
    (∀ e, IsMIE G M par t e → e ∉ EplusH G M t) ∧ hlevelE G M (mie t) < distB G M t :=
  ForgetAlt.IKYA.lemma_3_6_aux par hT mie hmie t ht
