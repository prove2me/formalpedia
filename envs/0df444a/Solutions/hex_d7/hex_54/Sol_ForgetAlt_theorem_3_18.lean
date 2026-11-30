-- Prove2me | solution 1 for ForgetAlt.theorem_3_18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:30:25.048692+00:00
-- url     : https://prove2.me/submissions/1556650d-99a8-4ae8-9a24-58a33195ff13

import Mathlib
import Definitions.hex_4a.hex_07.Def_ForgetAlt_DoublePathABD
import Theorems.hex_75.hex_c6.Thm_ForgetAlt_lemma_3_13
import Theorems.hex_22.hex_8c.Thm_ForgetAlt_lemma_3_9_math
import Theorems.hex_5d.hex_3d.Thm_ForgetAlt_Postdom_cl_spec
import Theorems.hex_e2.hex_00.Thm_ForgetAlt_Postdom_cl_cl
import Theorems.hex_bb.hex_13.Thm_ForgetAlt_Postdom_cl_succ
import Theorems.hex_d5.hex_2c.Thm_ForgetAlt_lemma_3_16
open BergeMatching.Core
namespace ForgetAlt.ST
open ForgetAlt
section lists
variable {α : Type}
theorem chain_getElem {R : α → α → Prop} : ∀ {l : List α}, l.IsChain R →
    ∀ {i : ℕ} {a b : α}, l[i]? = some a → l[i+1]? = some b → R a b
  | [], _, _, _, _, ha, _ => by simp at ha
  | [_], _, _, _, _, _, hb => by simp at hb
  | x :: y :: t, h, i, a, b, ha, hb => by
    rw [List.isChain_cons_cons] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb
      subst ha; subst hb; exact h.1
    | succ i =>
      exact chain_getElem h.2 (by simpa using ha) (by simpa using hb)
theorem chain_of_getElem {R : α → α → Prop} : ∀ {l : List α},
    (∀ (i : ℕ) (a b : α), l[i]? = some a → l[i+1]? = some b → R a b) → l.IsChain R
  | [], _ => List.IsChain.nil
  | [x], _ => List.IsChain.singleton x
  | x :: y :: t, h => by
    rw [List.isChain_cons_cons]
    exact ⟨h 0 x y rfl rfl, chain_of_getElem fun i a b ha hb =>
      h (i+1) a b (by simpa using ha) (by simpa using hb)⟩
theorem chain_mem {R : α → α → Prop} {l : List α} (h : l.IsChain R) :
    l.IsChain (fun a b => R a b ∧ a ∈ l ∧ b ∈ l) :=
  chain_of_getElem fun _ _ _ ha hb =>
    ⟨chain_getElem h ha hb, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩
def Cross (S : α → Prop) (r q : α) (a b : α) : Prop :=
  (S a ∧ ¬ S b → a = r ∧ b = q) ∧ (¬ S a ∧ S b → a = q ∧ b = r)
theorem cross_enter (S : α → Prop) (r q : α) : ∀ (l : List α) (x : α),
    (x :: l).IsChain (Cross S r q) → ¬ S x → (∃ w ∈ l, S w) → r ∈ l
  | [], _, _, _, ⟨_, hw, _⟩ => by simp at hw
  | b :: l, x, h, hx, ⟨w, hw, hSw⟩ => by
    rw [List.isChain_cons_cons] at h
    by_cases hb : S b
    · exact (h.1.2 ⟨hx, hb⟩).2 ▸ List.mem_cons_self
    · have hw' : w ∈ l := by
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact absurd hSw hb
        · exact hw'
      exact List.mem_cons_of_mem _ (cross_enter S r q l b h.2 hb ⟨w, hw', hSw⟩)
theorem cross_in (S : α → Prop) (r q : α) : ∀ (l : List α) (a : α),
    (a :: l).IsChain (Cross S r q) → S a → r ∉ l → q ∉ a :: l → ∀ b ∈ l, S b
  | [], _, _, _, _, _, _, hb => by simp at hb
  | b :: l, a, h, ha, hr, hq, c, hc => by
    rw [List.isChain_cons_cons] at h
    have hSb : S b := by
      by_contra hb
      have := (h.1.1 ⟨ha, hb⟩).2
      exact hq (this ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hSb
    · exact cross_in S r q l b h.2 hSb (fun h' => hr (List.mem_cons_of_mem _ h'))
        (fun h' => hq (List.mem_cons_of_mem _ h')) c hc
theorem cross_out (S : α → Prop) (r q : α) : ∀ (l : List α) (x : α),
    (x :: l).IsChain (Cross S r q) → (x :: l).Nodup → ¬ S x → (∃ w ∈ l, S w) →
    ∀ y, (x :: l).getLast? = some y → S y
  | [], _, _, _, _, ⟨_, hw, _⟩ => by simp at hw
  | b :: l, x, h, hnd, hx, ⟨w, hw, hSw⟩ => by
    rw [List.isChain_cons_cons] at h
    intro y hy
    rw [List.getLast?_cons_cons] at hy
    by_cases hb : S b
    · obtain ⟨hxq, hbr⟩ := h.1.2 ⟨hx, hb⟩
      have hnd' := hnd
      rw [List.nodup_cons] at hnd
      have hall := cross_in S r q l b h.2 hb
        (by rw [← hbr]; exact (List.nodup_cons.1 hnd.2).1) (by rw [← hxq]; exact hnd.1)
      rcases List.mem_cons.1 (List.mem_of_getLast? hy) with rfl | hy'
      · exact hb
      · exact hall y hy'
    · have hw' : w ∈ l := by
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact absurd hSw hb
        · exact hw'
      exact cross_out S r q l b h.2 (List.nodup_cons.1 hnd).2 hb ⟨w, hw', hSw⟩ y hy
end lists
section walks
variable {W : Type}
theorem walk_concat_decomp {G : SimpleGraph W} {u v : W} (huv : u ≠ v) (p : G.Walk u v) :
    ∃ (w : W) (q : G.Walk u w) (h : G.Adj w v), p = q.concat h := by
  have hp : p = p.reverse.reverse := p.reverse_reverse.symm
  generalize hr : p.reverse = r at hp
  cases r with
  | nil => exact (huv rfl).elim
  | cons h q =>
    exact ⟨_, q.reverse, h.symm, by
      rw [hp, SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.concat_eq_append]⟩
theorem walk_chain {G : SimpleGraph W} : ∀ {u v : W} (p : G.Walk u v),
    p.support.IsChain (fun a b => G.Adj a b ∧ s(a, b) ∈ p.edges)
  | _, _, .nil => List.IsChain.singleton _
  | _, _, .cons h p => by
    rw [SimpleGraph.Walk.support_cons, p.support_eq_cons, List.isChain_cons_cons]
    refine ⟨⟨h, by simp⟩, ?_⟩
    rw [← p.support_eq_cons]
    exact (walk_chain p).imp fun a b hab => ⟨hab.1, by simp [hab.2]⟩
end walks
variable {V : Type}
@[simp] theorem parT_orig (par : ExtV V → ExtV V) (a : V) : parT par (.orig a) = par (.orig a) := rfl
@[simp] theorem parT_aux (par : ExtV V → ExtV V) (a : V) : parT par (.aux a) = par (.aux a) := rfl
@[simp] theorem parT_f (par : ExtV V → ExtV V) : parT par .f = .f := rfl
theorem iter_parT_f (par : ExtV V → ExtV V) : ∀ n, (parT par)^[n] .f = .f
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply, parT_f, iter_parT_f par n]
theorem altPath_of_concat {G : SimpleGraph V} {M : G.Subgraph} {a b c : ExtV V}
    {q : (extGraph G M).Walk c a} {h : (extGraph G M).Adj a b}
    (hq : IsAltPath (extMatching G M) (q.concat h)) : IsAltPath (extMatching G M) q := by
  obtain ⟨hp, ht, hc⟩ := hq
  rw [SimpleGraph.Walk.concat_eq_append] at hp ht
  rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append] at hc
  exact ⟨hp.of_append_left, ht.of_append_left, hc.left_of_append⟩
theorem dist_le {G : SimpleGraph V} {M : G.Subgraph} {x : ExtV V}
    (p : (extGraph G M).Walk .f x) (hp : IsAltPath (extMatching G M) p) :
    dist G M (parityOf p.length) x ≤ p.length :=
  iInf₂_le p ⟨hp, rfl⟩
theorem distA_le_dist (G : SimpleGraph V) (M : G.Subgraph) (θ : Parity) (x : ExtV V) :
    distA G M x ≤ dist G M θ x := by
  cases θ
  · exact min_le_left _ _
  · exact min_le_right _ _
theorem distA_le_walk {G : SimpleGraph V} {M : G.Subgraph} {x : ExtV V}
    (p : (extGraph G M).Walk .f x) (hp : IsAltPath (extMatching G M) p) :
    distA G M x ≤ p.length :=
  (distA_le_dist G M _ x).trans (dist_le p hp)
theorem cand_spec {G : SimpleGraph V} {M : G.Subgraph} {u u' : ExtV V}
    (h : u' ∈ candParents G M u) : distA G M u' + 1 ≤ distA G M u ∧ Reach G M u' := by
  obtain ⟨q, h, halt, -, hlen⟩ := h
  have h1 : distA G M u' ≤ q.length := distA_le_walk q (altPath_of_concat halt)
  rw [SimpleGraph.Walk.length_concat] at hlen
  refine ⟨?_, lt_of_le_of_lt h1 (ENat.natCast_lt_top _)⟩
  rw [← hlen]; push_cast; exact add_le_add_left h1 1
theorem reach_f (G : SimpleGraph V) (M : G.Subgraph) : Reach G M .f := by
  have : distA G M .f ≤ (SimpleGraph.Walk.nil : (extGraph G M).Walk .f .f).length :=
    distA_le_walk _ ⟨SimpleGraph.Walk.IsPath.nil, SimpleGraph.Walk.IsTrail.nil, by simp⟩
  exact lt_of_le_of_lt this (ENat.natCast_lt_top _)
theorem adj_f_aux {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    (extGraph G M).Adj .f (.aux u) := hu
theorem adj_aux_orig {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    (extGraph G M).Adj (.aux u) (.orig u) := ⟨rfl, hu⟩
theorem distA_aux_le {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    distA G M (.aux u) ≤ 1 := by
  have hp : (SimpleGraph.Walk.cons (adj_f_aux (G := G) hu) SimpleGraph.Walk.nil).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff]
  have := distA_le_walk _ ⟨hp, hp.isTrail, by simp⟩
  simpa using this
theorem distA_orig_le {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    distA G M (.orig u) ≤ 2 := by
  have hp : (SimpleGraph.Walk.cons (adj_f_aux (G := G) hu)
      (SimpleGraph.Walk.cons (adj_aux_orig hu) SimpleGraph.Walk.nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff]
  have := distA_le_walk _ ⟨hp, hp.isTrail, by simpa [extMatching] using hu⟩
  simpa using this
theorem reach_free {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    Reach G M (.orig u) :=
  lt_of_le_of_lt (distA_orig_le hu) (by decide)
theorem reach_free_aux {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    Reach G M (.aux u) :=
  lt_of_le_of_lt (distA_aux_le hu) (by decide)
theorem two_le_len {G : SimpleGraph V} {M : G.Subgraph} {b : V}
    (p : (extGraph G M).Walk .f (.orig b)) : 2 ≤ p.length := by
  cases p with
  | cons h p' =>
    rename_i x
    cases x with
    | f => exact (h : False).elim
    | orig a => exact (h : False).elim
    | aux w =>
      cases p' with
      | cons h' p'' => simp [SimpleGraph.Walk.length_cons]
theorem cand_orig_free {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u)
    {x : ExtV V} (hx : x ∈ candParents G M (.orig u)) : x = .aux u := by
  obtain ⟨q, h, -, -, hlen⟩ := hx
  have h2 := distA_orig_le (G := G) hu
  rw [← hlen, SimpleGraph.Walk.length_concat] at h2
  cases x with
  | f => exact (h : False).elim
  | orig a =>
    have := two_le_len q
    exact absurd h2 (by norm_cast; omega)
  | aux w => obtain ⟨rfl, -⟩ := h; rfl
theorem cand_aux_free {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u)
    {x : ExtV V} (hx : x ∈ candParents G M (.aux u)) : x = .f := by
  obtain ⟨q, h, -, -, hlen⟩ := hx
  have h2 := distA_aux_le (G := G) hu
  rw [← hlen, SimpleGraph.Walk.length_concat] at h2
  cases x with
  | f => rfl
  | orig a =>
    have := two_le_len q
    exact absurd h2 (by norm_cast; omega)
  | aux w => exact (h : False).elim
theorem par_orig_free {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {u : V} (hu : IsNeutral M u) : par (.orig u) = .aux u :=
  cand_orig_free hu (hT _ (by simp) (reach_free hu))
theorem par_aux_free {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {u : V} (hu : IsNeutral M u) : par (.aux u) = .f :=
  cand_aux_free hu (hT _ (by simp) (reach_free_aux hu))
theorem iter_free {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {u : V} (hu : IsNeutral M u) :
    ∀ (n : ℕ) (x : V), (parT par)^[n] (.orig u) = .orig x → n = 0 ∧ x = u
  | 0, x, h => ⟨rfl, (ExtV.orig.inj h).symm⟩
  | 1, x, h => by
    simp only [Function.iterate_one, parT_orig, par_orig_free hT hu] at h
    exact absurd h (by simp)
  | n + 2, x, h => by
    have h2 : (parT par)^[2] (ExtV.orig u) = .f := by
      show parT par (parT par (.orig u)) = .f
      simp [par_orig_free hT hu, par_aux_free hT hu]
    rw [Function.iterate_add_apply, h2, iter_parT_f] at h
    exact absurd h (by simp)
theorem free_root_unique {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {u₁ u₂ : V} (h₁ : IsNeutral M u₁) (h₂ : IsNeutral M u₂)
    {w : ExtV V} (hw₁ : InSubtree G M par (.orig u₁) w)
    (hw₂ : InSubtree G M par (.orig u₂) w) : u₁ = u₂ := by
  obtain ⟨-, k₁, hk₁⟩ := hw₁
  obtain ⟨-, k₂, hk₂⟩ := hw₂
  rcases le_total k₁ k₂ with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, Function.iterate_add_apply, hk₁] at hk₂
    exact ((iter_free hT h₁ m u₂ hk₂).2).symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, Function.iterate_add_apply, hk₂] at hk₁
    exact (iter_free hT h₂ m u₁ hk₁).2
theorem rootFree_eq {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {u : V} (hu : IsNeutral M u) {w : ExtV V}
    (hw : InSubtree G M par (.orig u) w) : rootFree G M par w = .orig u := by
  have h : ∃ u' : V, IsNeutral M u' ∧ InSubtree G M par (.orig u') w := ⟨u, hu, hw⟩
  unfold rootFree
  rw [dif_pos h]
  rw [free_root_unique hT h.choose_spec.1 hu h.choose_spec.2 hw]
theorem dist_alpha (G : SimpleGraph V) (M : G.Subgraph) (v : ExtV V) :
    dist G M (alpha G M v) v = distA G M v := by
  unfold alpha distA
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.mp h)).symm
theorem exists_opt_walk {G : SimpleGraph V} {M : G.Subgraph} {v : ExtV V} (hv : Reach G M v) :
    ∃ p : (extGraph G M).Walk .f v, IsAltPath (extMatching G M) p ∧
      parityOf p.length = alpha G M v ∧ (p.length : ℕ∞) = distA G M v := by
  classical
  have hex : ∃ n, ∃ p : (extGraph G M).Walk .f v, IsAltPath (extMatching G M) p ∧
      parityOf p.length = alpha G M v ∧ p.length = n := by
    by_contra hne
    have : dist G M (alpha G M v) v = ⊤ := by
      apply top_le_iff.1
      exact le_iInf₂ fun p hp => absurd ⟨p.length, p, hp.1, hp.2, rfl⟩ hne
    rw [dist_alpha] at this
    exact (ne_of_lt hv) this
  obtain ⟨p, hp1, hp2, hp3⟩ := Nat.find_spec hex
  refine ⟨p, hp1, hp2, ?_⟩
  rw [← dist_alpha]
  apply le_antisymm
  · exact le_iInf₂ fun p' hp' => by
      rw [hp3]; exact Nat.cast_le.mpr (Nat.find_min' hex ⟨p', hp'.1, hp'.2, rfl⟩)
  · exact hp2 ▸ dist_le p hp1
theorem cand_nonempty {G : SimpleGraph V} {M : G.Subgraph} {v : ExtV V} (hvf : v ≠ .f)
    (hv : Reach G M v) : (candParents G M v).Nonempty := by
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_opt_walk hv
  obtain ⟨w, q, h, rfl⟩ := walk_concat_decomp (Ne.symm hvf) p
  exact ⟨w, q, h, hp1, hp2, hp3⟩
def Next (L : List (List V)) (a b : V) : Prop :=
  ∃ l ∈ L, ∃ i : ℕ, l[i]? = some a ∧ l[i+1]? = some b
theorem next_unique {L : List (List V)} (hnd : ∀ l ∈ L, l.Nodup)
    (hdisj : L.Pairwise List.Disjoint) {a b b' : V} (h : Next L a b) (h' : Next L a b') :
    b = b' := by
  obtain ⟨l, hl, i, hi, hi1⟩ := h
  obtain ⟨l', hl', i', hi', hi1'⟩ := h'
  have hll : l = l' := by
    by_contra hne
    have : Std.Symm (@List.Disjoint V) := ⟨fun _ _ h => h.symm⟩
    have : List.Disjoint l l' := hdisj.forall hl hl' hne
    exact this (List.mem_of_getElem? hi) (List.mem_of_getElem? hi')
  subst hll
  obtain ⟨h1, h1'⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.1 hi'
  have : i = i' := ((hnd l hl).getElem_inj_iff).1 (h1'.trans h2'.symm)
  subst this
  rw [hi1] at hi1'
  exact Option.some.inj hi1'
noncomputable def dfltPar (G : SimpleGraph V) (M : G.Subgraph) (x : ExtV V) : ExtV V :=
  open Classical in if h : (candParents G M x).Nonempty then h.some else x
theorem dfltPar_mem {G : SimpleGraph V} {M : G.Subgraph} {v : ExtV V} (hvf : v ≠ .f)
    (hv : Reach G M v) : dfltPar G M v ∈ candParents G M v := by
  unfold dfltPar
  rw [dif_pos (cand_nonempty hvf hv)]
  exact (cand_nonempty hvf hv).some_mem
noncomputable def famPar (G : SimpleGraph V) (M : G.Subgraph) (L : List (List V)) :
    ExtV V → ExtV V
  | .orig a => open Classical in
      if h : ∃ b, Next L a b then .orig h.choose else dfltPar G M (.orig a)
  | x => dfltPar G M x
theorem famPar_isABT (G : SimpleGraph V) (M : G.Subgraph) (L : List (List V))
    (hch : ∀ l ∈ L, l.IsChain (h0Adj G M)) : IsABT G M (famPar G M L) := by
  intro v hvf hv
  cases v with
  | f => exact absurd rfl hvf
  | orig a =>
    simp only [famPar]
    split_ifs with h
    · obtain ⟨l, hl, i, hi, hi1⟩ := h.choose_spec
      exact (chain_getElem (hch l hl) hi hi1).2
    · exact dfltPar_mem hvf hv
  | aux a => exact dfltPar_mem hvf hv
theorem famPar_next (G : SimpleGraph V) (M : G.Subgraph) (L : List (List V))
    (hnd : ∀ l ∈ L, l.Nodup) (hdisj : L.Pairwise List.Disjoint) {a b : V}
    (hab : Next L a b) : famPar G M L (.orig a) = .orig b := by
  have h : ∃ b', Next L a b' := ⟨b, hab⟩
  simp only [famPar]
  rw [dif_pos h, next_unique hnd hdisj h.choose_spec hab]
theorem famPar_respects (G : SimpleGraph V) (M : G.Subgraph) (L : List (List V))
    (hnd : ∀ l ∈ L, l.Nodup) (hdisj : L.Pairwise List.Disjoint) {l : List V} (hl : l ∈ L) :
    RespectsPath (famPar G M L) (l.map .orig) := by
  unfold RespectsPath
  rw [List.isChain_map]
  exact chain_of_getElem fun i a b ha hb => famPar_next G M L hnd hdisj ⟨l, hl, i, ha, hb⟩
theorem exists_ABT_respecting (G : SimpleGraph V) (M : G.Subgraph) (L : List (List V))
    (hnd : ∀ l ∈ L, l.Nodup) (hch : ∀ l ∈ L, l.IsChain (h0Adj G M))
    (hdisj : L.Pairwise List.Disjoint) :
    ∃ par, IsABT G M par ∧ ∀ l ∈ L, RespectsPath par (l.map .orig) :=
  ⟨famPar G M L, famPar_isABT G M L hch, fun _ hl => famPar_respects G M L hnd hdisj hl⟩
theorem reach_head {G : SimpleGraph V} {M : G.Subgraph} {y : V} {P : List V}
    (hP : IsH0PathToU G M y P) : Reach G M (.orig y) := by
  obtain ⟨⟨-, -, hch⟩, hh, u, hu, hneu⟩ := hP
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hh
  cases t with
  | nil =>
    simp at hu
    subst hu
    exact reach_free hneu
  | cons b t =>
    rw [List.isChain_cons_cons] at hch
    exact hch.1.1
theorem respect_iter {par : ExtV V → ExtV V} {y : V} {P : List V}
    (hR : RespectsPath par (P.map .orig)) (hh : P.head? = some y) :
    ∀ (i : ℕ) (a : V), P[i]? = some a → (parT par)^[i] (.orig y) = .orig a
  | 0, a, ha => by
    rw [List.head?_eq_getElem?, ha] at hh
    cases hh; rfl
  | i + 1, a, ha => by
    have hi : i < P.length := by
      have := (List.getElem?_eq_some_iff.1 ha).1; omega
    have ih := respect_iter hR hh i P[i] (List.getElem?_eq_getElem hi)
    rw [Function.iterate_succ_apply', ih, parT_orig]
    exact chain_getElem hR (i := i) (by simp [hi]) (by simp [ha])
theorem inSubtree_of_path {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    {y u : V} {P : List V} (hR : RespectsPath par (P.map .orig)) (hy : Reach G M (.orig y))
    (hh : P.head? = some y) (hl : P.getLast? = some u) :
    InSubtree G M par (.orig u) (.orig y) := by
  rw [List.getLast?_eq_getElem?] at hl
  exact ⟨hy, _, respect_iter hR hh _ u hl⟩
end ForgetAlt.ST
open BergeMatching.Core
namespace ForgetAlt.ST
open ForgetAlt
theorem cl_of_sink {W : Type} [Finite W] (adj : W → W → Prop)
    (hac : ∀ a, ¬ Relation.TransGen adj a a) {x : W} (hs : IsSink adj x) : cl adj x = x := by
  have h := (ForgetAlt.Postdom.cl_spec adj hac x).1 [x]
    ⟨⟨by simp, by simp, by simp⟩, rfl, x, rfl, hs⟩
  simpa using h
variable {V : Type}
theorem h0_dec {G : SimpleGraph V} {M : G.Subgraph} {a b : V} (h : h0Adj G M a b) :
    distA G M (.orig b) < distA G M (.orig a) := by
  obtain ⟨h1, h2⟩ := cand_spec h.2
  exact lt_of_lt_of_le ((ENat.lt_add_one_iff (ne_of_lt h2)).2 le_rfl) h1
theorem h0_acyc (G : SimpleGraph V) (M : G.Subgraph) :
    ∀ a, ¬ Relation.TransGen (h0Adj G M) a a := by
  have key : ∀ a b, Relation.TransGen (h0Adj G M) a b →
      distA G M (.orig b) < distA G M (.orig a) := by
    intro a b h
    induction h with
    | single hab => exact h0_dec hab
    | tail _ hbc ih => exact (h0_dec hbc).trans ih
  exact fun a h => lt_irrefl _ (key a a h)
theorem free_sink {G : SimpleGraph V} {M : G.Subgraph} {u : V} (hu : IsNeutral M u) :
    IsSink (h0Adj G M) u := by
  intro y hy
  have := cand_orig_free hu hy.2
  cases this
theorem reach_iter {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {a : ExtV V} (ha : Reach G M a) :
    ∀ i, Reach G M ((parT par)^[i] a)
  | 0 => ha
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    generalize hx : (parT par)^[i] a = x
    have hr : Reach G M x := hx ▸ reach_iter hT ha i
    cases x with
    | f => exact reach_f G M
    | orig b => exact (cand_spec (hT _ (by simp) hr)).2
    | aux b => exact (cand_spec (hT _ (by simp) hr)).2
theorem anc_total {par : ExtV V → ExtV V} {a b c : ExtV V} {i j : ℕ}
    (hb : (parT par)^[i] a = b) (hc : (parT par)^[j] a = c) :
    (∃ k, (parT par)^[k] b = c) ∨ (∃ k, (parT par)^[k] c = b) := by
  rcases le_total i j with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    left; refine ⟨m, ?_⟩
    rw [← hb, ← hc, add_comm, Function.iterate_add_apply]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    right; refine ⟨m, ?_⟩
    rw [← hb, ← hc, add_comm, Function.iterate_add_apply]
theorem iter_unique_free {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {u : V} (hu : IsNeutral M u) {x : ExtV V} {n₁ n₂ : ℕ}
    (h₁ : (parT par)^[n₁] x = .orig u) (h₂ : (parT par)^[n₂] x = .orig u) : n₁ = n₂ := by
  rcases le_total n₁ n₂ with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, Function.iterate_add_apply, h₁] at h₂
    have := (iter_free hT hu m u h₂).1; omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm, Function.iterate_add_apply, h₂] at h₁
    have := (iter_free hT hu m u h₁).1; omega
theorem par_orig_nonfree {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {v : V} (hv : Reach G M (.orig v)) (hnf : ¬ IsNeutral M v) :
    ∃ p, par (.orig v) = .orig p ∧ h0Adj G M v p := by
  have hc := hT _ (by simp) hv
  generalize hx : par (.orig v) = x at hc
  obtain ⟨q, h, -⟩ := hc
  cases x with
  | f => exact (h : False).elim
  | aux w => obtain ⟨rfl, hw⟩ := h; exact absurd hw hnf
  | orig p => exact ⟨p, rfl, hv, hx ▸ hT _ (by simp) hv⟩
theorem orig_inj : Function.Injective (ExtV.orig : V → ExtV V) := fun _ _ h => ExtV.orig.inj h
variable [Finite V]
theorem chainC {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) (v : V) (hv : Reach G M (.orig v)) :
    ∃ k, (parT par)^[k] (.orig v) = .orig (cl (h0Adj G M) v) ∧
      ∀ i ≤ k, ∃ x, (parT par)^[i] (.orig v) = .orig x ∧ cl (h0Adj G M) x = cl (h0Adj G M) v := by
  suffices H : ∀ n : ℕ∞, ∀ v : V, distA G M (.orig v) = n → Reach G M (.orig v) →
      ∃ k, (parT par)^[k] (.orig v) = .orig (cl (h0Adj G M) v) ∧
      ∀ i ≤ k, ∃ x, (parT par)^[i] (.orig v) = .orig x ∧
        cl (h0Adj G M) x = cl (h0Adj G M) v from H _ v rfl hv
  intro n
  induction n using WellFoundedLT.induction with
  | _ n ih =>
  intro v hvn hv
  by_cases hcl : cl (h0Adj G M) v = v
  · refine ⟨0, by simp [hcl], fun i hi => ⟨v, by simp [Nat.le_zero.1 hi], rfl⟩⟩
  · have hnf : ¬ IsNeutral M v := fun hu =>
      hcl (cl_of_sink _ (h0_acyc G M) (free_sink hu))
    obtain ⟨p, hp, hvp⟩ := par_orig_nonfree hT hv hnf
    have hclp : cl (h0Adj G M) p = cl (h0Adj G M) v :=
      ForgetAlt.Postdom.cl_succ _ (h0_acyc G M) v p hvp hcl
    have hrp : Reach G M (.orig p) := (cand_spec hvp.2).2
    obtain ⟨k, hk, hmid⟩ := ih _ (hvn ▸ h0_dec hvp) p rfl hrp
    refine ⟨k + 1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, parT_orig, hp, hk, hclp]
    · intro i hi
      cases i with
      | zero => exact ⟨v, rfl, rfl⟩
      | succ j =>
        obtain ⟨x, hx, hxc⟩ := hmid j (by omega)
        exact ⟨x, by rw [Function.iterate_succ_apply, parT_orig, hp, hx], hxc.trans hclp⟩
theorem inSub_cl {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {v : V} (hv : Reach G M (.orig v)) :
    InSubtree G M par (.orig (cl (h0Adj G M) v)) (.orig v) := by
  obtain ⟨k, hk, -⟩ := chainC hT v hv
  exact ⟨hv, k, hk⟩
theorem inSub_free_eq {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V}
    (hT : IsABT G M par) {u r : V} (hu : IsNeutral M u)
    (h : InSubtree G M par (.orig r) (.orig u)) : r = u := by
  obtain ⟨-, k, hk⟩ := h
  exact ((iter_free hT hu k r hk).2)
section withA
theorem lemmaB {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) (hA : HasAugPath M)
    {par : ExtV V → ExtV V} (hT : IsABT G M par) {r a b : V}
    (hr : cl (h0Adj G M) r = r) (ha' : ¬ InSubtree G M par (.orig r) (.orig a))
    (hb' : InSubtree G M par (.orig r) (.orig b)) (hab : G.Adj a b)
    (ha : Reach G M (.orig a)) (hb : Reach G M (.orig b)) :
    ((2 * ell M + 5 : ℕ) : ℕ∞) ≤ vlevelE G M s(.orig a, .orig b) := by
  by_cases hc : cl (h0Adj G M) a = cl (h0Adj G M) b
  · exfalso
    obtain ⟨kb, hkb, hmid⟩ := chainC hT b hb
    obtain ⟨-, j, hj⟩ := hb'
    have hcr : ∃ m, (parT par)^[m] (.orig (cl (h0Adj G M) b)) = .orig r := by
      rcases le_total j kb with h | h
      · obtain ⟨x, hx, hxc⟩ := hmid j h
        rw [hj] at hx
        cases hx
        exact ⟨0, by rw [← hxc, hr]; rfl⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
        refine ⟨m, ?_⟩
        rw [← hkb, ← Function.iterate_add_apply, add_comm]; exact hj
    obtain ⟨m, hm⟩ := hcr
    obtain ⟨ka, hka, -⟩ := chainC hT a ha
    apply ha'
    refine ⟨ha, m + ka, ?_⟩
    rw [Function.iterate_add_apply, hka, hc, hm]
  · exact lemma_3_13 G M hM hA a b hab ha hb hc
theorem cross_half {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) (hA : HasAugPath M)
    {par : ExtV V → ExtV V} (hT : IsABT G M par) {r a b : V}
    (hr : cl (h0Adj G M) r = r) (hab : G.Adj a b)
    (hor : IsTreeEdge G M par s(.orig a, .orig b) ∨
      vlevelE G M s(.orig a, .orig b) < ((2 * ell M + 5 : ℕ) : ℕ∞))
    (ha : Reach G M (.orig a)) (hb : Reach G M (.orig b))
    (hSa : InSubtree G M par (.orig r) (.orig a))
    (hSb : ¬ InSubtree G M par (.orig r) (.orig b)) :
    (ExtV.orig a : ExtV V) = .orig r ∧ (ExtV.orig b : ExtV V) = par (.orig r) := by
  rcases hor with ⟨v, hvf, hv, he⟩ | hlt
  · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      obtain ⟨-, k, hk⟩ := hSa
      cases k with
      | zero => exact ⟨hk, by rw [h2]; simp at hk; rw [hk]⟩
      | succ k =>
        exfalso; apply hSb
        refine ⟨hb, k, ?_⟩
        rw [Function.iterate_succ_apply, parT_orig, ← h2] at hk; exact hk
    · subst h2
      exfalso; apply hSb
      obtain ⟨-, k, hk⟩ := hSa
      refine ⟨hb, k + 1, ?_⟩
      rw [Function.iterate_succ_apply, parT_orig, ← h1]; exact hk
  · exfalso
    have := lemmaB hM hA hT hr hSb hSa hab.symm hb ha
    rw [Sym2.eq_swap] at this
    exact absurd hlt (not_lt.2 this)
theorem cross_of {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) (hA : HasAugPath M)
    {par : ExtV V → ExtV V} (hT : IsABT G M par) {r a b : V}
    (hr : cl (h0Adj G M) r = r) (hab : G.Adj a b)
    (hor : IsTreeEdge G M par s(.orig a, .orig b) ∨
      vlevelE G M s(.orig a, .orig b) < ((2 * ell M + 5 : ℕ) : ℕ∞))
    (ha : Reach G M (.orig a)) (hb : Reach G M (.orig b)) :
    Cross (InSubtree G M par (.orig r)) (.orig r) (par (.orig r)) (.orig a) (.orig b) := by
  refine ⟨fun h => cross_half hM hA hT hr hab hor ha hb h.1 h.2, fun h => ?_⟩
  have hor' : IsTreeEdge G M par s(.orig b, .orig a) ∨
      vlevelE G M s(.orig b, .orig a) < ((2 * ell M + 5 : ℕ) : ℕ∞) := by
    rw [Sym2.eq_swap]; exact hor
  exact (cross_half hM hA hT hr hab.symm hor' hb ha h.2 h.1).symm
def XRel (G : SimpleGraph V) (M : G.Subgraph) (par : ExtV V → ExtV V) (a b : V) : Prop :=
  G.Adj a b ∧ (IsTreeEdge G M par s(.orig a, .orig b) ∨
    vlevelE G M s(.orig a, .orig b) < ((2 * ell M + 5 : ℕ) : ℕ∞))
theorem XRel.symm {G : SimpleGraph V} {M : G.Subgraph} {par : ExtV V → ExtV V} {a b : V}
    (h : XRel G M par a b) : XRel G M par b a := by
  refine ⟨h.1.symm, ?_⟩
  rw [Sym2.eq_swap]; exact h.2
theorem classLemma {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) (hA : HasAugPath M)
    {par : ExtV V → ExtV V} (hT : IsABT G M par) {u y : V} (hu : IsNeutral M u)
    (l P : List V) (hlh : l.head? = some u) (hll : l.getLast? = some y) (hlnd : l.Nodup)
    (hlsub : ∀ w ∈ l, InSubtree G M par (.orig u) (.orig w))
    (hlch : l.IsChain (XRel G M par))
    (hPh : P.head? = some y) (hPl : P.getLast? = some u)
    (hPR : RespectsPath par (P.map .orig)) (r : V) :
    (∃ w ∈ l, cl (h0Adj G M) w = r) ↔ (∃ w ∈ P, cl (h0Adj G M) w = r) := by
  have hy : Reach G M (.orig y) := (hlsub y (List.mem_of_getLast? hll)).1
  have hreach : ∀ w ∈ l, Reach G M (.orig w) := fun w hw => (hlsub w hw).1
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hlh
  have hclu : cl (h0Adj G M) u = u := cl_of_sink _ (h0_acyc G M) (free_sink hu)
  have hchain : ∀ r : V, cl (h0Adj G M) r = r →
      ((u :: t).map ExtV.orig).IsChain
        (Cross (InSubtree G M par (.orig r)) (.orig r) (par (.orig r))) := by
    intro r hr
    rw [List.isChain_map]
    exact (chain_mem hlch).imp fun a b ⟨⟨hab, hor⟩, ha, hb⟩ =>
      cross_of hM hA hT hr hab hor (hreach a ha) (hreach b hb)
  have hPmem : ∀ w ∈ P, ∃ i, (parT par)^[i] (.orig y) = .orig w := by
    intro w hw
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hw
    exact ⟨i, respect_iter hPR hPh i w hi⟩
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hr : cl (h0Adj G M) (cl (h0Adj G M) w) = cl (h0Adj G M) w :=
      ForgetAlt.Postdom.cl_cl _ (h0_acyc G M) w
    have hSw := inSub_cl hT (hreach w hw)
    by_cases hU : InSubtree G M par (.orig (cl (h0Adj G M) w)) (.orig u)
    · have := inSub_free_eq hT hu hU
      exact ⟨u, List.mem_of_getLast? hPl, by rw [hclu, this]⟩
    · have hwt : w ∈ t := by
        rcases List.mem_cons.1 hw with rfl | h
        · exact absurd hSw hU
        · exact h
      have hSy := cross_out _ _ _ (t.map ExtV.orig) (ExtV.orig u) (by simpa using hchain _ hr)
        (by simpa [List.nodup_map_iff orig_inj] using hlnd) hU
        ⟨ExtV.orig w, List.mem_map_of_mem hwt, hSw⟩ (ExtV.orig y)
        (by rw [← List.map_cons, List.getLast?_map, hll]; rfl)
      obtain ⟨-, j, hj⟩ := hSy
      obtain ⟨kw, hkw⟩ := (hlsub w hw).2
      obtain ⟨kr, hkr⟩ := hSw.2
      rcases anc_total hkr hkw with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h1 : (parT par)^[m + j] (.orig y) = .orig u := by
          rw [Function.iterate_add_apply, hj, hm]
        have hPne : P ≠ [] := by rintro rfl; simp at hPl
        have h2 := respect_iter hPR hPh (P.length - 1) u
          (by rw [← List.getLast?_eq_getElem?]; exact hPl)
        have := iter_unique_free hT hu h1 h2
        have hjl : j < P.length := by
          have := List.length_pos_of_ne_nil hPne; omega
        have h3 := respect_iter hPR hPh j P[j] (List.getElem?_eq_getElem hjl)
        rw [hj] at h3
        exact ⟨P[j], List.getElem_mem hjl, by rw [← ExtV.orig.inj h3]; exact hr⟩
      · exact absurd ⟨(hlsub u List.mem_cons_self).1, m, hm⟩ hU
  · rintro ⟨w, hw, rfl⟩
    have hr : cl (h0Adj G M) (cl (h0Adj G M) w) = cl (h0Adj G M) w :=
      ForgetAlt.Postdom.cl_cl _ (h0_acyc G M) w
    obtain ⟨i, hi⟩ := hPmem w hw
    have hwr : Reach G M (.orig w) := hi ▸ reach_iter hT hy i
    obtain ⟨k, hk, -⟩ := chainC hT w hwr
    have hSy : InSubtree G M par (.orig (cl (h0Adj G M) w)) (.orig y) :=
      ⟨hy, k + i, by rw [Function.iterate_add_apply, hi, hk]⟩
    by_cases hU : InSubtree G M par (.orig (cl (h0Adj G M) w)) (.orig u)
    · have := inSub_free_eq hT hu hU
      exact ⟨u, List.mem_cons_self, by rw [hclu, this]⟩
    · have hyt : y ∈ t := by
        rcases List.mem_cons.1 (List.mem_of_getLast? hll) with h | h
        · rw [← h] at hU; exact absurd hSy hU
        · exact h
      have := cross_enter _ _ _ (t.map ExtV.orig) (ExtV.orig u) (by simpa using hchain _ hr) hU
        ⟨ExtV.orig y, List.mem_map_of_mem hyt, hSy⟩
      obtain ⟨a, ha, hae⟩ := List.mem_map.1 this
      exact ⟨a, List.mem_cons_of_mem _ ha, by rw [ExtV.orig.inj hae]; exact hr⟩
end withA
end ForgetAlt.ST
open BergeMatching.Core
namespace ForgetAlt.ST
open ForgetAlt
variable {V : Type}
def AugSpec (G : SimpleGraph V) (M : G.Subgraph) (par : ExtV V → ExtV V)
    (mie : ExtV V → Sym2 (ExtV V)) (d : List V × List V × V × V) (X : List V) : Prop :=
  IsAugOfDP G M par mie d X ∧ IsSAPSupport M X ∧
    (∀ w ∈ X, ∃ a ∈ dpVerts d, IsNeutral M a ∧ InSubtree G M par (.orig a) (.orig w)) ∧
    ∀ r, (∃ w ∈ X, cl (h0Adj G M) w = r) ↔ (∃ w ∈ dpVerts d, cl (h0Adj G M) w = r)
theorem aug_exists [Finite V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    (hA : HasAugPath M) (d : List V × List V × V × V)
    (hd : IsDoublePathABD G M (InEstar G M) d)
    {par : ExtV V → ExtV V} (hT : IsABT G M par) (hresp : RespectsDP par d)
    {mie : ExtV V → Sym2 (ExtV V)} (hmie : MIEChoice G M par mie) :
    ∃ X : List V, AugSpec G M par mie d X := by
  obtain ⟨P, Q, y, z⟩ := d
  obtain ⟨⟨hcrit, hvol, -⟩, hP, hQ, hdisj⟩ := hd
  obtain ⟨u, hPl, hu⟩ := hP.2.2
  obtain ⟨t, hQl, ht⟩ := hQ.2.2
  have hut : u ≠ t := by
    rintro rfl; exact hdisj (List.mem_of_getLast? hPl) (List.mem_of_getLast? hQl)
  have hyu := inSubtree_of_path hresp.1 (reach_head hP) hP.2.1 hPl
  have hzt := inSubtree_of_path hresp.2 (reach_head hQ) hQ.2.1 hQl
  obtain ⟨X, X₁, X₂, hPC, hSAP, hsplit, hX1l, hX2h, hX1sub, hX2sub, hedges⟩ :=
    lemma_3_9_math G M hM hA par hT mie hmie y z u t hcrit hvol hu ht hut hyu hzt
  refine ⟨X.support, ?_, ⟨u, t, X, hSAP, rfl⟩, ?_, ?_⟩
  · show PCReturns G M par mie (rootFree G M par (.orig y)) (rootFree G M par (.orig z)) .odd
      s(.orig y, .orig z) (X.support.map .orig)
    rw [rootFree_eq hT hu hyu, rootFree_eq hT ht hzt]; exact hPC
  · intro w hw
    rw [hsplit] at hw
    rcases List.mem_append.1 hw with h | h
    · exact ⟨u, List.mem_append_left _ (List.mem_of_getLast? hPl), hu, hX1sub w h⟩
    · exact ⟨t, List.mem_append_right _ (List.mem_of_getLast? hQl), ht, hX2sub w h⟩
  · intro r
    have hnd : (X₁ ++ X₂).Nodup := hsplit ▸ (SimpleGraph.Walk.isPath_def _).1 hSAP.1.1.1
    obtain ⟨hnd1, hnd2, hdis12⟩ := List.nodup_append.1 hnd
    have hX1ne : X₁ ≠ [] := by rintro rfl; simp at hX1l
    have hX2ne : X₂ ≠ [] := by rintro rfl; simp at hX2h
    have hX1h : X₁.head? = some u := by
      rw [← List.head?_append_of_ne_nil X₁ hX1ne, ← hsplit,
        List.head?_eq_head X.support_ne_nil, SimpleGraph.Walk.head_support]
    have hX2l : X₂.getLast? = some t := by
      rw [← List.getLast?_append_of_ne_nil X₁ hX2ne, ← hsplit,
        List.getLast?_eq_getLast X.support_ne_nil, SimpleGraph.Walk.getLast_support]
    have hy1 : y ∈ X₁ := List.mem_of_getLast? hX1l
    have hz2 : z ∈ X₂ := List.mem_of_mem_head? hX2h
    have hch := walk_chain X
    rw [hsplit] at hch
    have hrel : ∀ a b, G.Adj a b → s(a, b) ∈ X.edges → s(a, b) ≠ s(y, z) → XRel G M par a b := by
      intro a b hab he hne
      refine ⟨hab, ?_⟩
      by_cases htr : IsTreeEdge G M par s(.orig a, .orig b)
      · exact Or.inl htr
      · right
        have := hedges _ he hne (by simpa using htr)
        simpa using this
    have ch1 : X₁.IsChain (XRel G M par) :=
      (chain_mem hch.left_of_append).imp fun a b ⟨⟨hab, he⟩, ha, hb⟩ => hrel a b hab he (by
        intro heq
        rcases Sym2.eq_iff.1 heq with ⟨-, rfl⟩ | ⟨rfl, -⟩
        · exact hdis12 _ hb _ hz2 rfl
        · exact hdis12 _ ha _ hz2 rfl)
    have ch2 : X₂.IsChain (XRel G M par) :=
      (chain_mem hch.right_of_append).imp fun a b ⟨⟨hab, he⟩, ha, hb⟩ => hrel a b hab he (by
        intro heq
        rcases Sym2.eq_iff.1 heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact hdis12 _ hy1 _ ha rfl
        · exact hdis12 _ hy1 _ hb rfl)
    have h1 := classLemma hM hA hT hu X₁ P hX1h hX1l hnd1 hX1sub ch1 hP.2.1 hPl hresp.1 r
    have h2 := classLemma hM hA hT ht X₂.reverse Q (by simp [hX2l]) (by simp [hX2h])
      (List.nodup_reverse.2 hnd2) (fun w hw => hX2sub w (List.mem_reverse.1 hw))
      (List.isChain_reverse.2 (ch2.imp fun _ _ h => h.symm)) hQ.2.1 hQl hresp.2 r
    show (∃ w ∈ X.support, cl (h0Adj G M) w = r) ↔ (∃ w ∈ P ++ Q, cl (h0Adj G M) w = r)
    rw [hsplit]
    constructor
    · rintro ⟨w, hw, hc⟩
      rcases List.mem_append.1 hw with h | h
      · obtain ⟨w', hw', hc'⟩ := h1.1 ⟨w, h, hc⟩
        exact ⟨w', List.mem_append_left _ hw', hc'⟩
      · obtain ⟨w', hw', hc'⟩ := h2.1 ⟨w, List.mem_reverse.2 h, hc⟩
        exact ⟨w', List.mem_append_right _ hw', hc'⟩
    · rintro ⟨w, hw, hc⟩
      rcases List.mem_append.1 hw with h | h
      · obtain ⟨w', hw', hc'⟩ := h1.2 ⟨w, h, hc⟩
        exact ⟨w', List.mem_append_left _ hw', hc'⟩
      · obtain ⟨w', hw', hc'⟩ := h2.2 ⟨w, h, hc⟩
        exact ⟨w', List.mem_append_right _ (List.mem_reverse.1 hw'), hc'⟩
theorem sol_3_17 {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (hA : HasAugPath M) (d : List V × List V × V × V) (hd : IsDoublePathABD G M (InEstar G M) d)
    (par : ExtV V → ExtV V) (hT : IsABT G M par) (hresp : RespectsDP par d)
    (mie : ExtV V → Sym2 (ExtV V)) (hmie : MIEChoice G M par mie) (L : List (ExtV V))
    (hL : PCReturns G M par mie (rootFree G M par (.orig d.2.2.1)) (rootFree G M par (.orig d.2.2.2))
      .odd s(.orig d.2.2.1, .orig d.2.2.2) L) (r : V) :
    (∃ w : V, ExtV.orig w ∈ L ∧ cl (h0Adj G M) w = r) ↔
      (∃ w ∈ dpVerts d, cl (h0Adj G M) w = r) := by
  obtain ⟨X, hAug, -, -, hcls⟩ := aug_exists hM hA d hd hT hresp hmie
  obtain ⟨f1, h1⟩ := hL
  obtain ⟨f2, h2⟩ := hAug
  have hLX : L = X.map ExtV.orig := Option.some.inj
    ((h1 (max f1 f2) (le_max_left _ _)).symm.trans (h2 _ (le_max_right _ _)))
  rw [← hcls r, hLX]
  simp only [List.mem_map_of_injective orig_inj]
theorem sol_3_18 {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (hA : HasAugPath M) (D : List (List V × List V × V × V))
    (hD : IsDisjointDPFamilyABD G M (InEstar G M) D) :
    (∃ par, IsABT G M par ∧ ∀ d ∈ D, RespectsDP par d) ∧
    ∀ par : ExtV V → ExtV V, IsABT G M par → (∀ d ∈ D, RespectsDP par d) →
      ∀ mie : ExtV V → Sym2 (ExtV V), MIEChoice G M par mie →
        ∃ A : List (List V), IsAugOf G M par mie D A ∧ IsDisjointSAPFamily M A ∧
          (IsMaximalDPFamilyABD G M (InEstar G M) D → IsMaximalSAPFamily M A) := by
  classical
  refine ⟨?_, ?_⟩
  · have hmem : ∀ l ∈ D.flatMap (fun d => [d.1, d.2.1]),
        ∃ d ∈ D, l = d.1 ∨ l = d.2.1 := by
      intro l hl
      obtain ⟨d, hd, hl⟩ := List.mem_flatMap.1 hl
      exact ⟨d, hd, by simpa using hl⟩
    obtain ⟨par, hT, hresp⟩ := exists_ABT_respecting G M (D.flatMap fun d => [d.1, d.2.1])
      (by
        intro l hl
        obtain ⟨d, hd, rfl | rfl⟩ := hmem l hl
        · exact (hD.1 d hd).2.1.1.2.1
        · exact (hD.1 d hd).2.2.1.1.2.1)
      (by
        intro l hl
        obtain ⟨d, hd, rfl | rfl⟩ := hmem l hl
        · exact (hD.1 d hd).2.1.1.2.2
        · exact (hD.1 d hd).2.2.1.1.2.2)
      (List.pairwise_flatMap.2 ⟨fun d hd => by simpa using (hD.1 d hd).2.2.2,
        hD.2.imp fun {d d'} h x hx y hy a hax hay => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
          apply h
          · rcases hx with rfl | rfl
            · exact List.mem_append_left _ hax
            · exact List.mem_append_right _ hax
          · rcases hy with rfl | rfl
            · exact List.mem_append_left _ hay
            · exact List.mem_append_right _ hay⟩)
    exact ⟨par, hT, fun d hd => ⟨hresp _ (List.mem_flatMap.2 ⟨d, hd, by simp⟩),
      hresp _ (List.mem_flatMap.2 ⟨d, hd, by simp⟩)⟩⟩
  · intro par hT hresp mie hmie
    have hspec : ∀ d ∈ D, ∃ X : List V, AugSpec G M par mie d X := fun d hd =>
      aug_exists hM hA d (hD.1 d hd) hT (hresp d hd) hmie
    let F : (List V × List V × V × V) → List V := fun d =>
      if h : ∃ X, AugSpec G M par mie d X then h.choose else []
    have hF : ∀ d ∈ D, AugSpec G M par mie d (F d) := fun d hd => by
      simp only [F, dif_pos (hspec d hd)]; exact (hspec d hd).choose_spec
    have hdis : IsDisjointSAPFamily M (D.map F) := by
      refine ⟨?_, ?_⟩
      · intro l hl
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hl
        exact (hF d hd).2.1
      · refine List.pairwise_map.2 (hD.2.imp_of_mem fun {d d'} hd hd' h => ?_)
        intro w hw hw'
        obtain ⟨a, ha, hau, haw⟩ := (hF d hd).2.2.1 w hw
        obtain ⟨b, hb, hbu, hbw⟩ := (hF d' hd').2.2.1 w hw'
        have := free_root_unique hT hau hbu haw hbw
        subst this
        exact h ha hb
    refine ⟨D.map F, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun d hd => (hF d hd).1),
      hdis, fun hmax => ⟨hdis, ?_⟩⟩
    intro u v p hp
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨i, y, z, -, -, -, -, Y, Z, hYZ, -, -, hcl⟩, hii⟩ := lemma_3_16 G M hM p hp
    obtain ⟨d', hd', hnd'⟩ := hmax.2 _ hYZ
    obtain ⟨w, hw1, hw2⟩ : ∃ w, w ∈ Y ++ Z ∧ w ∈ dpVerts d' := by
      by_contra hc
      push Not at hc
      exact hnd' fun w h1 h2 => hc w h1 h2
    obtain ⟨w', hw', hcw⟩ := hcl w hw1
    have h1 : ∃ x ∈ F d', cl (h0Adj G M) x = cl (h0Adj G M) w :=
      ((hF d' hd').2.2.2 (cl (h0Adj G M) w)).2 ⟨w, hw2, rfl⟩
    obtain ⟨u', v', X', hX', hXs⟩ := (hF d' hd').2.1
    obtain ⟨hr1, -⟩ := (lemma_3_16 G M hM X' hX').2 (cl (h0Adj G M) w) (by rw [hXs]; exact h1)
    obtain ⟨hr2, -⟩ := hii (cl (h0Adj G M) w) ⟨w', hw', hcw.symm⟩
    exact hcon (F d') (List.mem_map_of_mem hd') hr2 (hXs ▸ hr1)
end ForgetAlt.ST
open ForgetAlt BergeMatching.Core
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (hA : HasAugPath M) (D : List (List V × List V × V × V))
    (hD : IsDisjointDPFamilyABD G M (InEstar G M) D) :
    (∃ par, IsABT G M par ∧ ∀ d ∈ D, RespectsDP par d) ∧
    ∀ par : ExtV V → ExtV V, IsABT G M par → (∀ d ∈ D, RespectsDP par d) →
      ∀ mie : ExtV V → Sym2 (ExtV V), MIEChoice G M par mie →
        ∃ A : List (List V), IsAugOf G M par mie D A ∧ IsDisjointSAPFamily M A ∧
          (IsMaximalDPFamilyABD G M (InEstar G M) D → IsMaximalSAPFamily M A) :=
  ForgetAlt.ST.sol_3_18 G M hM hA D hD
