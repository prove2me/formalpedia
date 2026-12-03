-- Prove2me | solution 1 for P7ThreeColor.Lemma11.display_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:32:29.343146+00:00
-- url     : https://prove2.me/submissions/7549a17e-b8a3-42fb-87a8-f92a68c94a96

import Mathlib
import Definitions.hex_dd.hex_d5.Def_P7ThreeColor_Lemma11_Seed
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

namespace P7D1

variable {V : Type*} (G : SimpleGraph V)

/-- A walk from `v` to `w`, as a vertex list, all of whose vertices satisfy `T`. -/
def Good (T : V → Prop) (v w : V) (p : List V) : Prop :=
  p.IsChain G.Adj ∧ p.head? = some v ∧ p.getLast? = some w ∧ ∀ x ∈ p, T x

variable {G}

lemma cut_chord {T : V → Prop} {v w : V} {p : List V} (hp : Good G T v w p) {i j : ℕ}
    (hij : i + 2 ≤ j) (hj : j < p.length) (hadj : G.Adj p[i] p[j]) :
    ∃ q, Good G T v w q ∧ q.length < p.length := by
  obtain ⟨hc, hh, hl, hT⟩ := hp
  refine ⟨p.take (i+1) ++ p.drop j, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply List.IsChain.append (hc.take _) (hc.drop _)
    intro x hx y hy
    rw [List.getLast?_take] at hx
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hx
    rw [List.getElem?_eq_getElem (by omega)] at hx
    rw [List.head?_drop, List.getElem?_eq_getElem hj] at hy
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy; exact hadj
  · rw [List.head?_append, List.head?_take]; simp [hh]
  · rw [List.getLast?_append, List.getLast?_drop, if_neg (by omega), hl]; rfl
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hT x (List.mem_of_mem_take h)
    · exact hT x (List.mem_of_mem_drop h)
  · simp; omega

lemma cut_dup {T : V → Prop} {v w : V} {p : List V} (hp : Good G T v w p) {i j : ℕ}
    (hij : i < j) (hj : j < p.length) (heq : p[i] = p[j]) :
    ∃ q, Good G T v w q ∧ q.length < p.length := by
  obtain ⟨hc, hh, hl, hT⟩ := hp
  refine ⟨p.take i ++ p.drop j, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply List.IsChain.append (hc.take _) (hc.drop _)
    intro x hx y hy
    rw [List.getLast?_take] at hx
    split_ifs at hx with h0
    · simp at hx
    rw [List.getElem?_eq_getElem (by omega)] at hx
    rw [List.head?_drop, List.getElem?_eq_getElem hj] at hy
    simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    rw [← heq]
    have := List.isChain_iff_getElem.1 hc (i-1) (by omega)
    simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] using this
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      rw [List.take_zero, List.nil_append, List.head?_drop, List.getElem?_eq_getElem hj, ← heq,
        ← hh, List.head?_eq_getElem?, List.getElem?_eq_getElem]
    · rw [List.head?_append, List.head?_take, if_neg (by omega)]; simp [hh]
  · rw [List.getLast?_append, List.getLast?_drop, if_neg (by omega), hl]; rfl
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hT x (List.mem_of_mem_take h)
    · exact hT x (List.mem_of_mem_drop h)
  · simp; omega

open StrongPerfectGraph.Main in
lemma minimal_induced {T : V → Prop} {v w : V} {p : List V} (hp : Good G T v w p)
    (hmin : ∀ q, Good G T v w q → p.length ≤ q.length) : IsInducedPath G p := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst h; simp [Good] at hp
  · rw [List.nodup_iff_injective_get]
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · obtain ⟨q, hq, hlt⟩ := cut_dup hp h b.2 (by simpa using hab)
      exact absurd (hmin q hq) (by omega)
    · obtain ⟨q, hq, hlt⟩ := cut_dup hp h a.2 (by simpa using hab.symm)
      exact absurd (hmin q hq) (by omega)
  · intro a b
    constructor
    · intro hadj
      by_contra hno
      push Not at hno
      have hab : a.val ≠ b.val := fun h => by
        have : a = b := Fin.ext h
        subst this; exact G.irrefl hadj
      rcases lt_or_gt_of_ne hab with h | h
      · obtain ⟨q, hq, hlt⟩ := cut_chord hp (i := a) (j := b) (by omega) b.2 (by simpa using hadj)
        exact absurd (hmin q hq) (by omega)
      · obtain ⟨q, hq, hlt⟩ := cut_chord hp (i := b) (j := a) (by omega) a.2
          (by simpa using hadj.symm)
        exact absurd (hmin q hq) (by omega)
    · rintro (h | h)
      · have := List.isChain_iff_getElem.1 hp.1 a (by omega)
        simpa [h] using this
      · have := List.isChain_iff_getElem.1 hp.1 b (by omega)
        simpa [h] using (this.symm)

end P7D1

open StrongPerfectGraph.Main in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : V → Finset (Fin 3)) (S : Finset V) (hS : P7ThreeColor.Lemma11.IsSeed G L S)
    (v w : V) (hv : v ∈ P7ThreeColor.Seed.nbhd G S) (hw : w ∈ P7ThreeColor.Seed.nbhd G S)
    (hvw : v ≠ w) (hnadj : ¬ G.Adj v w) :
    ∃ p : List V, IsInducedPath G p ∧ p.head? = some v ∧ p.getLast? = some w ∧
      3 ≤ p.length ∧ ∀ z ∈ p.tail.dropLast, z ∈ S := by
  classical
  let T : V → Prop := fun x => x = v ∨ x = w ∨ x ∈ S
  have hex : ∃ n, ∃ p : List V, P7D1.Good G T v w p ∧ p.length = n := by
    simp only [P7ThreeColor.Seed.nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
    obtain ⟨hvS, s1, hs1, hvs1⟩ := hv
    obtain ⟨hwS, s2, hs2, hws2⟩ := hw
    obtain ⟨q⟩ := hS.connected ⟨s1, hs1⟩ ⟨s2, hs2⟩
    have hl0 : q.support.map Subtype.val ≠ [] := by
      rw [Ne, List.map_eq_nil_iff]; exact q.support_ne_nil
    have hhead : (q.support.map Subtype.val).head? = some s1 := by
      rw [List.head?_map, List.head?_eq_some_head q.support_ne_nil, q.head_support]; rfl
    have hlast : (q.support.map Subtype.val).getLast? = some s2 := by
      rw [List.getLast?_map, List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]; rfl
    have hq : (q.support.map Subtype.val).IsChain G.Adj :=
      (List.isChain_map Subtype.val).2 q.isChain_adj_support
    have hmemS : ∀ x ∈ q.support.map Subtype.val, x ∈ S := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact y.2
    generalize q.support.map Subtype.val = l at hl0 hhead hlast hq hmemS
    refine ⟨_, v :: (l ++ [w]), ⟨?_, rfl, ?_, ?_⟩, rfl⟩
    · refine List.isChain_cons.2 ⟨?_, hq.append (by simp) ?_⟩
      · intro y hy
        rw [List.head?_append, hhead] at hy
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
        subst hy; exact hvs1
      · intro x hx y hy
        rw [hlast] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy; exact hws2.symm
    · rw [List.getLast?_cons, List.getLast?_append]; simp
    · intro x hx
      rcases List.mem_cons.1 hx with h | h
      · exact Or.inl h
      rcases List.mem_append.1 h with h | h
      · exact Or.inr (Or.inr (hmemS x h))
      · exact Or.inr (Or.inl (List.mem_singleton.1 h))
  obtain ⟨p, hp, hpn⟩ := Nat.find_spec hex
  have hmin : ∀ q, P7D1.Good G T v w q → p.length ≤ q.length := by
    intro q hq
    rw [hpn]; exact Nat.find_min' hex ⟨q, hq, rfl⟩
  have hind := P7D1.minimal_induced hp hmin
  obtain ⟨hc, hh, hl, hT⟩ := hp
  refine ⟨p, hind, hh, hl, ?_, ?_⟩
  · rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp at hh
    · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
      exact absurd (hh.symm.trans hl) hvw
    · simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some.injEq] at hh hl
      subst hh hl
      exact absurd (List.isChain_pair.1 hc) hnadj
    · simp
  · intro z hz
    rcases p with _ | ⟨a, t⟩
    · simp at hz
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [List.tail_cons] at hz
    have hnd := hind.2.1
    rw [List.nodup_cons] at hnd
    have htne : t ≠ [] := by rintro rfl; simp at hz
    have hlw : t.getLast htne = w := by
      rw [List.getLast?_eq_some_getLast (by simp), List.getLast_cons htne] at hl
      exact Option.some.inj hl
    have h2 := hnd.2
    rw [← List.dropLast_append_getLast htne, hlw, List.nodup_append] at h2
    have hzt : z ∈ t := List.mem_of_mem_dropLast hz
    rcases hT z (List.mem_cons_of_mem _ hzt) with h | h | h
    · subst h; exact absurd hzt hnd.1
    · exact absurd h (h2.2.2 z hz w (by simp))
    · exact h
