-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_descriptor_lce
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T10:36:21.858009+00:00
-- url     : https://prove2.me/submissions/882412b4-ed63-4404-9c78-6df27cc4b107

import Definitions.hex_37.hex_17.Def_DynApproxIdx_Main_StaticDescriptorWalk
set_option autoImplicit false
namespace DynApproxIdx.Main.ErrataCosts

theorem Seg.word_cut_walk (src : ℕ → List ℕ) (s : Seg) (d : ℕ) (h : d < s.len src) :
    (s.cut d).word src = (s.word src).take d := by
  cases s with
  | span g o l =>
    simp only [Seg.len, Seg.word, Seg.cut, List.length_take, List.length_drop] at h ⊢
    rw [List.take_take]
    congr 1
    omega
  | lit a =>
    simp only [Seg.len, Seg.word, List.length_singleton] at h
    have : d = 0 := by omega
    subst this
    simp [Seg.cut, Seg.word]

theorem Seg.word_rest_walk (src : ℕ → List ℕ) (s : Seg) (d : ℕ) (h : d < s.len src) :
    (s.rest d).word src = (s.word src).drop d := by
  cases s with
  | span g o l =>
    simp only [Seg.len, Seg.word, Seg.rest, List.length_take, List.length_drop] at h ⊢
    rw [List.drop_take, List.drop_drop]
    all_goals (first | rfl | (congr 2; omega) | simp [Nat.add_comm])
  | lit a =>
    simp only [Seg.len, Seg.word, List.length_singleton] at h
    have : d = 0 := by omega
    subst this
    simp [Seg.rest, Seg.word]


end DynApproxIdx.Main.ErrataCosts
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataDivergence

theorem lcp_nil_left (v : Word) : lcp [] v = 0 := by
  cases v <;> first | rfl | simp [lcp]

theorem lcp_nil_right (u : Word) : lcp u [] = 0 := by
  cases u <;> first | rfl | simp [lcp]

theorem lcp_cons_cons (x y : ℕ) (xs ys : Word) :
    lcp (x :: xs) (y :: ys) = if x = y then 1 + lcp xs ys else 0 := by
  first | rfl | simp [lcp]

theorem lcp_le_left : ∀ u v : Word, lcp u v ≤ u.length
  | [], v => by rw [lcp_nil_left]; exact Nat.zero_le _
  | x :: xs, [] => by rw [lcp_nil_right]; exact Nat.zero_le _
  | x :: xs, y :: ys => by
    rw [lcp_cons_cons]
    have ih := lcp_le_left xs ys
    split_ifs
    · simp only [List.length_cons]; omega
    · exact Nat.zero_le _

theorem lcp_le_right : ∀ u v : Word, lcp u v ≤ v.length
  | [], v => by rw [lcp_nil_left]; exact Nat.zero_le _
  | x :: xs, [] => by rw [lcp_nil_right]; exact Nat.zero_le _
  | x :: xs, y :: ys => by
    rw [lcp_cons_cons]
    have ih := lcp_le_right xs ys
    split_ifs
    · simp only [List.length_cons]; omega
    · exact Nat.zero_le _

theorem lcp_comm : ∀ u v : Word, lcp u v = lcp v u
  | [], v => by rw [lcp_nil_left, lcp_nil_right]
  | x :: xs, [] => by rw [lcp_nil_right, lcp_nil_left]
  | x :: xs, y :: ys => by
    rw [lcp_cons_cons x y xs ys, lcp_cons_cons y x ys xs, lcp_comm xs ys]
    by_cases h : x = y
    · subst h; simp
    · have h' : ¬ y = x := fun e => h e.symm
      simp [h, h']

theorem lcp_self : ∀ u : Word, lcp u u = u.length
  | [] => by simp [lcp_nil_left]
  | x :: xs => by
    rw [lcp_cons_cons, if_pos rfl, lcp_self xs]
    simp only [List.length_cons]; omega

theorem lcp_eq_length_iff : ∀ u v : Word, lcp u v = u.length ↔ List.IsPrefix u v
  | [], v => by
    rw [lcp_nil_left]
    exact ⟨fun _ => List.nil_prefix, fun _ => rfl⟩
  | x :: xs, [] => by
    rw [lcp_nil_right]
    constructor
    · intro h; simp at h
    · intro h
      obtain ⟨t, ht⟩ := h
      simp at ht
  | x :: xs, y :: ys => by
    rw [lcp_cons_cons, List.cons_prefix_cons]
    have ih := lcp_eq_length_iff xs ys
    by_cases h : x = y
    · rw [if_pos h]
      constructor
      · intro hh
        refine ⟨h, ih.mp ?_⟩
        simp only [List.length_cons] at hh
        omega
      · rintro ⟨_, hp⟩
        have := ih.mpr hp
        simp only [List.length_cons]
        omega
    · rw [if_neg h]
      constructor
      · intro hh; simp at hh
      · rintro ⟨hh, _⟩; exact absurd hh h

theorem lcp_append_of_lt : ∀ (u v w : Word), lcp u v < u.length → lcp (u ++ w) v = lcp u v
  | [], v, w, h => by rw [lcp_nil_left] at h; simp at h
  | x :: xs, [], w, _ => by
    rw [List.cons_append, lcp_nil_right, lcp_nil_right]
  | x :: xs, y :: ys, w, h => by
    rw [List.cons_append, lcp_cons_cons x y (xs ++ w) ys, lcp_cons_cons x y xs ys]
    rw [lcp_cons_cons x y xs ys] at h
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos hxy]
      rw [if_pos hxy] at h
      have h' : lcp xs ys < xs.length := by simp only [List.length_cons] at h; omega
      rw [lcp_append_of_lt xs ys w h']
    · rw [if_neg hxy, if_neg hxy]

theorem lcp_append_right_of_lt (u v w : Word) (h : lcp u v < v.length) :
    lcp u (v ++ w) = lcp u v := by
  have h' : lcp v u < v.length := by rw [lcp_comm v u]; exact h
  rw [lcp_comm u (v ++ w), lcp_append_of_lt v u w h']
  exact lcp_comm v u

theorem lcp_append_of_eq : ∀ (u v w : Word), lcp u v = u.length →
    lcp (u ++ w) v = u.length + lcp w (v.drop u.length)
  | [], v, w, _ => by simp
  | x :: xs, [], w, h => by
    rw [lcp_nil_right] at h; simp at h
  | x :: xs, y :: ys, w, h => by
    rw [lcp_cons_cons x y xs ys] at h
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl] at h
      have h' : lcp xs ys = xs.length := by simp only [List.length_cons] at h; omega
      have e1 : lcp (x :: (xs ++ w)) (x :: ys) = 1 + lcp (xs ++ w) ys := by
        rw [lcp_cons_cons, if_pos rfl]
      rw [List.cons_append, e1, lcp_append_of_eq xs ys w h']
      simp only [List.length_cons, List.drop_succ_cons]
      omega
    · rw [if_neg hxy] at h; simp at h

theorem lcp_append_right_of_eq (u v w : Word) (h : lcp u v = v.length) :
    lcp u (v ++ w) = v.length + lcp (u.drop v.length) w := by
  have h' : lcp v u = v.length := by rw [lcp_comm v u]; exact h
  rw [lcp_comm u (v ++ w), lcp_append_of_eq v u w h']
  rw [lcp_comm w (u.drop v.length)]

theorem lcp_take_take : ∀ (a b : Word) (n n' : ℕ),
    lcp (a.take n) (b.take n') = min (min n n') (lcp a b)
  | [], b, n, n' => by
    simp only [List.take_nil, lcp_nil_left] <;> omega
  | x :: xs, [], n, n' => by
    simp only [List.take_nil, lcp_nil_right] <;> omega
  | x :: xs, y :: ys, 0, n' => by
    simp only [List.take_zero, lcp_nil_left] <;> omega
  | x :: xs, y :: ys, n + 1, 0 => by
    simp only [List.take_zero, lcp_nil_right] <;> omega
  | x :: xs, y :: ys, n + 1, n' + 1 => by
    rw [List.take_succ_cons, List.take_succ_cons, lcp_cons_cons x y (xs.take n) (ys.take n'),
      lcp_cons_cons x y xs ys, lcp_take_take xs ys n n']
    split_ifs <;> omega

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

namespace Cost
end Cost

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.ErrataCosts

end DynApproxIdx.Main.ErrataCosts

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

theorem Desc.valid_nil (src : ℕ → List ℕ) : Desc.Valid src ([] : Desc) := by
  intro s hs
  simp at hs

theorem Desc.valid_cons (src : ℕ → List ℕ) (s : Seg) (D : Desc) :
    Desc.Valid src (s :: D) ↔ s.Valid src ∧ D.Valid src := by
  constructor
  · intro h
    exact ⟨h s (by simp), fun t ht => h t (by simp [ht])⟩
  · rintro ⟨h1, h2⟩ t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h1
    · exact h2 t ht

theorem Desc.word_nil (src : ℕ → List ℕ) : Desc.word src ([] : Desc) = [] := by
  simp [Desc.word]

theorem Desc.word_cons (src : ℕ → List ℕ) (s : Seg) (D : Desc) :
    Desc.word src (s :: D) = s.word src ++ Desc.word src D := by
  simp [Desc.word]

theorem Seg.word_length (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) :
    (s.word src).length = s.n := by
  cases s with
  | span h o l =>
    simp only [Seg.Valid] at hv
    simp only [Seg.word, Seg.n, List.length_take, List.length_drop]
    omega
  | lit a => simp [Seg.word, Seg.n]

theorem Seg.len_eq_n (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) : s.len src = s.n :=
  Seg.word_length src s hv

theorem Seg.word_empty (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) (h0 : s.n = 0) :
    s.word src = [] := by
  have hl := Seg.word_length src s hv
  rw [h0] at hl
  exact List.eq_nil_of_length_eq_zero hl

theorem Desc.word_length (src : ℕ → List ℕ) :
    ∀ D : Desc, D.Valid src → (D.word src).length = D.total
  | [], _ => by simp [Desc.word, Desc.total]
  | s :: D, hv => by
    have hs : s.Valid src := ((Desc.valid_cons src s D).1 hv).1
    have hD : Desc.Valid src D := ((Desc.valid_cons src s D).1 hv).2
    have ih := Desc.word_length src D hD
    rw [Desc.word_cons, List.length_append, Seg.word_length src s hs, ih]
    simp [Desc.total]

theorem Seg.Valid.cut (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) (d : ℕ) (hd : d ≤ s.n) :
    (Seg.cut d s).Valid src := by
  cases s with
  | span h o l =>
    simp only [Seg.Valid] at hv
    simp only [Seg.n] at hd
    simp only [Seg.cut, Seg.Valid]
    omega
  | lit a =>
    simp only [Seg.cut]
    split_ifs
    · simp [Seg.Valid]
    · simp [Seg.Valid]

theorem Seg.Valid.rest (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) (d : ℕ) (hd : d ≤ s.n) :
    (Seg.rest d s).Valid src := by
  cases s with
  | span h o l =>
    simp only [Seg.Valid] at hv
    simp only [Seg.n] at hd
    simp only [Seg.rest, Seg.Valid]
    omega
  | lit a => simp [Seg.rest, Seg.Valid]

theorem Seg.n_rest (s : Seg) (d : ℕ) (hd : d < s.n) : (Seg.rest d s).n = s.n - d := by
  cases s with
  | span h o l => simp [Seg.rest, Seg.n]
  | lit a =>
    simp only [Seg.n] at hd
    have h0 : d = 0 := by omega
    subst h0
    simp [Seg.rest, Seg.n]

theorem Seg.n_cut (s : Seg) (d : ℕ) (hd : d < s.n) : (Seg.cut d s).n = d := by
  cases s with
  | span h o l => simp [Seg.cut, Seg.n]
  | lit a =>
    simp only [Seg.n] at hd
    have h0 : d = 0 := by omega
    subst h0
    simp [Seg.cut, Seg.n]

theorem Seg.word_rest_valid (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) (d : ℕ)
    (hd : d < s.n) : (Seg.rest d s).word src = (s.word src).drop d :=
  Seg.word_rest_walk src s d (by rw [Seg.len_eq_n src s hv]; exact hd)

theorem Seg.word_cut_valid (src : ℕ → List ℕ) (s : Seg) (hv : s.Valid src) (d : ℕ)
    (hd : d < s.n) : (Seg.cut d s).word src = (s.word src).take d :=
  Seg.word_cut_walk src s d (by rw [Seg.len_eq_n src s hv]; exact hd)

theorem span_resolve_word (w : List ℕ) (o l : ℕ) :
    (w.drop (min o w.length)).take (min l (w.length - o)) = (w.drop o).take l := by
  by_cases ho : o ≤ w.length
  · have e : min o w.length = o := by omega
    rw [e]
    by_cases hl : l ≤ w.length - o
    · have e2 : min l (w.length - o) = l := by omega
      rw [e2]
    · have e2 : min l (w.length - o) = w.length - o := by omega
      have h1 : (w.drop o).take (w.length - o) = w.drop o :=
        List.take_of_length_le (by simp)
      have h2 : (w.drop o).take l = w.drop o :=
        List.take_of_length_le (by rw [List.length_drop]; omega)
      rw [e2, h1, h2]
  · have e : min o w.length = w.length := by omega
    have e2 : min l (w.length - o) = 0 := by omega
    have h3 : w.drop w.length = [] := List.drop_eq_nil_of_le (Nat.le_refl _)
    have h4 : w.drop o = [] := List.drop_eq_nil_of_le (by omega)
    simp [e, e2, h3, h4]

theorem Seg.resolve_word (src : ℕ → List ℕ) (s : Seg) :
    (Seg.resolve src s).word src = s.word src := by
  cases s with
  | span h o l =>
    simp only [Seg.resolve, Seg.word]
    exact span_resolve_word (src h) o l
  | lit a => simp [Seg.resolve]

theorem Seg.resolve_valid (src : ℕ → List ℕ) (s : Seg) : (Seg.resolve src s).Valid src := by
  cases s with
  | span h o l =>
    simp only [Seg.resolve, Seg.Valid]
    omega
  | lit a => simp [Seg.resolve, Seg.Valid]

theorem resolve_valid (src : ℕ → List ℕ) (D : Desc) : Desc.Valid src (Desc.resolve src D) := by
  intro s hs
  unfold Desc.resolve at hs
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs
  exact Seg.resolve_valid src a

theorem resolve_word (src : ℕ → List ℕ) : ∀ D : Desc,
    Desc.word src (Desc.resolve src D) = Desc.word src D
  | [] => by simp [Desc.resolve, Desc.word]
  | s :: D => by
    have ih := resolve_word src D
    have e : Desc.resolve src (s :: D) = Seg.resolve src s :: Desc.resolve src D := rfl
    rw [e, Desc.word_cons, Desc.word_cons, Seg.resolve_word, ih]

theorem resolve_length (src : ℕ → List ℕ) (D : Desc) :
    (Desc.resolve src D).length = D.length := by
  unfold Desc.resolve
  exact List.length_map _

theorem resolveCost_le : ∀ D : Desc,
    (Desc.resolveCost D).len ≤ D.length ∧ (Desc.resolveCost D).lce = 0 ∧
    (Desc.resolveCost D).letter = 0 ∧ (Desc.resolveCost D).iter = 0 ∧
    (Desc.resolveCost D).outer = 0
  | [] => by simp [Desc.resolveCost, Cost.zero]
  | s :: D => by
    have ih := resolveCost_le D
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    cases s with
    | span h o l =>
      simp only [Desc.resolveCost, Seg.resolveCost, Cost.add, Cost.oneLen, Cost.zero,
        List.length_cons]
      omega
    | lit a =>
      simp only [Desc.resolveCost, Seg.resolveCost, Cost.add, Cost.oneLen, Cost.zero,
        List.length_cons]
      omega

theorem segLce_cost (src : ℕ → List ℕ) (s t : Seg) (m : ℕ) :
    (segLce src s t m).2.lce + (segLce src s t m).2.letter ≤ 1 ∧
    (segLce src s t m).2.len = 0 ∧ (segLce src s t m).2.iter = 0 ∧
    (segLce src s t m).2.outer = 0 := by
  cases s <;> cases t <;> simp [segLce, Cost.oneLce, Cost.oneLetter, Cost.zero]

theorem span_head (src : ℕ → List ℕ) (h o l : ℕ) (hv : o + l ≤ (src h).length) (hl : l ≠ 0) :
    ∃ x R, Seg.word src (Seg.span h o l) = x :: R ∧ pletter src h o = x := by
  have hlen : o < (src h).length := by omega
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  refine ⟨(src h)[o], ((src h).drop (o + 1)).take l', ?_, ?_⟩
  · simp only [Seg.word]
    rw [List.drop_eq_getElem_cons hlen, List.take_succ_cons]
  · simp [pletter, List.getElem?_eq_getElem hlen]

theorem segLce_val (src : ℕ → List ℕ) (s t : Seg) (hs : s.Valid src) (ht : t.Valid src)
    (hs0 : s.n ≠ 0) (ht0 : t.n ≠ 0) :
    (segLce src s t (min s.n t.n)).1 = lcp (s.word src) (t.word src) := by
  cases s with
  | span h o l =>
    cases t with
    | span h' o' l' =>
      simp only [segLce, Seg.n, Seg.word]
      rw [lcp_take_take] <;> first | rfl | simp [plce]
    | lit a =>
      have hl : l ≠ 0 := hs0
      have hv : o + l ≤ (src h).length := hs
      obtain ⟨x, R, hw, hp⟩ := span_head src h o l hv hl
      have e : lcp (Seg.word src (Seg.span h o l)) (Seg.word src (Seg.lit a)) =
          if x = a then 1 else 0 := by
        rw [hw]
        simp only [Seg.word]
        rw [lcp_cons_cons, lcp_nil_right] <;> simp
      rw [e]
      simp only [segLce, Seg.n, hp]
      split_ifs <;> omega
  | lit a =>
    cases t with
    | span h' o' l' =>
      have hl : l' ≠ 0 := ht0
      have hv : o' + l' ≤ (src h').length := ht
      obtain ⟨x, R, hw, hp⟩ := span_head src h' o' l' hv hl
      have e : lcp (Seg.word src (Seg.lit a)) (Seg.word src (Seg.span h' o' l')) =
          if x = a then 1 else 0 := by
        rw [hw]
        simp only [Seg.word]
        rw [lcp_comm, lcp_cons_cons, lcp_nil_right] <;> simp
      rw [e]
      simp only [segLce, Seg.n, hp]
      split_ifs <;> omega
    | lit b =>
      simp only [segLce, Seg.n, Seg.word]
      rw [lcp_cons_cons, lcp_nil_left] <;> split_ifs <;> omega

theorem segLce_spec (src : ℕ → List ℕ) (s t : Seg) (hs : s.Valid src) (ht : t.Valid src)
    (hs0 : s.n ≠ 0) (ht0 : t.n ≠ 0) :
    (segLce src s t (min s.n t.n)).1 = lcp (s.word src) (t.word src) ∧
    (segLce src s t (min s.n t.n)).1 ≤ min s.n t.n := by
  have hv := segLce_val src s t hs ht hs0 ht0
  refine ⟨hv, ?_⟩
  rw [hv]
  have h1 := lcp_le_left (s.word src) (t.word src)
  have h2 := lcp_le_right (s.word src) (t.word src)
  rw [Seg.word_length src s hs] at h1
  rw [Seg.word_length src t ht] at h2
  omega

theorem matchC_nil (src : ℕ → List ℕ) (s : Seg) :
    matchC src s [] = ⟨decide (s.n = 0), 0, [], Cost.oneIter⟩ := by
  simp only [matchC]

theorem matchC_s0 (src : ℕ → List ℕ) (s t : Seg) (E : Desc) (h : s.n = 0) :
    matchC src s (t :: E) = ⟨true, 0, t :: E, Cost.oneIter⟩ := by
  simp only [matchC, if_pos h]

theorem matchC_t0 (src : ℕ → List ℕ) (s t : Seg) (E : Desc) (h : s.n ≠ 0) (ht : t.n = 0) :
    matchC src s (t :: E) = ⟨(matchC src s E).ok, (matchC src s E).cnt, (matchC src s E).rest,
      Cost.add Cost.oneIter (matchC src s E).cost⟩ := by
  simp only [matchC, if_neg h, if_pos ht]

theorem matchC_mis (src : ℕ → List ℕ) (s t : Seg) (E : Desc) (h : s.n ≠ 0) (ht : t.n ≠ 0)
    (hlt : (segLce src s t (min s.n t.n)).1 < min s.n t.n) :
    matchC src s (t :: E) = ⟨false, (segLce src s t (min s.n t.n)).1, t :: E,
      Cost.add Cost.oneIter (segLce src s t (min s.n t.n)).2⟩ := by
  simp only [matchC, if_neg h, if_neg ht, if_pos hlt]

theorem matchC_lt (src : ℕ → List ℕ) (s t : Seg) (E : Desc) (h : s.n ≠ 0) (ht : t.n ≠ 0)
    (hge : ¬ (segLce src s t (min s.n t.n)).1 < min s.n t.n) (hst : s.n < t.n) :
    matchC src s (t :: E) = ⟨true, min s.n t.n, Seg.rest (min s.n t.n) t :: E,
      Cost.add Cost.oneIter (segLce src s t (min s.n t.n)).2⟩ := by
  simp only [matchC, if_neg h, if_neg ht, if_neg hge, if_pos hst]

theorem matchC_eq (src : ℕ → List ℕ) (s t : Seg) (E : Desc) (h : s.n ≠ 0) (ht : t.n ≠ 0)
    (hge : ¬ (segLce src s t (min s.n t.n)).1 < min s.n t.n) (hst : ¬ s.n < t.n)
    (heq : s.n = t.n) :
    matchC src s (t :: E) = ⟨true, min s.n t.n, E,
      Cost.add Cost.oneIter (segLce src s t (min s.n t.n)).2⟩ := by
  simp only [matchC, if_neg h, if_neg ht, if_neg hge, if_neg hst, if_pos heq]

theorem matchC_gt (src : ℕ → List ℕ) (s t : Seg) (E : Desc) (h : s.n ≠ 0) (ht : t.n ≠ 0)
    (hge : ¬ (segLce src s t (min s.n t.n)).1 < min s.n t.n) (hst : ¬ s.n < t.n)
    (hne : ¬ s.n = t.n) :
    matchC src s (t :: E) =
      ⟨(matchC src (Seg.rest (min s.n t.n) s) E).ok,
       min s.n t.n + (matchC src (Seg.rest (min s.n t.n) s) E).cnt,
       (matchC src (Seg.rest (min s.n t.n) s) E).rest,
       Cost.add (Cost.add Cost.oneIter (segLce src s t (min s.n t.n)).2)
         (matchC src (Seg.rest (min s.n t.n) s) E).cost⟩ := by
  simp only [matchC, if_neg h, if_neg ht, if_neg hge, if_neg hst, if_neg hne]

theorem walkC_nil (src : ℕ → List ℕ) (E : Desc) : walkC src [] E = ⟨0, Cost.zero⟩ := by
  simp only [walkC]

theorem walkC_cons_ok (src : ℕ → List ℕ) (s : Seg) (D E : Desc)
    (hok : (matchC src s E).ok = true) :
    walkC src (s :: D) E =
      ⟨(matchC src s E).cnt + (walkC src D (matchC src s E).rest).val,
       Cost.add (Cost.add Cost.oneOuter (matchC src s E).cost)
         (walkC src D (matchC src s E).rest).cost⟩ := by
  simp only [walkC, if_pos hok]

theorem walkC_cons_bad (src : ℕ → List ℕ) (s : Seg) (D E : Desc)
    (hok : ¬ (matchC src s E).ok = true) :
    walkC src (s :: D) E =
      ⟨(matchC src s E).cnt, Cost.add Cost.oneOuter (matchC src s E).cost⟩ := by
  simp only [walkC, if_neg hok]

theorem drop_append_ge (a b : List ℕ) (n : ℕ) (h : a.length ≤ n) :
    (a ++ b).drop n = b.drop (n - a.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

theorem matchC_spec (src : ℕ → List ℕ) :
    ∀ (E : Desc) (s : Seg), s.Valid src → E.Valid src →
      (matchC src s E).cnt = lcp (s.word src) (E.word src) ∧
      ((matchC src s E).ok = true ↔ lcp (s.word src) (E.word src) = (s.word src).length) ∧
      ((matchC src s E).ok = true →
        Desc.Valid src (matchC src s E).rest ∧
        (matchC src s E).rest.word src = (E.word src).drop (s.word src).length)
  | [], s, hs, _ => by
    have hw := Seg.word_length src s hs
    rw [matchC_nil, Desc.word_nil]
    refine ⟨?_, ?_, ?_⟩
    · show 0 = lcp (s.word src) []
      rw [lcp_nil_right]
    · show decide (s.n = 0) = true ↔ lcp (s.word src) [] = (s.word src).length
      rw [lcp_nil_right, hw, decide_eq_true_eq]
      omega
    · intro _
      refine ⟨Desc.valid_nil src, ?_⟩
      simp [Desc.word_nil]
  | t :: E', s, hs, hE => by
    have ht : t.Valid src := ((Desc.valid_cons src t E').1 hE).1
    have hE' : Desc.Valid src E' := ((Desc.valid_cons src t E').1 hE).2
    have hsl := Seg.word_length src s hs
    have htl := Seg.word_length src t ht
    have hEw : Desc.word src (t :: E') = t.word src ++ Desc.word src E' :=
      Desc.word_cons src t E'
    by_cases h0 : s.n = 0
    · 
      have hsw : s.word src = [] := Seg.word_empty src s hs h0
      rw [matchC_s0 src s t E' h0, hsw]
      refine ⟨?_, ?_, ?_⟩
      · show 0 = lcp [] (Desc.word src (t :: E'))
        rw [lcp_nil_left]
      · show true = true ↔ lcp [] (Desc.word src (t :: E')) = ([] : List ℕ).length
        rw [lcp_nil_left]
        simp
      · intro _
        refine ⟨hE, ?_⟩
        simp
    · by_cases ht0 : t.n = 0
      · 
        have htw : t.word src = [] := Seg.word_empty src t ht ht0
        have hEw' : Desc.word src (t :: E') = Desc.word src E' := by
          rw [hEw, htw, List.nil_append]
        have ih := matchC_spec src E' s hs hE'
        rw [matchC_t0 src s t E' h0 ht0, hEw']
        exact ih
      · obtain ⟨hqv, hqm⟩ := segLce_spec src s t hs ht h0 ht0
        have hl1 := lcp_le_left (s.word src) (t.word src)
        have hl2 := lcp_le_right (s.word src) (t.word src)
        by_cases hlt : (segLce src s t (min s.n t.n)).1 < min s.n t.n
        · 
          have hpre : lcp (s.word src) (t.word src) < (t.word src).length := by omega
          have hc : lcp (s.word src) (Desc.word src (t :: E')) =
              lcp (s.word src) (t.word src) := by
            rw [hEw]
            exact lcp_append_right_of_lt (s.word src) (t.word src) (Desc.word src E') hpre
          rw [matchC_mis src s t E' h0 ht0 hlt, hc]
          refine ⟨?_, ?_, ?_⟩
          · show (segLce src s t (min s.n t.n)).1 = lcp (s.word src) (t.word src)
            exact hqv
          · constructor
            · intro h
              simp at h
            · intro h
              exfalso
              omega
          · intro h
            simp at h
        · have hmin : lcp (s.word src) (t.word src) = min s.n t.n := by omega
          by_cases hst : s.n < t.n
          · 
            have hm : min s.n t.n = s.n := by omega
            have hpre : lcp (s.word src) (t.word src) < (t.word src).length := by omega
            have hc : lcp (s.word src) (Desc.word src (t :: E')) = s.n := by
              rw [hEw, lcp_append_right_of_lt (s.word src) (t.word src) (Desc.word src E') hpre]
              omega
            have hle : s.n ≤ (t.word src).length := by omega
            rw [matchC_lt src s t E' h0 ht0 hlt hst, hm, hc]
            refine ⟨?_, ?_, ?_⟩
            · rfl
            · exact ⟨fun _ => hsl.symm, fun _ => rfl⟩
            · intro _
              refine ⟨(Desc.valid_cons src (Seg.rest s.n t) E').2
                ⟨Seg.Valid.rest src t ht s.n (by omega), hE'⟩, ?_⟩
              show Desc.word src (Seg.rest s.n t :: E') =
                (Desc.word src (t :: E')).drop (s.word src).length
              rw [Desc.word_cons src (Seg.rest s.n t) E', hEw, hsl,
                Seg.word_rest_valid src t ht s.n hst, List.drop_append_of_le_length hle]
          · by_cases heq : s.n = t.n
            · 
              have hpre : lcp (s.word src) (t.word src) = (t.word src).length := by omega
              have hdr : (s.word src).drop (t.word src).length = [] :=
                List.drop_eq_nil_of_le (by omega)
              have hc : lcp (s.word src) (Desc.word src (t :: E')) = s.n := by
                rw [hEw, lcp_append_right_of_eq (s.word src) (t.word src) (Desc.word src E') hpre,
                  hdr, lcp_nil_left]
                omega
              have hm : min s.n t.n = s.n := by omega
              rw [matchC_eq src s t E' h0 ht0 hlt hst heq, hm, hc]
              refine ⟨?_, ?_, ?_⟩
              · rfl
              · exact ⟨fun _ => hsl.symm, fun _ => rfl⟩
              · intro _
                refine ⟨hE', ?_⟩
                show Desc.word src E' = (Desc.word src (t :: E')).drop (s.word src).length
                have hz : (s.word src).length - (t.word src).length = 0 := by omega
                rw [hEw, drop_append_ge (t.word src) (Desc.word src E') (s.word src).length
                  (by omega), hz, List.drop_zero]
            · 
              have hgt : t.n < s.n := by omega
              have hm : min s.n t.n = t.n := by omega
              have hpre : lcp (s.word src) (t.word src) = (t.word src).length := by omega
              have hvr : (Seg.rest t.n s).Valid src := Seg.Valid.rest src s hs t.n (by omega)
              have hrw : (Seg.rest t.n s).word src = (s.word src).drop t.n :=
                Seg.word_rest_valid src s hs t.n hgt
              obtain ⟨ihc, iho, ihr⟩ := matchC_spec src E' (Seg.rest t.n s) hvr hE'
              have hc : lcp (s.word src) (Desc.word src (t :: E')) =
                  t.n + lcp ((Seg.rest t.n s).word src) (Desc.word src E') := by
                rw [hEw, lcp_append_right_of_eq (s.word src) (t.word src) (Desc.word src E') hpre,
                  hrw, htl]
              rw [matchC_gt src s t E' h0 ht0 hlt hst heq, hm]
              refine ⟨?_, ?_, ?_⟩
              · show t.n + (matchC src (Seg.rest t.n s) E').cnt = _
                rw [hc, ihc]
              · show (matchC src (Seg.rest t.n s) E').ok = true ↔ _
                rw [iho, hc, hrw, List.length_drop]
                omega
              · intro hok
                have hok' : (matchC src (Seg.rest t.n s) E').ok = true := hok
                obtain ⟨hv, hw⟩ := ihr hok'
                refine ⟨hv, ?_⟩
                show (matchC src (Seg.rest t.n s) E').rest.word src = _
                rw [hw, hEw, hrw, List.length_drop,
                  drop_append_ge (t.word src) (Desc.word src E') (s.word src).length (by omega),
                  htl]

theorem lceD_eq (src : ℕ → List ℕ) :
    ∀ (D E : Desc), D.Valid src → E.Valid src →
      lceD src D E = lcp (D.word src) (E.word src)
  | [], E, _, _ => by
    simp [lceD, walkC_nil, Desc.word_nil, lcp_nil_left]
  | s :: D, E, hD, hE => by
    have hs : s.Valid src := ((Desc.valid_cons src s D).1 hD).1
    have hD' : Desc.Valid src D := ((Desc.valid_cons src s D).1 hD).2
    obtain ⟨hcnt, hiff, hrest⟩ := matchC_spec src E s hs hE
    have hl := lcp_le_left (s.word src) (E.word src)
    rw [Desc.word_cons src s D]
    by_cases hok : (matchC src s E).ok = true
    · have heq : lcp (s.word src) (E.word src) = (s.word src).length := hiff.1 hok
      obtain ⟨hv, hw⟩ := hrest hok
      have ih := lceD_eq src D (matchC src s E).rest hD' hv
      have e : lceD src (s :: D) E =
          (matchC src s E).cnt + lceD src D (matchC src s E).rest := by
        simp only [lceD, walkC_cons_ok src s D E hok]
      rw [e, ih, hw, hcnt, lcp_append_of_eq (s.word src) (E.word src) (Desc.word src D) heq, heq]
    · have hne : lcp (s.word src) (E.word src) ≠ (s.word src).length :=
        fun h => hok (hiff.2 h)
      have hlt : lcp (s.word src) (E.word src) < (s.word src).length := by omega
      have e : lceD src (s :: D) E = (matchC src s E).cnt := by
        simp only [lceD, walkC_cons_bad src s D E hok]
      rw [e, hcnt, lcp_append_of_lt (s.word src) (E.word src) (Desc.word src D) hlt]

theorem lceG_eq (src : ℕ → List ℕ) (D E : Desc) :
    (lceG src D E).val = lcp (D.word src) (E.word src) := by
  have h := lceD_eq src (Desc.resolve src D) (Desc.resolve src E)
    (resolve_valid src D) (resolve_valid src E)
  rw [resolve_word, resolve_word] at h
  exact h

theorem descAt_spec (src : ℕ → List ℕ) :
    ∀ (D : Desc) (i : ℕ), Desc.Valid src D → (descAt src D i).1 = (Desc.word src D)[i]?
  | [], i, _ => by simp [descAt, Desc.word]
  | s :: D, i, hv => by
    have hs : s.Valid src := ((Desc.valid_cons src s D).1 hv).1
    have hD : Desc.Valid src D := ((Desc.valid_cons src s D).1 hv).2
    have hsl := Seg.word_length src s hs
    rw [Desc.word_cons src s D]
    by_cases hi : i < s.n
    · have hlt : i < (s.word src).length := by omega
      rw [List.getElem?_append_left hlt]
      cases s with
      | span h o l =>
        simp only [Seg.Valid] at hs
        simp only [Seg.n] at hi
        have e : (descAt src (Seg.span h o l :: D) i).1 = some (pletter src h (o + i)) := by
          simp [descAt, Seg.n, hi]
        rw [e]
        simp only [Seg.word]
        rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
        have hb : o + i < (src h).length := by omega
        simp [pletter, List.getElem?_eq_getElem hb]
      | lit a =>
        simp only [Seg.n] at hi
        have h0 : i = 0 := by omega
        subst h0
        simp [descAt, Seg.n, Seg.word]
    · have hge : (s.word src).length ≤ i := by omega
      rw [List.getElem?_append_right hge, hsl]
      have e : (descAt src (s :: D) i).1 = (descAt src D (i - s.n)).1 := by
        simp [descAt, hi]
      rw [e]
      exact descAt_spec src D (i - s.n) hD

theorem descAt_cost (src : ℕ → List ℕ) :
    ∀ (D : Desc) (i : ℕ),
      (descAt src D i).2.letter ≤ 1 ∧ (descAt src D i).2.lce = 0 ∧
      (descAt src D i).2.len = 0 ∧ (descAt src D i).2.outer = 0 ∧
      (descAt src D i).2.iter ≤ D.length
  | [], i => by simp [descAt, Cost.zero]
  | s :: D, i => by
    have ih := descAt_cost src D (i - s.n)
    obtain ⟨j1, j2, j3, j4, j5⟩ := ih
    by_cases hi : i < s.n
    · cases s with
      | span h o l =>
        simp only [Seg.n] at hi
        have e : (descAt src (Seg.span h o l :: D) i).2 = Cost.add Cost.oneIter Cost.oneLetter := by
          simp [descAt, Seg.n, hi]
        rw [e]
        simp [Cost.add, Cost.oneIter, Cost.oneLetter, List.length_cons] <;> omega
      | lit a =>
        simp only [Seg.n] at hi
        have e : (descAt src (Seg.lit a :: D) i).2 = Cost.oneIter := by
          simp [descAt, Seg.n, hi]
        rw [e]
        simp [Cost.oneIter, List.length_cons] <;> omega
    · have e : (descAt src (s :: D) i).2 = Cost.add Cost.oneIter (descAt src D (i - s.n)).2 := by
        simp [descAt, hi]
      rw [e]
      simp only [Cost.add, Cost.oneIter, List.length_cons] <;> omega

theorem matchC_iter (src : ℕ → List ℕ) :
    ∀ (E : Desc) (s : Seg),
      (matchC src s E).cost.iter + (matchC src s E).rest.length ≤ E.length + 1
  | [], s => by
    rw [matchC_nil]
    simp only [Cost.oneIter, List.length_nil] <;> omega
  | t :: E', s => by
    by_cases h0 : s.n = 0
    · rw [matchC_s0 src s t E' h0]
      simp only [Cost.oneIter, List.length_cons] <;> omega
    · by_cases ht0 : t.n = 0
      · have ih := matchC_iter src E' s
        rw [matchC_t0 src s t E' h0 ht0]
        simp only [Cost.add, Cost.oneIter, List.length_cons] <;> omega
      · obtain ⟨_, _, hi, _⟩ := segLce_cost src s t (min s.n t.n)
        by_cases hlt : (segLce src s t (min s.n t.n)).1 < min s.n t.n
        · rw [matchC_mis src s t E' h0 ht0 hlt]
          simp only [Cost.add, Cost.oneIter, List.length_cons] <;> omega
        · by_cases hst : s.n < t.n
          · rw [matchC_lt src s t E' h0 ht0 hlt hst]
            simp only [Cost.add, Cost.oneIter, List.length_cons] <;> omega
          · by_cases heq : s.n = t.n
            · rw [matchC_eq src s t E' h0 ht0 hlt hst heq]
              simp only [Cost.add, Cost.oneIter, List.length_cons] <;> omega
            · have ih := matchC_iter src E' (Seg.rest (min s.n t.n) s)
              rw [matchC_gt src s t E' h0 ht0 hlt hst heq]
              simp only [Cost.add, Cost.oneIter, List.length_cons] <;> omega

theorem matchC_probes (src : ℕ → List ℕ) :
    ∀ (E : Desc) (s : Seg),
      (matchC src s E).cost.lce + (matchC src s E).cost.letter ≤ (matchC src s E).cost.iter ∧
      (matchC src s E).cost.len = 0 ∧ (matchC src s E).cost.outer = 0
  | [], s => by
    rw [matchC_nil]
    simp [Cost.oneIter] <;> omega
  | t :: E', s => by
    by_cases h0 : s.n = 0
    · rw [matchC_s0 src s t E' h0]
      simp [Cost.oneIter] <;> omega
    · by_cases ht0 : t.n = 0
      · have ih := matchC_probes src E' s
        obtain ⟨p1, p2, p3⟩ := ih
        rw [matchC_t0 src s t E' h0 ht0]
        simp only [Cost.add, Cost.oneIter] <;> omega
      · obtain ⟨q1, q2, q3, q4⟩ := segLce_cost src s t (min s.n t.n)
        by_cases hlt : (segLce src s t (min s.n t.n)).1 < min s.n t.n
        · rw [matchC_mis src s t E' h0 ht0 hlt]
          simp only [Cost.add, Cost.oneIter] <;> omega
        · by_cases hst : s.n < t.n
          · rw [matchC_lt src s t E' h0 ht0 hlt hst]
            simp only [Cost.add, Cost.oneIter] <;> omega
          · by_cases heq : s.n = t.n
            · rw [matchC_eq src s t E' h0 ht0 hlt hst heq]
              simp only [Cost.add, Cost.oneIter] <;> omega
            · obtain ⟨p1, p2, p3⟩ := matchC_probes src E' (Seg.rest (min s.n t.n) s)
              rw [matchC_gt src s t E' h0 ht0 hlt hst heq]
              simp only [Cost.add, Cost.oneIter] <;> omega

theorem walkC_cost (src : ℕ → List ℕ) :
    ∀ (D E : Desc),
      (walkC src D E).cost.iter ≤ D.length + E.length ∧
      (walkC src D E).cost.outer ≤ D.length ∧
      (walkC src D E).cost.len = 0 ∧
      (walkC src D E).cost.lce + (walkC src D E).cost.letter ≤ (walkC src D E).cost.iter
  | [], E => by
    rw [walkC_nil]
    simp [Cost.zero, List.length_nil] <;> omega
  | s :: D, E => by
    have hm1 := matchC_iter src E s
    obtain ⟨hp1, hp2, hp3⟩ := matchC_probes src E s
    by_cases hok : (matchC src s E).ok = true
    · obtain ⟨i1, i2, i3, i4⟩ := walkC_cost src D (matchC src s E).rest
      rw [walkC_cons_ok src s D E hok]
      simp only [Cost.add, Cost.oneOuter, List.length_cons] <;> omega
    · rw [walkC_cons_bad src s D E hok]
      simp only [Cost.add, Cost.oneOuter, List.length_cons] <;> omega

theorem walk_iter_le (src : ℕ → List ℕ) (D E : Desc) :
    (walkC src D E).cost.iter ≤ D.length + E.length := (walkC_cost src D E).1

theorem walk_outer_le (src : ℕ → List ℕ) (D E : Desc) :
    (walkC src D E).cost.outer ≤ D.length := (walkC_cost src D E).2.1

theorem walk_len_zero (src : ℕ → List ℕ) (D E : Desc) :
    (walkC src D E).cost.len = 0 := (walkC_cost src D E).2.2.1

theorem walk_probes_le (src : ℕ → List ℕ) (D E : Desc) :
    (walkC src D E).cost.lce + (walkC src D E).cost.letter ≤ (walkC src D E).cost.iter :=
  (walkC_cost src D E).2.2.2

theorem walk_loops_le (src : ℕ → List ℕ) (D E : Desc) :
    (walkC src D E).cost.iter + (walkC src D E).cost.outer ≤ 2 * D.length + E.length := by
  have h1 := walk_iter_le src D E
  have h2 := walk_outer_le src D E
  omega

theorem lceG_cost (src : ℕ → List ℕ) (D E : Desc) :
    (lceG src D E).cost.len ≤ D.length + E.length ∧
    (lceG src D E).cost.lce + (lceG src D E).cost.letter ≤ D.length + E.length ∧
    (lceG src D E).cost.iter + (lceG src D E).cost.outer ≤ 3 * (D.length + E.length) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := resolveCost_le D
  obtain ⟨b1, b2, b3, b4, b5⟩ := resolveCost_le E
  obtain ⟨w1, w2, w3, w4⟩ := walkC_cost src (Desc.resolve src D) (Desc.resolve src E)
  simp only [resolve_length] at w1 w2
  simp only [lceG, Cost.add]
  omega

end DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.DescLCE

theorem solution :
  (∀ (src : ℕ → List ℕ) (D E : Desc), Desc.Valid src D → Desc.Valid src E →
    lceD src D E = lcp (Desc.word src D) (Desc.word src E)) ∧
  (∀ (src : ℕ → List ℕ) (D E : Desc),
    (walkC src D E).cost.iter ≤ D.length + E.length ∧
    (walkC src D E).cost.outer ≤ D.length ∧
    (walkC src D E).cost.len = 0 ∧
    (walkC src D E).cost.lce + (walkC src D E).cost.letter ≤ (walkC src D E).cost.iter) ∧
  (∀ (src : ℕ → List ℕ) (D : Desc) (i : ℕ), Desc.Valid src D →
    (descAt src D i).1 = (Desc.word src D)[i]?) ∧
  (∀ (src : ℕ → List ℕ) (D : Desc) (i : ℕ),
    (descAt src D i).2.letter ≤ 1 ∧ (descAt src D i).2.lce = 0 ∧
    (descAt src D i).2.len = 0 ∧ (descAt src D i).2.outer = 0 ∧
    (descAt src D i).2.iter ≤ D.length) ∧
  (∀ (src : ℕ → List ℕ) (D E : Desc),
    (lceG src D E).val = lcp (Desc.word src D) (Desc.word src E)) ∧
  (∀ (src : ℕ → List ℕ) (D E : Desc),
    (lceG src D E).cost.len ≤ D.length + E.length ∧
    (lceG src D E).cost.lce + (lceG src D E).cost.letter ≤ D.length + E.length ∧
    (lceG src D E).cost.iter + (lceG src D E).cost.outer ≤ 3 * (D.length + E.length)) := by
  exact ⟨lceD_eq, walkC_cost, descAt_spec, descAt_cost, lceG_eq, lceG_cost⟩
