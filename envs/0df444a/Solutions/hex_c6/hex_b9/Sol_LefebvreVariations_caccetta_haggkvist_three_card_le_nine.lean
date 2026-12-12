-- Prove2me | solution 1 for LefebvreVariations.caccetta_haggkvist_three_card_le_nine
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T01:03:24.571965+00:00
-- url     : https://prove2.me/submissions/24afa8d1-67c3-40f8-b223-ac7e85b70ddd

import Definitions.hex_a7.hex_80.Def_TenChallenges_CaccettaHaggkvist

set_option autoImplicit false


/-- The Caccetta–Häggkvist conjecture at minimum out-degree `r = 3`, restricted to digraphs
with at most `9` vertices: a loopless digraph on `n ≤ 9` vertices with every out-degree at
least `3` has a directed cycle of length `ℓ` with `ℓ * 3 < n + 3`, that is of length at most
`⌈n/3⌉` (length `2` when `n ≤ 6`, length at most `3` for `7 ≤ n ≤ 9`). The conclusion is
the parent's `CaccettaHaggkvistFor 3`, verbatim. For `n = 10` the bound `⌈10/3⌉ = 4`
leaves room: there is a `10`-vertex digraph of minimum out-degree `3` with no cycle of length
`2` or `3`, so `9` is the largest `n` where only `ℓ ≤ 3` is needed. Both facts were checked
with a SAT solver while preparing this statement.
Source: Caccetta and Häggkvist, "On minimal digraphs with given girth", Congressus Numerantium
21 (1978), 181-187; the conjecture is known for small `r` (Hamidoune, Shen and others; cited from memory). -/
theorem solution
    {V : Type} [Fintype V] [Nonempty V] (hcard : Fintype.card V ≤ 9) (G : Digraph V)
    (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, 3 ≤ G.outDegree v) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ * 3 < Fintype.card V + 3 ∧ G.HasCycleOfLength ℓ := by
  classical
  have hfin3 : ∀ i : Fin 3, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
    intro i
    have h := i.isLt
    omega
  have outDegree_eq_card : ∀ {W : Type} [Fintype W] (G : Digraph W) (v : W)
      [DecidablePred (fun w => G.Adj v w)],
      G.outDegree v = (Finset.univ.filter (fun w => G.Adj v w)).card := by
    intro W _ G v _
    unfold Digraph.outDegree
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  have hdeg' : ∀ v, 3 ≤ (Finset.univ.filter (fun w => G.Adj v w)).card := by
    intro v; rw [← outDegree_eq_card]; exact hdeg v
  have sum_le_sum : ∀ {s : Finset V} {f g : V → ℕ}, (∀ x ∈ s, f x ≤ g x) →
      (∑ x ∈ s, f x) ≤ ∑ x ∈ s, g x := by
    intro s f g h
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact Nat.add_le_add (h a (Finset.mem_insert_self a s))
          (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))
  have exists_max : ∀ (f : V → ℕ) (s : Finset V), s.Nonempty →
      ∃ u ∈ s, ∀ v ∈ s, f v ≤ f u := by
    intro f s
    induction s using Finset.induction with
    | empty => intro hs; exact absurd hs (by simp)
    | @insert a s ha ih =>
        intro hs
        by_cases hs' : s.Nonempty
        · obtain ⟨u, hu, hmax⟩ := ih hs'
          by_cases hle : f a ≤ f u
          · exact ⟨u, Finset.mem_insert_of_mem hu, fun v hv => by
              rcases Finset.mem_insert.mp hv with rfl | hv
              · exact hle
              · exact hmax v hv⟩
          · exact ⟨a, Finset.mem_insert_self a s, fun v hv => by
              rcases Finset.mem_insert.mp hv with rfl | hv
              · exact le_rfl
              · exact le_trans (hmax v hv) (le_of_not_ge hle)⟩
        · obtain ⟨b, hb⟩ := hs
          have hseq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
          subst hseq
          simp at hb
          subst hb
          exact ⟨b, by simp, fun v hv => by simp at hv; subst hv; exact le_rfl⟩
  have hdouble : ∀ S T : Finset V,
      (∑ a ∈ S, (T.filter (fun w => G.Adj a w)).card)
        = ∑ c ∈ T, (S.filter (fun a => G.Adj a c)).card := by
    intro S T
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hin : ∃ w, 3 ≤ (Finset.univ.filter (fun u => G.Adj u w)).card := by
    by_contra hc
    have hle2 : ∀ w, (Finset.univ.filter (fun u => G.Adj u w)).card ≤ 2 := by
      intro w
      have hlt : ¬ 3 ≤ (Finset.univ.filter (fun u => G.Adj u w)).card :=
        fun h3 => hc ⟨w, h3⟩
      omega
    have hge : (∑ _v : V, 3) ≤ ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card :=
      sum_le_sum (fun v _ => hdeg' v)
    have hle : (∑ w : V, (Finset.univ.filter (fun u => G.Adj u w)).card) ≤ ∑ _w : V, 2 :=
      sum_le_sum (fun w _ => hle2 w)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hge hle
    have heq := hdouble Finset.univ Finset.univ
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  by_cases hdig : ∃ u v, G.Adj u v ∧ G.Adj v u
  · obtain ⟨u, v, huv, hvu⟩ := hdig
    have hne : u ≠ v := by rintro rfl; exact hloop u huv
    refine ⟨2, le_rfl, ?_, ![u, v], ?_, ?_⟩
    · have hsub : Finset.univ.filter (fun w => G.Adj u w) ⊆ Finset.univ.erase u := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_erase.mpr ⟨fun h => hloop u (h ▸ hw), Finset.mem_univ _⟩
      have hle := (Finset.card_le_card hsub).trans_eq
        (Finset.card_erase_of_mem (Finset.mem_univ u))
      have h1 := hdeg' u
      rw [Finset.card_univ] at hle
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      omega
    · intro i j hij
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp_all [eq_comm]
    · intro i
      obtain ⟨i, hi⟩ := i
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [huv, hvu]
  · have hnodig : ∀ u v, G.Adj u v → ¬ G.Adj v u :=
      fun u v huv hvu => hdig ⟨u, v, huv, hvu⟩
    obtain ⟨w0, hw0⟩ := hin
    obtain ⟨u, _, humax⟩ := exists_max
      (fun w => (Finset.univ.filter (fun x => G.Adj x w)).card) Finset.univ
      ⟨w0, Finset.mem_univ w0⟩
    have hi3u : 3 ≤ (Finset.univ.filter (fun x => G.Adj x u)).card :=
      le_trans hw0 (humax w0 (Finset.mem_univ w0))
    set A := Finset.univ.filter (fun w => G.Adj u w) with hA
    set B := Finset.univ.filter (fun w => G.Adj w u) with hB
    set C := Finset.univ \ (insert u (A ∪ B)) with hC
    have hAmem : ∀ w, w ∈ A ↔ G.Adj u w := by
      intro w; rw [hA]; simp
    have hBmem : ∀ w, w ∈ B ↔ G.Adj w u := by
      intro w; rw [hB]; simp
    have hCmem : ∀ w, w ∈ C ↔ w ≠ u ∧ ¬ G.Adj u w ∧ ¬ G.Adj w u := by
      intro w
      rw [hC]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union, hAmem, hBmem, not_or]
    have huA : u ∉ A := by
      intro h; exact hloop u ((hAmem u).mp h)
    have huB : u ∉ B := by
      intro h; exact hloop u ((hBmem u).mp h)
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact hnodig u x ((hAmem x).mp hxA) ((hBmem x).mp hxB)
    have hdisjAC : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro x hxA hxC
      exact ((hCmem x).mp hxC).2.1 ((hAmem x).mp hxA)
    have hdisjBC : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro x hxB hxC
      exact ((hCmem x).mp hxC).2.2 ((hBmem x).mp hxB)
    have ho3 : 3 ≤ A.card := by
      have h := hdeg' u
      rwa [← hA] at h
    have hi3B : 3 ≤ B.card := hi3u
    have hcardC : C.card + A.card + B.card + 1 = Fintype.card V := by
      have h1 : C.card + (insert u (A ∪ B)).card = Fintype.card V := by
        have h := Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ (insert u (A ∪ B)))
        rw [← hC, Finset.card_univ] at h
        exact h
      have huAB : u ∉ A ∪ B := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact hloop u ((hAmem u).mp h)
        · exact hloop u ((hBmem u).mp h)
      have h2 : (insert u (A ∪ B)).card = (A ∪ B).card + 1 :=
        Finset.card_insert_of_notMem huAB
      have h3 : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisjAB
      omega
    have hfilter : ∀ (S : Finset V) (a : V),
        (Finset.univ.filter (fun w => G.Adj a w)) ∩ S = S.filter (fun w => G.Adj a w) := by
      intro S a
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    have hpair : ∀ S : Finset V,
        2 * (∑ a ∈ S, (S.filter (fun w => G.Adj a w)).card) ≤ S.card * (S.card - 1) := by
      intro S
      have h1 : ∀ a ∈ S, (S.filter (fun w => G.Adj a w)).card
          + (S.filter (fun w => G.Adj w a)).card ≤ S.card - 1 := by
        intro a ha
        have hd : Disjoint (S.filter (fun w => G.Adj a w))
            (S.filter (fun w => G.Adj w a)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter] at hx1 hx2
          exact hnodig a x hx1.2 hx2.2
        have hsub : (S.filter (fun w => G.Adj a w)) ∪ (S.filter (fun w => G.Adj w a))
            ⊆ S.erase a := by
          intro x hx
          rw [Finset.mem_union] at hx
          rcases hx with hx | hx <;> simp only [Finset.mem_filter] at hx
          · exact Finset.mem_erase.mpr ⟨fun h => hloop a (h ▸ hx.2), hx.1⟩
          · exact Finset.mem_erase.mpr ⟨fun h => hloop a (h ▸ hx.2), hx.1⟩
        calc (S.filter (fun w => G.Adj a w)).card + (S.filter (fun w => G.Adj w a)).card
            = ((S.filter (fun w => G.Adj a w)) ∪ (S.filter (fun w => G.Adj w a))).card :=
              (Finset.card_union_of_disjoint hd).symm
          _ ≤ (S.erase a).card := Finset.card_le_card hsub
          _ = S.card - 1 := Finset.card_erase_of_mem ha
      have h2 := sum_le_sum (s := S)
        (f := fun a => (S.filter (fun w => G.Adj a w)).card
          + (S.filter (fun w => G.Adj w a)).card)
        (g := fun _ => S.card - 1) h1
      rw [Finset.sum_add_distrib] at h2
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h2
      have h3 := hdouble S S
      omega
    by_cases htri : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c
    · obtain ⟨a, b, c, h1, h2, h3, hne1, hne2, hne3⟩ := htri
      refine ⟨3, by decide, ?_, ![a, b, c], ?_, ?_⟩
      · have h7 : 7 ≤ Fintype.card V := by
          rw [← hcardC]
          have hle : (0 : ℕ) + 3 + 3 + 1 ≤ C.card + A.card + B.card + 1 :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le C.card) ho3) hi3B) le_rfl
          exact hle
        exact lt_of_lt_of_le (by decide) (Nat.add_le_add_right h7 3)
      · intro i j hij
        obtain ⟨i, hi⟩ := i
        obtain ⟨j, hj⟩ := j
        rcases hfin3 ⟨i, hi⟩ with rfl | rfl | rfl <;> rcases hfin3 ⟨j, hj⟩ with rfl | rfl | rfl <;>
          simp at hij ⊢ <;>
          first
            | exact absurd hij hne1
            | exact absurd hij hne2
            | exact absurd hij hne3
            | exact absurd hij.symm hne1
            | exact absurd hij.symm hne2
            | exact absurd hij.symm hne3
      · intro i
        obtain ⟨i, hi⟩ := i
        rcases hfin3 ⟨i, hi⟩ with rfl | rfl | rfl <;> simp [h1, h2, h3]
    · have hnotri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → a = b ∨ b = c ∨ a = c := by
        intro a b c h1 h2 h3
        by_cases hab : a = b
        · exact Or.inl hab
        by_cases hbc : b = c
        · exact Or.inr (Or.inl hbc)
        by_cases hac : a = c
        · exact Or.inr (Or.inr hac)
        exact (htri ⟨a, b, c, h1, h2, h3, hab, hbc, hac⟩).elim
      have hOutsub : ∀ a ∈ A, (Finset.univ.filter (fun w => G.Adj a w)) ⊆ A ∪ C := by
        intro a ha x hx
        have hxadj : G.Adj a x := (Finset.mem_filter.mp hx).2
        have hau : G.Adj u a := (hAmem a).mp ha
        have hxne : x ≠ u := by
          intro h
          exact hnodig u a hau (h ▸ hxadj)
        have hxB : ¬ G.Adj x u := by
          intro hxu
          rcases hnotri u a x hau hxadj hxu with h | h | h
          · subst h; exact hloop _ hau
          · subst h; exact hloop _ hxadj
          · subst h; exact hloop _ hxu
        by_cases hux : G.Adj u x
        · exact Finset.mem_union.mpr (Or.inl ((hAmem x).mpr hux))
        · exact Finset.mem_union.mpr (Or.inr ((hCmem x).mpr ⟨hxne, hux, hxB⟩))
      have hsplit : ∀ a ∈ A, (Finset.univ.filter (fun w => G.Adj a w)).card
          = (A.filter (fun w => G.Adj a w)).card + (C.filter (fun w => G.Adj a w)).card := by
        intro a ha
        have hF := hOutsub a ha
        have hreq : (Finset.univ.filter (fun w => G.Adj a w))
            = ((Finset.univ.filter (fun w => G.Adj a w)) ∩ A)
              ∪ ((Finset.univ.filter (fun w => G.Adj a w)) ∩ C) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · intro hx
            rcases Finset.mem_union.mp (hF (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
              with h | h
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨hx, h⟩
          · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
        have hdisj' : Disjoint ((Finset.univ.filter (fun w => G.Adj a w)) ∩ A)
            ((Finset.univ.filter (fun w => G.Adj a w)) ∩ C) := by
          rw [Finset.disjoint_left]
          intro x hx hxC
          exact (Finset.disjoint_left.mp hdisjAC (Finset.mem_inter.mp hx).2)
            (Finset.mem_inter.mp hxC).2
        rw [hreq, Finset.card_union_of_disjoint hdisj', hfilter A a, hfilter C a]
      have hsplitEq : (∑ a ∈ A, (Finset.univ.filter (fun w => G.Adj a w)).card)
          = (∑ a ∈ A, (A.filter (fun w => G.Adj a w)).card)
            + (∑ a ∈ A, (C.filter (fun w => G.Adj a w)).card) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hsplit
      have hsum3 : 3 * A.card ≤ ∑ a ∈ A, (Finset.univ.filter (fun w => G.Adj a w)).card := by
        have h := sum_le_sum (s := A) (f := fun _ => 3)
          (g := fun a => (Finset.univ.filter (fun w => G.Adj a w)).card)
          (fun a _ => hdeg' a)
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h
        omega
      have hmaxC : ∀ c ∈ C, (Finset.univ.filter (fun x => G.Adj x c)).card ≤ B.card := by
        intro c _
        have h : (Finset.univ.filter (fun x => G.Adj x c)).card
            ≤ (Finset.univ.filter (fun x => G.Adj x u)).card :=
          humax c (Finset.mem_univ c)
        rwa [← hB] at h
      have heAC : (∑ a ∈ A, (C.filter (fun w => G.Adj a w)).card) ≤ C.card * B.card := by
        have hsubf : ∀ c, (A.filter (fun a => G.Adj a c))
            ⊆ (Finset.univ.filter (fun a => G.Adj a c)) := by
          intro c x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.2
        calc (∑ a ∈ A, (C.filter (fun w => G.Adj a w)).card)
            = ∑ c ∈ C, (A.filter (fun a => G.Adj a c)).card := hdouble A C
          _ ≤ ∑ c ∈ C, (Finset.univ.filter (fun a => G.Adj a c)).card :=
              sum_le_sum (fun c _ => Finset.card_le_card (hsubf c))
          _ ≤ ∑ _c ∈ C, B.card := sum_le_sum hmaxC
          _ = C.card * B.card := by simp [Finset.sum_const]
      have hkey : 6 * A.card ≤ A.card * (A.card - 1) + 2 * (C.card * B.card) := by
        have hp := hpair A
        omega
      have hcases : ∀ o i c : ℕ, 3 ≤ o → 3 ≤ i → o + i + c + 1 ≤ 9 →
          6 * o ≤ o * (o - 1) + 2 * (c * i) → o = 3 ∧ i = 3 ∧ c = 2 := by
        intro o i c ho hi hsum hk
        have ho5 : o ≤ 5 := by omega
        have hi5 : i ≤ 5 := by omega
        have hc2 : c ≤ 2 := by omega
        have hcd : o = 3 ∨ o = 4 ∨ o = 5 := by omega
        have hid : i = 3 ∨ i = 4 ∨ i = 5 := by omega
        have hcc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        rcases hcd with rfl | rfl | rfl <;> rcases hid with rfl | rfl | rfl <;>
          rcases hcc with rfl | rfl | rfl <;> omega
      obtain ⟨hA3, hB3, hC2⟩ := hcases A.card B.card C.card ho3 hi3B (by omega) hkey
      have heAAle2 : 2 * (∑ a ∈ A, (A.filter (fun w => G.Adj a w)).card) ≤ 6 := by
        have h := hpair A
        have hprod : A.card * (A.card - 1) = 6 := by simp only [hA3]
        omega
      have heACle2 : (∑ a ∈ A, (C.filter (fun w => G.Adj a w)).card) ≤ 6 := by
        have h := heAC
        rw [hC2, hB3] at h
        exact h
      have hsum9 : 9 ≤ (∑ a ∈ A, (A.filter (fun w => G.Adj a w)).card)
          + (∑ a ∈ A, (C.filter (fun w => G.Adj a w)).card) := by
        have h := hsum3
        rw [hA3] at h
        omega
      have heAA : (∑ a ∈ A, (A.filter (fun w => G.Adj a w)).card) = 3 := by omega
      have heAC6 : (∑ a ∈ A, (C.filter (fun w => G.Adj a w)).card) = 6 := by omega
      have hE1 : ∀ a ∈ A, ∀ c ∈ C, G.Adj a c := by
        intro a ha c hc
        by_contra hnc
        have hle1 : (C.filter (fun w => G.Adj a w)).card ≤ 1 := by
          have hsub : C.filter (fun w => G.Adj a w) ⊆ C.erase c := by
            intro x hx
            simp only [Finset.mem_filter] at hx
            refine Finset.mem_erase.mpr ⟨?_, hx.1⟩
            intro h
            subst h
            exact hnc hx.2
          calc (C.filter (fun w => G.Adj a w)).card ≤ (C.erase c).card :=
                Finset.card_le_card hsub
            _ = 1 := by rw [Finset.card_erase_of_mem hc, hC2]
        have hle2 : ∀ a' ∈ A, (C.filter (fun w => G.Adj a' w)).card ≤ 2 := by
          intro a' _
          have h := Finset.card_le_card (Finset.filter_subset (fun w => G.Adj a' w) C)
          omega
        have hsplit2 := Finset.add_sum_erase A
          (fun a' => (C.filter (fun w => G.Adj a' w)).card) ha
        have herase : (∑ a' ∈ A.erase a, (C.filter (fun w => G.Adj a' w)).card) ≤ 4 := by
          have h := sum_le_sum (s := A.erase a)
            (f := fun a' => (C.filter (fun w => G.Adj a' w)).card) (g := fun _ => 2)
            (fun a' ha' => hle2 a' (Finset.mem_erase.mp ha').2)
          have hcardE : (A.erase a).card = 2 := by
            rw [Finset.card_erase_of_mem ha, hA3]
          simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hcardE] at h
          omega
        omega
      have hE2 : ∀ c ∈ C, ∀ x, G.Adj x c → x ∈ A := by
        intro c hc x hx
        by_contra hxA
        have ht : ∀ c' ∈ C, (A.filter (fun a => G.Adj a c')).card ≤ 3 := by
          intro c' _
          have h := Finset.card_le_card (Finset.filter_subset (fun a => G.Adj a c') A)
          omega
        have htsum : (∑ c' ∈ C, (A.filter (fun a => G.Adj a c')).card) = 6 := by
          rw [← hdouble A C]
          exact heAC6
        have htc : (A.filter (fun a => G.Adj a c)).card = 3 := by
          by_contra hne3
          have hle2 : (A.filter (fun a => G.Adj a c)).card ≤ 2 := by
            have h := ht c hc
            omega
          have hsplit2 := Finset.add_sum_erase C
            (fun c' => (A.filter (fun a => G.Adj a c')).card) hc
          have herase : (∑ c' ∈ C.erase c, (A.filter (fun a => G.Adj a c')).card) ≤ 3 := by
            have h := sum_le_sum (s := C.erase c)
              (f := fun c' => (A.filter (fun a => G.Adj a c')).card) (g := fun _ => 3)
              (fun c' hc' => ht c' (Finset.mem_erase.mp hc').2)
            have hcardE : (C.erase c).card = 1 := by
              rw [Finset.card_erase_of_mem hc, hC2]
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hcardE] at h
            omega
          omega
        have hindeg4 : 4 ≤ (Finset.univ.filter (fun x => G.Adj x c)).card := by
          have hsub : insert x (A.filter (fun a => G.Adj a c))
              ⊆ Finset.univ.filter (fun x => G.Adj x c) := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              exact hy.2
          have hcardins : (insert x (A.filter (fun a => G.Adj a c))).card
              = (A.filter (fun a => G.Adj a c)).card + 1 :=
            Finset.card_insert_of_notMem (by
              intro h
              exact hxA (Finset.mem_filter.mp h).1)
          calc 4 = (A.filter (fun a => G.Adj a c)).card + 1 := by omega
            _ ≤ (Finset.univ.filter (fun x => G.Adj x c)).card := by
                rw [← hcardins]
                exact Finset.card_le_card hsub
        have hmaxc : (Finset.univ.filter (fun x => G.Adj x c)).card ≤ B.card := by
          have h : (Finset.univ.filter (fun x => G.Adj x c)).card
              ≤ (Finset.univ.filter (fun x => G.Adj x u)).card :=
            humax c (Finset.mem_univ c)
          rwa [← hB] at h
        omega
      have hOutBsub : ∀ b ∈ B, (Finset.univ.filter (fun w => G.Adj b w))
          ⊆ insert u (B ∪ A) := by
        intro b hb x hx
        have hbx : G.Adj b x := (Finset.mem_filter.mp hx).2
        by_cases hux : G.Adj u x
        · exact Finset.mem_insert_of_mem
            (Finset.mem_union.mpr (Or.inr ((hAmem x).mpr hux)))
        by_cases hxu : G.Adj x u
        · exact Finset.mem_insert_of_mem
            (Finset.mem_union.mpr (Or.inl ((hBmem x).mpr hxu)))
        by_cases hxu2 : x = u
        · rw [hxu2]
          exact Finset.mem_insert_self u _
        · exfalso
          have hxC : x ∈ C := (hCmem x).mpr ⟨hxu2, hux, hxu⟩
          exact (Finset.disjoint_left.mp hdisjAB (hE2 x hxC b hbx)) hb
      have hsplitB : ∀ b ∈ B, (Finset.univ.filter (fun w => G.Adj b w)).card
          = 1 + (B.filter (fun w => G.Adj b w)).card
            + (A.filter (fun w => G.Adj b w)).card := by
        intro b hb
        have hF := hOutBsub b hb
        have hreq : (Finset.univ.filter (fun w => G.Adj b w))
            = ((Finset.univ.filter (fun w => G.Adj b w)) ∩ {u})
              ∪ (((Finset.univ.filter (fun w => G.Adj b w)) ∩ B)
                ∪ ((Finset.univ.filter (fun w => G.Adj b w)) ∩ A)) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hx
            rcases Finset.mem_insert.mp
              (hF (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)) with rfl | h
            · exact Or.inl ⟨hx, rfl⟩
            · rcases Finset.mem_union.mp h with h | h
              · exact Or.inr (Or.inl ⟨hx, h⟩)
              · exact Or.inr (Or.inr ⟨hx, h⟩)
          · rintro (⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
        have hd1 : Disjoint ((Finset.univ.filter (fun w => G.Adj b w)) ∩ {u})
            (((Finset.univ.filter (fun w => G.Adj b w)) ∩ B)
              ∪ ((Finset.univ.filter (fun w => G.Adj b w)) ∩ A)) := by
          rw [Finset.disjoint_left]
          intro x hx hx2
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton] at hx hx2
          rcases hx2 with ⟨-, hxB⟩ | ⟨-, hxA⟩
          · exact huB (hx.2 ▸ hxB)
          · exact huA (hx.2 ▸ hxA)
        have hd2 : Disjoint ((Finset.univ.filter (fun w => G.Adj b w)) ∩ B)
            ((Finset.univ.filter (fun w => G.Adj b w)) ∩ A) := by
          rw [Finset.disjoint_left]
          intro x hx hxA
          exact (Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hxA).2)
            (Finset.mem_inter.mp hx).2
        have hcard1 : ((Finset.univ.filter (fun w => G.Adj b w)) ∩ {u}).card = 1 := by
          have h1 : (Finset.univ.filter (fun w => G.Adj b w)) ∩ {u} = {u} := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            constructor
            · intro h; exact h.2
            · intro h
              subst h
              exact ⟨(hBmem b).mp hb, rfl⟩
          rw [h1]
          exact Finset.card_singleton u
        rw [hreq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
          hcard1, hfilter B b, hfilter A b]
        omega
      have hsumB : 9 ≤ ∑ b ∈ B, (Finset.univ.filter (fun w => G.Adj b w)).card := by
        have h := sum_le_sum (s := B) (f := fun _ => 3)
          (g := fun b => (Finset.univ.filter (fun w => G.Adj b w)).card)
          (fun b _ => hdeg' b)
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hB3] at h
        omega
      have hE3sum : (∑ b ∈ B, (Finset.univ.filter (fun w => G.Adj b w)).card)
          = 3 + (∑ b ∈ B, (B.filter (fun w => G.Adj b w)).card)
            + (∑ b ∈ B, (A.filter (fun w => G.Adj b w)).card) := by
        have hcong : (∑ b ∈ B, (Finset.univ.filter (fun w => G.Adj b w)).card)
            = ∑ b ∈ B, (1 + (B.filter (fun w => G.Adj b w)).card
              + (A.filter (fun w => G.Adj b w)).card) :=
          Finset.sum_congr rfl hsplitB
        rw [hcong, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hB3]
        omega
      have hpB2 : 2 * (∑ b ∈ B, (B.filter (fun w => G.Adj b w)).card) ≤ 6 := by
        have h := hpair B
        have hprod : B.card * (B.card - 1) = 6 := by simp only [hB3]
        omega
      have hBApos : 0 < ∑ b ∈ B, (A.filter (fun w => G.Adj b w)).card := by omega
      obtain ⟨b, hb, hbne⟩ : ∃ b ∈ B, (A.filter (fun w => G.Adj b w)).card ≠ 0 := by
        by_contra hc
        have hz : ∀ b ∈ B, (A.filter (fun w => G.Adj b w)).card = 0 := by
          intro b hb
          by_contra hne
          exact hc ⟨b, hb, hne⟩
        have hzero := Finset.sum_eq_zero hz
        omega
      have hbpos : 0 < (A.filter (fun w => G.Adj b w)).card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hbpos
      have hadj : G.Adj b a := (Finset.mem_filter.mp ha).2
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
      have hac : G.Adj a c := hE1 a haA c hc
      have hOutc : (Finset.univ.filter (fun w => G.Adj c w)) = B := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          have hcx : G.Adj c x := (Finset.mem_filter.mp hx).2
          by_cases hxu : G.Adj x u
          · exact (hBmem x).mpr hxu
          by_cases hxA : x ∈ A
          · exact absurd (hE1 x hxA c hc) (hnodig c x hcx)
          by_cases hxu2 : x = u
          · subst hxu2
            exact absurd hcx ((hCmem c).mp hc).2.2
          by_cases hxC : x ∈ C
          · exact absurd (hE2 x hxC c hcx) (by
              intro hcA
              exact (Finset.disjoint_left.mp hdisjAC hcA) hc)
          · have hxC2 : x ∈ C := (hCmem x).mpr ⟨hxu2, fun h => hxA ((hAmem x).mpr h), hxu⟩
            exact absurd hxC2 hxC
        · have h := hdeg' c
          omega
      have hcb : G.Adj c b := by
        have hbmem : b ∈ Finset.univ.filter (fun w => G.Adj c w) := by
          rw [hOutc]
          exact hb
        exact (Finset.mem_filter.mp hbmem).2
      have hne_ba : b ≠ a := fun h => hloop a (h ▸ hadj)
      have hne_ac : a ≠ c := by
        intro h
        subst h
        exact (Finset.disjoint_left.mp hdisjAC haA) hc
      have hne_bc : b ≠ c := by
        intro h
        subst h
        exact (Finset.disjoint_left.mp hdisjBC hb) hc
      exact (htri ⟨b, a, c, hadj, hac, hcb, hne_ba, hne_ac, hne_bc⟩).elim

