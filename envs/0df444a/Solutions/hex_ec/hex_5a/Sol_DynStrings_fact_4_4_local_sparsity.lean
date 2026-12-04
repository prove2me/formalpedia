-- Prove2me | solution 1 for DynStrings.fact_4_4_local_sparsity
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T18:06:09.267236+00:00
-- url     : https://prove2.me/submissions/0afda432-03cc-46e7-97db-a368c330d1db

import Definitions.hex_1b.hex_4c.Def_DynStrings_Parse

open DynStrings

variable {α : Type}

private theorem cuts_increasing (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) :
    (cuts lt k w).Pairwise (· < ·) := by
  unfold cuts
  exact List.Pairwise.filter _ List.pairwise_lt_range

private theorem mem_cuts {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a : ℕ} :
    a ∈ cuts lt k w ↔ a ≤ w.length ∧ IsCut lt k w a := by
  classical
  simp [cuts]

private theorem mem_of_mem_frag {w : List (StrSym α)} {a b : ℕ} {A : StrSym α}
    (h : A ∈ frag w a b) : A ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

variable [DecidableEq α]

private theorem group_sublist {w g : List (StrSym α)}
    (hg : g ∈ w.splitBy (fun a b => decide (a = b))) : g.Sublist w := by
  have h := List.sublist_flatten_of_mem hg
  rwa [List.flatten_splitBy] at h

private theorem group_eq_head {w g : List (StrSym α)} {B A : StrSym α}
    (hg : B :: g ∈ w.splitBy (fun a b => decide (a = b))) (hA : A ∈ B :: g) : A = B := by
  have hc : (B :: g).IsChain Eq := (List.isChain_of_mem_splitBy hg).imp (by simp)
  rcases List.mem_cons.mp hA with h | h
  · exact h
  · exact ((List.pairwise_cons.mp hc.pairwise).1 A h).symm

private theorem frag_length {β : Type} (w : List β) {a b : ℕ} (hb : b ≤ w.length) :
    (frag w a b).length = b - a := by
  simp only [frag, List.length_take, List.length_drop]
  exact min_eq_left (Nat.sub_le_sub_right hb _)

private theorem frag_join {β : Type} (w : List β) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    frag w a b ++ frag w b c = frag w a c := by
  dsimp [frag]
  rw [show c - a = b - a + (c - b) by omega, List.take_add, List.drop_drop]
  rw [show a + (b - a) = b by omega]

omit [DecidableEq α] in
private theorem valL_eq_flatten (w : List (StrSym α)) :
    StrSym.valL w = (w.map StrSym.val).flatten := by
  induction w with
  | nil => rfl
  | cons A w ih => simp [StrSym.valL, ih]

omit [DecidableEq α] in
private theorem valL_append (u v : List (StrSym α)) :
    StrSym.valL (u ++ v) = StrSym.valL u ++ StrSym.valL v := by
  simp [valL_eq_flatten, List.flatten_append]

omit [DecidableEq α] in
private theorem valL_flatten (L : List (List (StrSym α))) :
    StrSym.valL L.flatten = (L.map StrSym.valL).flatten := by
  induction L with
  | nil => rfl
  | cons g L ih => simp [valL_append, ih]

omit [DecidableEq α] in
private theorem valL_replicate (r : ℕ) (A : StrSym α) :
    StrSym.valL (List.replicate r A) = (List.replicate r A.val).flatten := by
  simp [valL_eq_flatten, List.map_replicate]

open Classical in
private noncomputable def runPiece (k : ℕ) : List (StrSym α) → List (StrSym α)
  | [] => []
  | A :: rest => if 2 ≤ (A :: rest).length ∧ Active k A
      then [.run A (A :: rest).length] else A :: rest

private theorem runPiece_preserves (k : ℕ) {w g : List (StrSym α)}
    (hg : g ∈ w.splitBy (fun a b => decide (a = b))) :
    StrSym.valL (runPiece k g) = StrSym.valL g := by
  cases g with
  | nil => rfl
  | cons A g =>
    simp only [runPiece]
    split
    next _ =>
      have he : A :: g = List.replicate (A :: g).length A :=
        List.eq_replicate_of_mem (fun B hB => group_eq_head hg hB)
      have he' := congrArg StrSym.valL he
      rw [valL_replicate] at he'
      simpa [StrSym.valL, StrSym.val] using he'.symm
    next _ => rfl

private theorem runRound_as_flatMap (k : ℕ) (w : List (StrSym α)) :
    runRound k w = (w.splitBy (fun a b => decide (a = b))).flatMap (runPiece k) := by
  unfold runRound
  apply List.flatMap_congr
  intro g _
  cases g <;> simp only [runPiece]

private theorem val_runRound (k : ℕ) (w : List (StrSym α)) :
    StrSym.valL (runRound k w) = StrSym.valL w := by
  let G := w.splitBy (fun a b : StrSym α => decide (a = b))
  have h : StrSym.valL (runRound k w) = StrSym.valL G.flatten := by
    rw [runRound_as_flatMap]
    change StrSym.valL (G.flatMap (runPiece k)) = _
    rw [List.flatMap_def, valL_flatten, List.map_map, valL_flatten]
    congr 1
    apply List.map_congr_left
    intro g hg
    exact runPiece_preserves k hg
  simpa only [G, List.flatten_splitBy] using h

omit [DecidableEq α] in
private theorem cuts_endpoints (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) :
    ∃ L : List ℕ, cuts lt k w = 0 :: L ∧ (0 :: L).getLast (by simp) = w.length := by
  have hzero : 0 ∈ cuts lt k w := mem_cuts.mpr ⟨Nat.zero_le _, Or.inl rfl⟩
  have hend : w.length ∈ cuts lt k w := mem_cuts.mpr ⟨le_rfl, Or.inr (Or.inl rfl)⟩
  have hsorted := cuts_increasing lt k w
  cases heq : cuts lt k w with
  | nil => simp [heq] at hzero
  | cons c L =>
    rw [heq] at hzero hsorted hend
    have hc : c = 0 := by
      rcases List.mem_cons.mp hzero with h | h
      · exact h.symm
      · exact (Nat.not_lt_zero _ ((List.pairwise_cons.mp hsorted).1 0 h)).elim
    subst c
    refine ⟨L, rfl, le_antisymm ?_ ?_⟩
    · exact (mem_cuts.mp (by rw [heq]; exact List.getLast_mem _)).1
    · rw [List.getLast_eq_getElem]
      obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hend
      have hj : (0 :: L).length - 1 < (0 :: L).length := by simp
      rcases eq_or_lt_of_le (show i ≤ (0 :: L).length - 1 by omega) with he | hi'
      · subst i
        exact hval.ge
      · exact hval ▸ (List.pairwise_iff_getElem.mp hsorted i ((0 :: L).length - 1) hi hj hi').le

omit [DecidableEq α] in
private theorem block_valid {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w) :
    a < b ∧ b ≤ w.length := by
  let L := cuts lt k w
  change (a, b) ∈ L.zip L.tail at h
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h
  rw [List.getElem_zip, List.getElem_tail] at heq
  have hlen : j + 1 < L.length := by
    simp only [List.length_zip, List.length_tail] at hj
    omega
  have hj' : j < L.length := Nat.lt_of_succ_lt hlen
  have ha : L[j] = a := congrArg Prod.fst heq
  have hb : L[j + 1] = b := congrArg Prod.snd heq
  have hp : L.Pairwise (· < ·) := cuts_increasing lt k w
  exact ⟨(congrArg₂ (· < ·) ha hb).mp
    (List.pairwise_iff_getElem.mp hp j (j + 1) hj' hlen (Nat.lt_succ_self _)),
    (mem_cuts.mp (hb ▸ List.getElem_mem hlen)).1⟩

private def blockRoot (w : List (StrSym α)) (p : ℕ × ℕ) : StrSym α :=
  if 2 ≤ p.2 - p.1 then .tuple (frag w p.1 p.2)
  else (frag w p.1 p.2).headD (.tuple [])

omit [DecidableEq α] in
private theorem block_as_map (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (w : List (StrSym α)) :
    blockRound lt k w = (blockIntervals lt k w).map (blockRoot w) := by
  calc
    _ = (blockIntervals lt k w).flatMap (fun p => [blockRoot w p]) := by
      unfold blockRound
      apply List.flatMap_congr
      rintro ⟨a, b⟩ hp
      have ⟨hab, hb⟩ := block_valid hp
      dsimp [blockRoot]
      split
      next _ => rfl
      next h =>
        have hlen : (frag w a b).length = 1 := by rw [frag_length w hb]; omega
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
        simp [hx]
    _ = _ := by
      rw [List.flatMap_def]
      change ((blockIntervals lt k w).map ((fun c => [c]) ∘ blockRoot w)).flatten = _
      rw [← List.map_map, ← List.flatMap_def, List.flatMap_singleton']

omit [DecidableEq α] in
private theorem blockRoot_expands (w : List (StrSym α)) {a b : ℕ} (hab : a < b)
    (hb : b ≤ w.length) :
    (blockRoot w (a, b)).val = StrSym.valL (frag w a b) := by
  dsimp [blockRoot]
  split
  next _ => rfl
  next h =>
    have hlen : (frag w a b).length = 1 := by rw [frag_length w hb]; omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    simp [hx, StrSym.valL]

private theorem fragments_prefix {β : Type} (w : List β) {L : List ℕ}
    (hs : L.Pairwise (· < ·)) {j : ℕ} (hj : j < L.length) :
    (((L.zip L.tail).take j).map (fun p => frag w p.1 p.2)).flatten =
      frag w (L.headD 0) L[j] := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a L ih =>
    cases j with
    | zero => simp [frag]
    | succ j =>
      cases L with
      | nil => simp at hj
      | cons b L =>
        have hj' : j < (b :: L).length := Nat.lt_of_succ_lt_succ hj
        have hab : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
        have htail := (List.pairwise_cons.mp hs).2
        have hbc : b ≤ (b :: L)[j] := by
          cases j with
          | zero => simp
          | succ j =>
            have hh : (b :: L)[j + 1] ∈ L := by simp
            exact ((List.pairwise_cons.mp htail).1 _ hh).le
        simp only [List.tail_cons, List.zip_cons_cons, List.take_succ_cons, List.map_cons,
          List.flatten_cons, List.headD_cons, List.getElem_cons_succ]
        have hh := ih htail hj'
        simp only [List.tail_cons, List.headD_cons] at hh
        rw [hh]
        exact frag_join w hab.le hbc

omit [DecidableEq α] in
private theorem block_prefix (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (w : List (StrSym α)) {j : ℕ} (hj : j < (cuts lt k w).length) :
    StrSym.valL ((blockRound lt k w).take j) =
      StrSym.valL (w.take (cuts lt k w)[j]) := by
  classical
  let L := cuts lt k w
  have hL : L.Pairwise (· < ·) := cuts_increasing lt k w
  have hfirst : L.headD 0 = 0 := by
    obtain ⟨rest, heq, _⟩ := cuts_endpoints lt k w
    simp [L, heq]
  have hflat := fragments_prefix w hL hj
  rw [hfirst] at hflat
  rw [block_as_map, ← List.map_take, valL_eq_flatten, List.map_map]
  change (((L.zip L.tail).take j).map (StrSym.val ∘ blockRoot w)).flatten = _
  have heq : ((L.zip L.tail).take j).map (StrSym.val ∘ blockRoot w) =
      ((L.zip L.tail).take j).map (fun p => StrSym.valL (frag w p.1 p.2)) := by
    apply List.map_congr_left
    rintro ⟨a, b⟩ h
    obtain ⟨hab, hb⟩ := block_valid (List.mem_of_mem_take h)
    exact blockRoot_expands w hab hb
  rw [heq]
  change (((L.zip L.tail).take j).map (StrSym.valL ∘ fun p => frag w p.1 p.2)).flatten = _
  rw [← List.map_map, ← valL_flatten, hflat]
  simp [frag, L]

omit [DecidableEq α] in
private theorem val_blockRound (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) : StrSym.valL (blockRound lt k w) = StrSym.valL w := by
  obtain ⟨L, hL, hl⟩ := cuts_endpoints lt k w
  have hne : cuts lt k w ≠ [] := by simp [hL]
  have hlen : (blockRound lt k w).length = (cuts lt k w).length - 1 := by
    rw [block_as_map, blockIntervals, List.length_map, List.length_zip, hL]
    simp
  have hj : (blockRound lt k w).length < (cuts lt k w).length := by
    rw [hL] at hlen ⊢
    simp at hlen ⊢
    omega
  have hlast : (cuts lt k w).getLast hne = w.length := by simpa [hL] using hl
  have hidx : (cuts lt k w)[(blockRound lt k w).length] = w.length := calc
    _ = (cuts lt k w).getLast hne :=
      by simp only [List.getLast_eq_getElem, hlen]
    _ = _ := hlast
  have h := block_prefix lt k w hj
  simpa only [List.take_length, hidx] using h

private theorem val_level (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : StrSym.valL (level lt X k) = X := by
  induction k with
  | zero =>
    rw [level]
    induction X with
    | nil => rfl
    | cons a X ih => simp [StrSym.valL, StrSym.val, ih]
  | succ k ih =>
    rw [level, DynStrings.round]
    split
    · rw [val_runRound, ih]
    · rw [val_blockRound, ih]

omit [DecidableEq α] in
private theorem mem_len_le_valL {w : List (StrSym α)} {A : StrSym α} (hA : A ∈ w) :
    A.len ≤ (StrSym.valL w).length := by
  rw [StrSym.len, valL_eq_flatten]
  exact (List.sublist_flatten_of_mem (List.mem_map.mpr ⟨A, hA, rfl⟩)).length_le

private theorem level_len_pos (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : ∀ A ∈ level lt X k, 0 < A.len := by
  induction k with
  | zero =>
    intro A hA
    rw [level] at hA
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hA
    simp [StrSym.len, StrSym.val]
  | succ k ih =>
    intro A hA
    rw [level, DynStrings.round] at hA
    split at hA
    next _ =>
      obtain ⟨g, hg, hgA⟩ := List.mem_flatMap.mp hA
      have hs := group_sublist hg
      cases g with
      | nil => simp at hgA
      | cons B g =>
        dsimp only at hgA
        split at hgA
        next hc =>
          simp only [List.mem_singleton] at hgA
          subst A
          have hB := ih B (hs.subset (by simp))
          have hm : B.val ∈ List.replicate (B :: g).length B.val := by simp
          exact hB.trans_le (List.sublist_flatten_of_mem hm).length_le
        next _ => exact ih A (hs.subset hgA)
    next _ =>
      obtain ⟨⟨a, b⟩, hab, hp⟩ := List.mem_flatMap.mp hA
      dsimp only at hp
      split at hp
      next _ =>
        simp only [List.mem_singleton] at hp
        subst A
        obtain ⟨hab', hb⟩ := block_valid hab
        have hlen : 0 < (frag (level lt X k) a b).length := by
          rw [frag_length _ hb]
          omega
        let B := (frag (level lt X k) a b)[0]'hlen
        have hm : B ∈ frag (level lt X k) a b := List.getElem_mem hlen
        exact (ih B (mem_of_mem_frag hm)).trans_le (mem_len_le_valL hm)
      next _ => exact ih A (mem_of_mem_frag hp)

private theorem bnd_step (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k i : ℕ) (hi : i < (level lt X k).length) :
    bnd lt X k (i + 1) = bnd lt X k i + ((level lt X k)[i]).len := by
  unfold bnd
  rw [List.take_succ_eq_append_getElem hi, valL_append, List.length_append]
  simp [StrSym.valL, StrSym.len]

private theorem bnd_strict (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ (level lt X k).length) :
    bnd lt X k i < bnd lt X k j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < (level lt X k).length := by omega
    have hstep := bnd_step lt X k j hj'
    have hpos := level_len_pos lt X k _ (List.getElem_mem hj')
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | h
    · omega
    · have hprev := ih h (by omega)
      omega

private theorem bnd_order (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hi : i ≤ (level lt X k).length)
    (hj : j ≤ (level lt X k).length) :
    bnd lt X k i ≤ bnd lt X k j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra! hh
    exact (not_lt_of_ge h) (bnd_strict lt X k hh hi)
  · intro h
    rcases eq_or_lt_of_le h with rfl | hh
    · rfl
    · exact (bnd_strict lt X k hh hj).le

private theorem bnd_inj (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i j : ℕ} (hi : i ≤ (level lt X k).length)
    (hj : j ≤ (level lt X k).length) (h : bnd lt X k i = bnd lt X k j) : i = j :=
  le_antisymm ((bnd_order lt X k hi hj).1 h.le) ((bnd_order lt X k hj hi).1 h.ge)

private theorem bnd_full (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : bnd lt X k (level lt X k).length = X.length := by
  simp [bnd, val_level]

private theorem bnd_le_text (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) {i : ℕ} (hi : i ≤ (level lt X k).length) : bnd lt X k i ≤ X.length :=
  (bnd_full lt X k) ▸ (bnd_order lt X k hi le_rfl).2 hi

private theorem even_level_step (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) {k : ℕ} (hk : Odd k) :
    level lt X (k + 1) = blockRound lt (k + 1) (level lt X k) := by
  rw [level, DynStrings.round, if_neg]
  have := Nat.odd_iff.mp hk
  omega

private theorem runPiece_prefix (k : ℕ) {w g : List (StrSym α)}
    (hg : g ∈ w.splitBy (fun a b => decide (a = b)))
    (j : ℕ) (hj : j ≤ (runPiece k g).length) :
    ∃ i ≤ g.length, StrSym.valL ((runPiece k g).take j) = StrSym.valL (g.take i) := by
  have hfull := runPiece_preserves k hg
  cases g with
  | nil =>
    have : j = 0 := by simpa [runPiece] using hj
    subst j
    exact ⟨0, by simp, rfl⟩
  | cons A g =>
    simp only [runPiece] at hj hfull ⊢
    split at hj
    next h =>
      rw [if_pos h] at hfull ⊢
      simp only [List.length_singleton] at hj
      rcases eq_or_lt_of_le hj with rfl | hj
      · exact ⟨(A :: g).length, le_rfl, by simpa using hfull⟩
      · have : j = 0 := by omega
        subst j
        exact ⟨0, Nat.zero_le _, rfl⟩
    next h =>
      rw [if_neg h]
      exact ⟨j, hj, rfl⟩

omit [DecidableEq α] in
private theorem prefix_of_flatMap (f : List (StrSym α) → List (StrSym α))
    (G : List (List (StrSym α)))
    (hfull : ∀ g ∈ G, StrSym.valL (f g) = StrSym.valL g)
    (hprefix : ∀ g ∈ G, ∀ j ≤ (f g).length,
      ∃ i ≤ g.length, StrSym.valL ((f g).take j) = StrSym.valL (g.take i))
    (j : ℕ) (hj : j ≤ (G.flatMap f).length) :
    ∃ i ≤ G.flatten.length, StrSym.valL ((G.flatMap f).take j) =
      StrSym.valL (G.flatten.take i) := by
  induction G generalizing j with
  | nil =>
    have : j = 0 := by simpa using hj
    subst j
    exact ⟨0, by simp, rfl⟩
  | cons g G ih =>
    simp only [List.flatMap_cons, List.flatten_cons] at hj ⊢
    by_cases hh : j ≤ (f g).length
    · obtain ⟨i, hi, heq⟩ := hprefix g (by simp) j hh
      refine ⟨i, by simp only [List.length_append]; omega, ?_⟩
      rw [List.take_append_of_le_length hh, List.take_append_of_le_length hi, heq]
    · let t := j - (f g).length
      obtain ⟨i, hi, heq⟩ := ih
        (fun g' hg' => hfull g' (by simp [hg']))
        (fun g' hg' => hprefix g' (by simp [hg']))
        t (by simp only [List.length_append] at hj; dsimp [t]; omega)
      refine ⟨g.length + i, by simpa only [List.length_append] using Nat.add_le_add_left hi g.length, ?_⟩
      have ht : j = (f g).length + t := by dsimp [t]; omega
      rw [ht, List.take_add, List.take_add, List.take_append_of_le_length le_rfl,
        List.take_append_of_le_length le_rfl, List.take_length, List.take_length,
        List.drop_left, List.drop_left, valL_append, valL_append, hfull g (by simp), heq]

private theorem run_prefix (k : ℕ) (w : List (StrSym α)) {j : ℕ}
    (hj : j ≤ (runRound k w).length) :
    ∃ i ≤ w.length, StrSym.valL ((runRound k w).take j) = StrSym.valL (w.take i) := by
  let G := w.splitBy (fun a b : StrSym α => decide (a = b))
  have heq : runRound k w = G.flatMap (runPiece k) := runRound_as_flatMap k w
  obtain ⟨i, hi, h⟩ := prefix_of_flatMap (runPiece k) G
    (fun _ hg => runPiece_preserves k hg) (fun _ hg => runPiece_prefix k hg)
    j (heq ▸ hj)
  dsimp only [G] at hi h
  rw [List.flatten_splitBy] at hi h
  exact ⟨i, hi, heq.symm ▸ h⟩

private theorem run_boundaries_subset (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) (hk : (k + 1) % 2 = 1) :
    boundaries lt S (k + 1) ⊆ boundaries lt S k := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have heq : level lt S (k + 1) = runRound (k + 1) (level lt S k) := by
    rw [level, DynStrings.round, if_pos hk]
  have hj' : j ≤ (runRound (k + 1) (level lt S k)).length := by
    rw [← heq]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  obtain ⟨i, hi, h⟩ := run_prefix (k + 1) (level lt S k) hj'
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), by
    unfold bnd
    rw [heq, h]⟩

private theorem bnd_cut_interval (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) {a b : ℕ} (ha : a ≤ b) (hb : b ≤ (level lt S k).length) :
    (boundaries lt S k ∩ Finset.Icc (bnd lt S k a) (bnd lt S k b)).card = b - a + 1 := by
  have he : boundaries lt S k ∩ Finset.Icc (bnd lt S k a) (bnd lt S k b) =
      (Finset.Icc a b).image (bnd lt S k) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy, hY⟩ := Finset.mem_inter.mp hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hj' : j ≤ (level lt S k).length := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hY
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr
        ⟨(bnd_order lt S k (ha.trans hb) hj').1 h₁, (bnd_order lt S k hj' hb).1 h₂⟩, rfl⟩
    · intro hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨j,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (h₂.trans hb)), rfl⟩,
        Finset.mem_Icc.mpr ⟨(bnd_order lt S k (ha.trans hb) (h₂.trans hb)).2 h₁,
          (bnd_order lt S k (h₂.trans hb) hb).2 h₂⟩⟩
  rw [he, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro i hi j hj h
    exact bnd_inj lt S k ((Finset.mem_Icc.mp hi).2.trans hb)
      ((Finset.mem_Icc.mp hj).2.trans hb) h

-- A bound between actual phrase boundaries suffices for any text interval.
private theorem span_to_interval (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ)
    (hspan : ∀ a b : ℕ, a ≤ b → b ≤ (level lt S k).length →
      ((b - a : ℕ) : ℝ) < 1 + 4 * ((bnd lt S k b - bnd lt S k a : ℕ) : ℝ) / ell (k + 1))
    (i j : ℕ) (hij : i ≤ j) :
    ((boundaries lt S k ∩ Finset.Icc i j).card : ℝ) <
      2 + (4 * ((j - i + 1 : ℕ) : ℝ) - 4) / ell (k + 1) := by
  let T := boundaries lt S k ∩ Finset.Icc i j
  have hell : 0 < ell (k + 1) := by unfold ell; positivity
  have hnum : 4 * ((j - i + 1 : ℕ) : ℝ) - 4 = 4 * ((j - i : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hnum]
  by_cases h : T.Nonempty
  · let x := T.min' h
    let y := T.max' h
    have hx := Finset.min'_mem T h
    have hy := Finset.max'_mem T h
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1
    obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
    have ha' : a ≤ (level lt S k).length := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    have hb' : b ≤ (level lt S k).length := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have hab : a ≤ b := (bnd_order lt S k ha' hb').1 (hax ▸ hby ▸ Finset.min'_le T y hy)
    have hsub : T ⊆ boundaries lt S k ∩ Finset.Icc (bnd lt S k a) (bnd lt S k b) := by
      intro z hz
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
        Finset.mem_Icc.mpr ⟨hax ▸ Finset.min'_le T z hz, hby ▸ Finset.le_max' T z hz⟩⟩
    have hcard : T.card ≤ b - a + 1 := (Finset.card_le_card hsub).trans
      (bnd_cut_interval lt S k hab hb').le
    have hcardR : (T.card : ℝ) ≤ ((b - a : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    have hlen : bnd lt S k b - bnd lt S k a ≤ j - i := by
      have hleft := (Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2).1
      have hright := (Finset.mem_Icc.mp (Finset.mem_inter.mp hy).2).2
      omega
    have hr := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hlen : ((bnd lt S k b - bnd lt S k a : ℕ) : ℝ) ≤ (j - i : ℕ))
        (by norm_num : (0 : ℝ) ≤ 4)) hell.le
    change (T.card : ℝ) < _
    linarith only [hcardR, hspan a b hab hb', hr]
  · have hT : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    change (T.card : ℝ) < _
    rw [hT, Finset.card_empty, Nat.cast_zero]
    have hpos : 0 ≤ 4 * ((j - i : ℕ) : ℝ) / ell (k + 1) := by positivity
    linarith

private def PausedAt (k : ℕ) (w : List (StrSym α)) (i : ℕ) : Prop :=
  ∃ A, w[i]? = some A ∧ ¬ Active k A

private def NearPaused (k : ℕ) (w : List (StrSym α)) (j : ℕ) : Prop :=
  PausedAt k w (j - 1) ∨ PausedAt k w j

private noncomputable def pausedIndices (k : ℕ) (w : List (StrSym α)) (a b : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.Ico a b).filter (PausedAt k w)

-- An active local-minimum cut cannot have a cut immediately before it.
omit [DecidableEq α] in
private theorem predecessor_not_cut (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) {k j : ℕ} (hkEven : Even k) (hk₂ : 2 ≤ k)
    {w : List (StrSym α)} (hj : 0 < j) (hjn : j < w.length)
    (hcut : IsCut lt k w j) (hactive : ¬ NearPaused k w j) : ¬ IsCut lt k w (j - 1) := by
  have hlocal : 1 < j ∧ ∃ A B C, w[j - 2]? = some A ∧ w[j - 1]? = some B ∧
      w[j]? = some C ∧ lt k B A ∧ lt k B C := by
    rcases hcut with h0 | hn | ⟨_, _, hp | hp | hl⟩
    · omega
    · omega
    · exact (hactive (Or.inl hp)).elim
    · exact (hactive (Or.inr hp)).elim
    · exact hl
  obtain ⟨hj₂, A, B, C, hA, hB, hC, hBA, hBC⟩ := hlocal
  let inst : IsStrictTotalOrder (StrSym α) (lt k) := hlt.strictTotal k hkEven hk₂
  have hnotAB : ¬ lt k A B := asymm hBA
  have hactB : Active k B := by
    by_contra hn
    exact hactive (Or.inl ⟨B, hB, hn⟩)
  have hactA : Active k A := by
    by_contra hn
    exact hnotAB (hlt.pausedFirst k hkEven hk₂ A B hn hactB)
  have hindex : j - 1 - 1 = j - 2 := by omega
  intro hprev
  rcases hprev with h0 | hn | ⟨_, _, ⟨A', hA', hn⟩ | ⟨B', hB', hn⟩ | hl⟩
  · omega
  · omega
  · rw [hindex, hA] at hA'
    exact hn (Option.some.inj hA' ▸ hactA)
  · rw [hB] at hB'
    exact hn (Option.some.inj hB' ▸ hactB)
  · obtain ⟨_, D, A', B', _, hA', hB', _, hAB⟩ := hl
    rw [hindex, hA] at hA'
    rw [hB] at hB'
    exact hnotAB (Option.some.inj hA'.symm ▸ Option.some.inj hB'.symm ▸ hAB)

private noncomputable def keptCuts (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioo a b).filter (IsCut lt k w)

omit [DecidableEq α] in
private theorem cut_count_with_pauses (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) {k : ℕ} (hkEven : Even k) (hk₂ : 2 ≤ k)
    (w : List (StrSym α)) {a b : ℕ} (ha : IsCut lt k w a) (hb : b ≤ w.length) :
    let J := Finset.Ioo a b
    let C := keptCuts lt k w a b
    2 * C.card ≤ J.card + 2 * (pausedIndices k w a b).card := by
  classical
  let J := Finset.Ioo a b
  let C := keptCuts lt k w a b
  let P := pausedIndices k w a b
  let D := C.filter (NearPaused k w)
  have hDC : D ⊆ C := Finset.filter_subset _ _
  have hCJ : C ⊆ J := Finset.filter_subset _ _
  -- Charge each kept cut away from paused symbols to its removed predecessor.
  have hgood : (C \ D).card ≤ (J \ C).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => j - 1)
    · intro j hj
      obtain ⟨hjC, hjD⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨hjJ, hjcut⟩ := Finset.mem_filter.mp hjC
      obtain ⟨haj, hjb⟩ := Finset.mem_Ioo.mp hjJ
      have hactive : ¬ NearPaused k w j := fun h =>
        hjD (Finset.mem_filter.mpr ⟨hjC, h⟩)
      have hprev := predecessor_not_cut lt hlt hkEven hk₂ (by omega) (hjb.trans_le hb)
        hjcut hactive
      have hprev_a : a < j - 1 := by
        by_contra! h
        have he : j - 1 = a := by omega
        exact hprev (he.symm ▸ ha)
      change j - 1 ∈ J \ C
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ioo.mpr ⟨hprev_a, by omega⟩,
        fun hz => hprev (Finset.mem_filter.mp hz).2⟩
    · intro i hi j hj he
      have hi' := (Finset.mem_Ioo.mp (hCJ (Finset.mem_sdiff.mp hi).1)).1
      have hj' := (Finset.mem_Ioo.mp (hCJ (Finset.mem_sdiff.mp hj).1)).1
      change i - 1 = j - 1 at he
      omega
  -- A paused symbol at j can keep the cuts at j and j + 1.
  have hbadSub : D ⊆ (P.image (fun j : ℕ => j + 1)) ∪ P := by
    intro j hj
    obtain ⟨hjC, hnear⟩ := Finset.mem_filter.mp hj
    obtain ⟨haj, hjb⟩ := Finset.mem_Ioo.mp (hCJ hjC)
    rcases hnear with hp | hp
    · have hm : j - 1 ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hp⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j - 1, hm, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨haj.le, hjb⟩, hp⟩)
  have hbad : D.card ≤ 2 * P.card := calc
    _ ≤ (P.image (fun j => j + 1) ∪ P).card := Finset.card_le_card hbadSub
    _ ≤ (P.image (fun j => j + 1)).card + P.card := Finset.card_union_le _ _
    _ ≤ _ := by
      have hi := Finset.card_image_le (s := P) (f := fun j => j + 1)
      omega
  change 2 * C.card ≤ J.card + 2 * P.card
  have h₁ := Finset.card_sdiff_add_card_eq_card hDC
  have h₂ := Finset.card_sdiff_add_card_eq_card hCJ
  omega

private def symbolLength (w : List (StrSym α)) (i : ℕ) : ℕ :=
  (w[i]?.map StrSym.len).getD 0

private theorem span_sum_lengths (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ (level lt S k).length) :
    (∑ i ∈ Finset.Ico a b, (symbolLength (level lt S k) i : ℝ)) =
      (bnd lt S k b : ℝ) - (bnd lt S k a : ℝ) := by
  induction b with
  | zero =>
    have : a = 0 := Nat.eq_zero_of_le_zero hab
    subst a
    simp
  | succ b ih =>
    by_cases ha : a = b + 1
    · subst a
      simp
    · have hb' : b < (level lt S k).length := by omega
      have hsub : a ≤ b := by omega
      rw [Finset.sum_Ico_succ_top hsub, ih hsub hb'.le, bnd_step lt S k b hb']
      simp only [symbolLength, List.getElem?_eq_getElem hb', Option.map_some, Option.getD_some,
        Nat.cast_add]
      ring

private theorem pauses_fit_span (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ (level lt S k).length) :
    ((pausedIndices (k + 1) (level lt S k) a b).card : ℝ) * ell (k + 1) ≤
      (bnd lt S k b : ℝ) - (bnd lt S k a : ℝ) := by
  classical
  let w := level lt S k
  change ((pausedIndices (k + 1) w a b).card : ℝ) * ell (k + 1) ≤ _
  calc
    _ = ∑ _i ∈ pausedIndices (k + 1) w a b, ell (k + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ Finset.Ico a b, if PausedAt (k + 1) w i then ell (k + 1) else 0 := by
      rw [pausedIndices, Finset.sum_filter]
    _ ≤ ∑ i ∈ Finset.Ico a b, (symbolLength w i : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      split
      next h =>
        obtain ⟨A, hA, hp⟩ := h
        rw [symbolLength, hA, Option.map_some, Option.getD_some]
        exact (lt_of_not_ge hp).le
      next _ => positivity
    _ = _ := span_sum_lengths lt S k hab hb

private def cutIndex (L : List ℕ) (i : ℕ) : ℕ := L.getD i 0

private theorem cutIndex_eq {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    cutIndex L i = L[i] := by simp [cutIndex, List.getD, List.getElem?_eq_getElem hi]

private theorem cutIndex_strict {L : List ℕ} (h : L.Pairwise (· < ·))
    {i j : ℕ} (hij : i < j) (hj : j < L.length) : cutIndex L i < cutIndex L j := by
  rw [cutIndex_eq (hij.trans hj), cutIndex_eq hj]
  exact List.pairwise_iff_getElem.mp h i j (hij.trans hj) hj hij

omit [DecidableEq α] in
private theorem block_cut_count (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) {a b : ℕ} (hb : b < (cuts lt k w).length) :
    b - a - 1 ≤ (keptCuts lt k w (cutIndex (cuts lt k w) a) (cutIndex (cuts lt k w) b)).card := by
  classical
  let L := cuts lt k w
  have h := cuts_increasing lt k w
  rw [← Nat.card_Ioo a b]
  apply Finset.card_le_card_of_injOn (cutIndex L)
  · intro i hi
    obtain ⟨hai, hib⟩ := Finset.mem_Ioo.mp hi
    have hil := hib.trans hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
      ⟨cutIndex_strict h hai hil, cutIndex_strict h hib hb⟩,
      (mem_cuts.mp (cutIndex_eq (L := L) hil ▸ List.getElem_mem hil)).2⟩
  · intro i hi j hj he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (ne_of_lt (cutIndex_strict h hij ((Finset.mem_Ioo.mp hj).2.trans hb)) he).elim
    · exact hij
    · exact (ne_of_gt (cutIndex_strict h hij ((Finset.mem_Ioo.mp hi).2.trans hb)) he).elim

private theorem ell_odd_step {k : ℕ} (hk : (k + 1) % 2 = 1) :
    ell (k + 2) = ell (k + 1) := by
  unfold ell
  congr 1
  omega

private theorem ell_even_step {k : ℕ} (hk : Odd k) :
    ell (k + 2) = ell (k + 1) * (4 / 3 : ℝ) := by
  have hodd := Nat.odd_iff.mp hk
  unfold ell
  rw [show ((((k + 2 + 1) / 2 : ℕ) : ℤ) - 1) =
    ((((k + 1 + 1) / 2 : ℕ) : ℤ) - 1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]

private theorem even_span (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) (S : List α) (k : ℕ) (hk : Odd k)
    (hprev : ∀ i j : ℕ, i ≤ j → j ≤ S.length →
      ((boundaries lt S k ∩ Finset.Icc i j).card : ℝ) <
        2 + (4 * ((j - i + 1 : ℕ) : ℝ) - 4) / ell (k + 1))
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ (level lt S (k + 1)).length) :
    ((b - a : ℕ) : ℝ) < 1 + 4 * ((bnd lt S (k + 1) b - bnd lt S (k + 1) a : ℕ) : ℝ) /
      ell (k + 1 + 1) := by
  have hell : 0 < ell (k + 1) := by unfold ell; positivity
  have hell' : 0 < ell (k + 1 + 1) := by unfold ell; positivity
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  let w := level lt S k
  let L := cuts lt (k + 1) w
  let x := cutIndex L a
  let y := cutIndex L b
  have hlen : (level lt S (k + 1)).length = L.length - 1 := by
    rw [even_level_step lt S hk, block_as_map, List.length_map, blockIntervals,
      List.length_zip, List.length_tail]
    exact min_eq_right (Nat.sub_le _ _)
  have hb' : b < L.length := by
    rw [hlen] at hb
    have hLn : 0 < L.length := by
      obtain ⟨G, hG, _⟩ := cuts_endpoints lt (k + 1) w
      change 0 < (cuts lt (k + 1) w).length
      rw [hG]
      simp
    omega
  have ha' : a < L.length := hab'.trans hb'
  have hx : x ∈ L := by dsimp [x]; rw [cutIndex_eq ha']; exact List.getElem_mem ha'
  have hy : y ∈ L := by dsimp [y]; rw [cutIndex_eq hb']; exact List.getElem_mem hb'
  have hcut : IsCut lt (k + 1) w x := (mem_cuts.mp hx).2
  have hylen : y ≤ w.length := (mem_cuts.mp hy).1
  have hxy : x < y := cutIndex_strict (cuts_increasing lt (k + 1) w) hab' hb'
  have hpref (j : ℕ) (hj : j < L.length) :
      bnd lt S (k + 1) j = bnd lt S k (cutIndex L j) := by
    rw [cutIndex_eq hj]
    unfold bnd
    rw [even_level_step lt S hk]
    exact congrArg List.length (block_prefix lt (k + 1) w hj)
  rw [hpref a ha', hpref b hb']
  let W := bnd lt S k y - bnd lt S k x
  change (((b - a : ℕ) : ℝ)) < 1 + 4 * (W : ℝ) / ell (k + 1 + 1)
  have hodd := Nat.odd_iff.mp hk
  have hEven : Even (k + 1) := Nat.even_iff.mpr (by omega)
  have hk₂ : 2 ≤ k + 1 := by omega
  let C := keptCuts lt (k + 1) w x y
  let P := pausedIndices (k + 1) w x y
  have hcount : 2 * C.card ≤ y - x - 1 + 2 * P.card := by
    simpa only [Nat.card_Ioo] using cut_count_with_pauses lt hlt hEven hk₂ w hcut hylen
  have hle : b - a - 1 ≤ C.card := block_cut_count lt (k + 1) w hb'
  have hcountR : (2 : ℝ) * ((b - a - 1 : ℕ) : ℝ) ≤
      ((y - x - 1 : ℕ) : ℝ) + 2 * (P.card : ℝ) := by
    exact_mod_cast (show 2 * (b - a - 1) ≤ y - x - 1 + 2 * P.card by omega)
  have hbnd : bnd lt S k x ≤ bnd lt S k y :=
    (bnd_order lt S k (hxy.le.trans hylen) hylen).2 hxy.le
  have hLen : ((W : ℝ)) = (bnd lt S k y : ℝ) - (bnd lt S k x : ℝ) := Nat.cast_sub hbnd
  have hP : (P.card : ℝ) ≤ (W : ℝ) / ell (k + 1) := by
    apply (le_div_iff₀ hell).2
    rw [hLen]
    exact pauses_fit_span lt S k hxy.le hylen
  have hOld := hprev (bnd lt S k x) (bnd lt S k y) hbnd (bnd_le_text lt S k hylen)
  rw [bnd_cut_interval lt S k hxy.le hylen] at hOld
  change (((y - x + 1 : ℕ) : ℝ)) < 2 + (4 * ((W + 1 : ℕ) : ℝ) - 4) / ell (k + 1) at hOld
  push_cast at hOld
  have hOld' : ((y - x - 1 : ℕ) : ℝ) < 4 * (W : ℝ) / ell (k + 1) := by
    have he : ((y - x : ℕ) : ℝ) = ((y - x - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show y - x = y - x - 1 + 1 by omega)
    rw [he, show 4 * ((W : ℝ) + 1) - 4 = 4 * (W : ℝ) by ring] at hOld
    linarith only [hOld]
  have hNew : ((b - a : ℕ) : ℝ) = ((b - a - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show b - a = b - a - 1 + 1 by omega)
  have hratio : 4 * (W : ℝ) / ell (k + 1 + 1) = 3 * ((W : ℝ) / ell (k + 1)) := by
    rw [ell_even_step hk]
    ring
  rw [hNew, hratio]
  rw [show 4 * (W : ℝ) / ell (k + 1) = 4 * ((W : ℝ) / ell (k + 1)) by ring] at hOld'
  linarith only [hcountR, hP, hOld']

private theorem interval_sparse (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) (S : List α) (k : ℕ) :
    ∀ i j : ℕ, i ≤ j → j ≤ S.length →
      ((boundaries lt S k ∩ Finset.Icc i j).card : ℝ) <
        2 + (4 * ((j - i + 1 : ℕ) : ℝ) - 4) / ell (k + 1) := by
  induction k with
  | zero =>
    intro i j hij _
    have hc := Finset.card_le_card (Finset.inter_subset_right (s₁ := boundaries lt S 0) (s₂ := Finset.Icc i j))
    rw [Nat.card_Icc] at hc
    have h : ((boundaries lt S 0 ∩ Finset.Icc i j).card : ℝ) ≤ ((j - i : ℕ) : ℝ) + 1 := by
      exact_mod_cast (hc.trans (show j + 1 - i ≤ j - i + 1 by omega))
    have hell : ell 1 = 1 := by norm_num [ell]
    rw [hell, div_one]
    push_cast
    linarith only [h, (Nat.cast_nonneg (j - i) : (0 : ℝ) ≤ (j - i : ℕ))]
  | succ k ih =>
    by_cases hk : (k + 1) % 2 = 1
    · intro i j hij hj
      have hsub : boundaries lt S (k + 1) ∩ Finset.Icc i j ⊆
          boundaries lt S k ∩ Finset.Icc i j := by
        intro x hx
        obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨run_boundaries_subset lt S k hk h₁, h₂⟩
      rw [ell_odd_step hk]
      exact (by exact_mod_cast Finset.card_le_card hsub :
        ((boundaries lt S (k + 1) ∩ Finset.Icc i j).card : ℝ) ≤
          ((boundaries lt S k ∩ Finset.Icc i j).card : ℝ)).trans_lt (ih i j hij hj)
    · have hk' : Odd k := Nat.odd_iff.mpr (by omega)
      exact fun i j hij _ => span_to_interval lt S (k + 1)
        (even_span lt hlt S k hk' ih) i j hij

theorem solution {α : Type} [DecidableEq α] (S : List α) (k : ℕ)
    (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt) :
    (∀ i j : ℕ, i ≤ j → j ≤ S.length →
      ((boundaries lt S k ∩ Finset.Icc i j).card : ℝ) <
        2 + (4 * ((j - i + 1 : ℕ) : ℝ) - 4) / ell (k + 1)) ∧
    ((level lt S k).length : ℝ) < 1 + 4 * (S.length : ℝ) / ell (k + 1) := by
  have h := interval_sparse lt hlt S k
  refine ⟨h, ?_⟩
  have hcard := bnd_cut_interval lt S k (a := 0) (b := (level lt S k).length) (by omega) le_rfl
  have hzero : bnd lt S k 0 = 0 := by simp [bnd, StrSym.valL]
  rw [hzero, bnd_full, Nat.sub_zero] at hcard
  have hh := h 0 S.length (Nat.zero_le _) le_rfl
  rw [hcard, Nat.sub_zero] at hh
  push_cast at hh
  rw [show 4 * ((S.length : ℝ) + 1) - 4 = 4 * (S.length : ℝ) by ring] at hh
  linarith only [hh]
