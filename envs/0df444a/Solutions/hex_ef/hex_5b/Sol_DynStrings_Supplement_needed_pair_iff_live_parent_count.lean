-- Prove2me | solution 1 for DynStrings.Supplement.needed_pair_iff_live_parent_count
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T19:15:13.724489+00:00
-- url     : https://prove2.me/submissions/132811b8-8b55-4a76-8209-87017a3104e3

import Definitions.hex_d9.hex_68.Def_DynStrings_Supplement_NeededPairs

open DynStrings DynStrings.Supplement
namespace LocalSparsity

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

theorem _root_.DynStrings.fact_4_4_local_sparsity_exact {α : Type} [DecidableEq α] (S : List α) (k : ℕ)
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

end LocalSparsity

namespace CreationHistory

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

private theorem runRound_as_flatMap (k : ℕ) (w : List (StrSym α)) :
    runRound k w = (w.splitBy (fun a b => decide (a = b))).flatMap (runPiece k) := by
  unfold runRound
  apply List.flatMap_congr
  intro g _
  cases g <;> simp only [runPiece]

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

private def RunLink (k : ℕ) (A B : StrSym α) : Prop := A = B ∧ Active k A

private def ChunksSeparated {β : Type} (R : β → β → Prop) (u v : List β) : Prop :=
  ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, ¬ R a b

open Classical in
private noncomputable def splitInactive (k : ℕ) : List (StrSym α) → List (List (StrSym α))
  | [] => []
  | A :: g => if Active k A then [A :: g] else (A :: g).map (fun B => [B])

private noncomputable def runParts (k : ℕ) (w : List (StrSym α)) : List (List (StrSym α)) :=
  (w.splitBy (fun A B => decide (A = B))).flatMap (splitInactive k)

private def runRoot (g : List (StrSym α)) : StrSym α :=
  if 2 ≤ g.length then StrSym.run (g.headD (.tuple [])) g.length else g.headD (.tuple [])

omit [DecidableEq α] in
private theorem splitInactive_flatten (k : ℕ) (g : List (StrSym α)) :
    (splitInactive k g).flatten = g := by
  cases g with
  | nil => rfl
  | cons A g =>
    simp only [splitInactive]
    split
    · simp
    · rw [← List.flatMap_def, List.flatMap_singleton']

omit [DecidableEq α] in
private theorem splitInactive_nonempty (k : ℕ) (g : List (StrSym α)) (hg : g ≠ []) :
    splitInactive k g ≠ [] := by
  intro h
  exact hg (by rw [← splitInactive_flatten k g, h]; rfl)

omit [DecidableEq α] in
private theorem splitInactive_head (k : ℕ) {g u : List (StrSym α)}
    (h : u ∈ (splitInactive k g).head?) : u.head? = g.head? := by
  cases g with
  | nil => simp [splitInactive] at h
  | cons A g =>
    simp only [splitInactive] at h
    split at h
    · simp at h
      subst u
      rfl
    · simp at h
      subst u
      rfl

omit [DecidableEq α] in
private theorem splitInactive_last (k : ℕ) {g u : List (StrSym α)}
    (h : u ∈ (splitInactive k g).getLast?) : u.getLast? = g.getLast? := by
  cases g with
  | nil => simp [splitInactive] at h
  | cons A g =>
    simp only [splitInactive] at h
    split at h
    · simp at h
      subst u
      rfl
    · rw [List.getLast?_map] at h
      obtain ⟨B, hB, rfl⟩ := Option.mem_map.mp h
      have he : (A :: g).getLast? = some B := hB
      simp [he]

open Classical in
private theorem runParts_is_split (k : ℕ) (w : List (StrSym α)) :
    runParts k w = w.splitBy (fun a b => decide (RunLink k a b)) := by
  let G := w.splitBy (fun A B : StrSym α => decide (A = B))
  let H := G.map (splitInactive k)
  let R := RunLink (α := α) k
  unfold runParts
  rw [List.flatMap_def]
  change H.flatten = _
  symm
  apply List.splitBy_eq_iff.mpr
  have hflat : H.flatten.flatten = w := by
    have h : H.flatten.flatten = G.flatten := by
      dsimp [H]
      induction G with
      | nil => rfl
      | cons g G ih => simp [List.flatten_append, splitInactive_flatten, ih]
    rw [h, List.flatten_splitBy]
  have hH (g : List (StrSym α)) (hg : g ∈ G) : g ≠ [] := List.ne_nil_of_mem_splitBy hg
  have hNil : [] ∉ H.flatten := by
    intro h
    obtain ⟨L, hL, hnil⟩ := List.mem_flatten.mp h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hL
    cases g with
    | nil => exact (hH [] hg) rfl
    | cons A g =>
      by_cases ha : Active k A <;> simp [splitInactive, ha] at hnil
  refine ⟨hflat.symm, hNil, ?_, ?_⟩
  · intro g hg
    obtain ⟨L, hL, hg⟩ := List.mem_flatten.mp hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL
    cases p with
    | nil => exact False.elim (hH [] hp rfl)
    | cons A p =>
      simp only [splitInactive] at hg
      split at hg
      next h =>
        simp only [List.mem_singleton] at hg
        subst g
        rw [List.isChain_iff_getElem]
        intro i hi
        have he₁ := group_eq_head hp (List.getElem_mem (show i < (A :: p).length by omega))
        have he₂ := group_eq_head hp (List.getElem_mem hi)
        simp [RunLink, he₁, he₂, h]
      next _ =>
        obtain ⟨B, _, rfl⟩ := List.mem_map.mp hg
        simp
  · have hne : [] ∉ H := by
      intro h
      obtain ⟨g, hg, he⟩ := List.mem_map.mp h
      exact splitInactive_nonempty k g (hH g hg) he
    have hc : H.flatten.IsChain (ChunksSeparated R) := by
      apply (List.isChain_flatten hne).mpr
      constructor
      · intro L hL
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hL
        cases g with
        | nil => exact False.elim (hH [] hg rfl)
        | cons A g =>
          simp only [splitInactive]
          split
          next _ => simp
          next hn =>
            rw [List.isChain_map, List.isChain_iff_getElem]
            intro i hi
            have he₁ := group_eq_head hg (List.getElem_mem (show i < (A :: g).length by omega))
            have he₂ := group_eq_head hg (List.getElem_mem hi)
            simp [ChunksSeparated, R, RunLink, he₁, he₂, hn]
      · apply (List.isChain_map _).mpr
        apply (List.isChain_getLast_head_splitBy (fun A B : StrSym α => decide (A = B)) w).imp
        intro g g' h u hu v hv A hA B hB hrel
        obtain ⟨ha, hb, hh⟩ := h
        have hA' : A ∈ g.getLast? := splitInactive_last k hu ▸ hA
        have hB' : B ∈ g'.head? := splitInactive_head k hv ▸ hB
        have hAe := List.getLast_of_mem_getLast? hA'
        have hBe := List.head_of_mem_head? hB'
        rw [hAe, hBe] at hh
        simp [hrel.1] at hh
    rw [List.isChain_iff_getElem] at hc ⊢
    intro i hi
    have hi' : i < H.flatten.length := by omega
    have hu : H.flatten[i] ≠ [] := fun he => hNil (he ▸ List.getElem_mem hi')
    have hv : H.flatten[i + 1] ≠ [] := fun he => hNil (he ▸ List.getElem_mem hi)
    exact ⟨hu, hv, decide_eq_false (hc i hi _ (List.getLast_mem_getLast? hu) _
      (List.head_mem_head? hv))⟩

private theorem runRound_as_parts (k : ℕ) (w : List (StrSym α)) :
    runRound k w = (runParts k w).map runRoot := by
  classical
  rw [runRound_as_flatMap, runParts, List.map_flatMap]
  apply List.flatMap_congr
  intro g hg
  cases g with
  | nil => simp [runPiece, splitInactive]
  | cons A g =>
    simp only [runPiece, splitInactive]
    by_cases h : Active k A
    · simp only [h, and_true, if_true, List.map_cons, List.map_nil, runRoot, List.headD_cons]
      split
      next _ => rfl
      next hh =>
        have : g = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hh; omega)
        subst g
        rfl
    · simp [h, List.map_map, Function.comp_def, runRoot]

private def RunCut (k : ℕ) (w : List (StrSym α)) (i : ℕ) : Prop :=
  i = 0 ∨ i = w.length ∨ (0 < i ∧ i < w.length ∧
    ¬ ∃ A B, w[i - 1]? = some A ∧ w[i]? = some B ∧ RunLink k A B)

private def chunkPos {β : Type} (G : List (List β)) (j : ℕ) : ℕ :=
  (G.take j).flatten.length

private theorem split_cut_iff {β : Type} (r : β → β → Bool) (w : List β) {i : ℕ} :
    (i = 0 ∨ i = w.length ∨ (0 < i ∧ i < w.length ∧
      ¬ ∃ A B, w[i - 1]? = some A ∧ w[i]? = some B ∧ r A B = true)) ↔
    ∃ j ≤ (w.splitBy r).length, chunkPos (w.splitBy r) j = i := by
  let G := w.splitBy r
  have hG : G.flatten = w := List.flatten_splitBy r w
  change _ ↔ ∃ j ≤ G.length, chunkPos G j = i
  constructor
  · intro h
    rcases h with rfl | rfl | ⟨hi₀, hi, hlink⟩
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · exact ⟨G.length, le_rfl, by simp only [chunkPos, List.take_length, hG]⟩
    · let u := w.take i
      let v := w.drop i
      have hu : u.length = i := List.length_take_of_le hi.le
      have hsplit : (u ++ v).splitBy r = u.splitBy r ++ v.splitBy r := by
        apply List.splitBy_append
        intro A hA B hB
        apply Bool.eq_false_iff.mpr
        intro hr
        have hAu : u.getLast? = some A := hA
        have hBv : v.head? = some B := hB
        have hleft : w[i - 1]? = some A := by
          rw [List.getLast?_eq_getElem?, hu] at hAu
          simpa [u, List.getElem?_take, show i - 1 < i by omega] using hAu
        have hright : w[i]? = some B := by
          rw [List.head?_eq_getElem?] at hBv
          simpa [v, List.getElem?_drop] using hBv
        exact hlink ⟨A, B, hleft, hright, hr⟩
      have hse : G = u.splitBy r ++ v.splitBy r := by
        dsimp [G]
        rw [← hsplit, List.take_append_drop]
      refine ⟨(u.splitBy r).length, by simp [hse], ?_⟩
      rw [chunkPos, hse, List.take_append_of_le_length le_rfl,
        List.take_length, List.flatten_splitBy, hu]
  · rintro ⟨j, hj, hji⟩
    let L := G.take j
    let R := G.drop j
    have hglue : L ++ R = G := List.take_append_drop j G
    have hw : L.flatten ++ R.flatten = w := by rw [← List.flatten_append, hglue, hG]
    have hn : L.flatten.length = i := hji
    by_cases h₀ : i = 0
    · exact Or.inl h₀
    by_cases he : i = w.length
    · exact Or.inr (Or.inl he)
    have hlen : i < w.length := by
      have h := congrArg List.length hw
      simp only [List.length_append, hn] at h
      omega
    refine Or.inr (Or.inr ⟨Nat.pos_of_ne_zero h₀, hlen, ?_⟩)
    rintro ⟨A, B, hA, hB, hr⟩
    have hLf : L.flatten ≠ [] := by
      intro he
      simp [he] at hn
      exact h₀ hn.symm
    have hRf : R.flatten ≠ [] := by
      intro hz
      simp [hz] at hw
      exact he (hn.symm.trans (congrArg List.length hw))
    have hL : L ≠ [] := by intro hz; exact hLf (by simp [hz])
    have hR : R ≠ [] := by intro hz; exact hRf (by simp [hz])
    have hAl : A ∈ L.flatten.getLast? := by
      change L.flatten.getLast? = some A
      rw [List.getLast?_eq_getElem?, hn]
      rw [← hw, List.getElem?_append_left (by omega)] at hA
      exact hA
    have hBr : B ∈ R.flatten.head? := by
      change R.flatten.head? = some B
      rw [← hw, List.getElem?_append_right (by omega), hn, Nat.sub_self,
        ← List.head?_eq_getElem?] at hB
      exact hB
    have hchain := List.isChain_getLast_head_splitBy r w
    change G.IsChain _ at hchain
    rw [← hglue] at hchain
    obtain ⟨ha, hb, hfalse⟩ := (List.isChain_append.mp hchain).2.2 _
      (List.getLast_mem_getLast? hL) _ (List.head_mem_head? hR)
    have ha' := List.getLast_getLast_eq_getLast_flatten hL ha
    have hb' := List.head_head_eq_head_flatten hR hb
    rw [ha', hb', List.getLast_of_mem_getLast? hAl, List.head_of_mem_head? hBr] at hfalse
    exact Bool.noConfusion (hr.symm.trans hfalse)

private theorem chunk_take {β : Type} (G : List (List β)) (j : ℕ) :
    G.flatten.take (chunkPos G j) = (G.take j).flatten := by
  have he : (G.take j).flatten ++ (G.drop j).flatten = G.flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  calc
    _ = ((G.take j).flatten ++ (G.drop j).flatten).take (chunkPos G j) := congrArg (List.take (chunkPos G j)) he.symm
    _ = _ := by simp only [chunkPos, List.take_left]

private theorem chunk_slice {β : Type} (G : List (List β)) {j : ℕ} (hj : j < G.length) :
    frag G.flatten (chunkPos G j) (chunkPos G (j + 1)) = G[j] := by
  have hlen : chunkPos G (j + 1) - chunkPos G j = G[j].length := by
    unfold chunkPos
    rw [List.take_succ_eq_append_getElem hj, List.flatten_append, List.length_append]
    simp
  unfold frag
  rw [hlen]
  have hdrop : G.flatten.drop (chunkPos G j) = (G.drop j).flatten := by
    have he : (G.take j).flatten ++ (G.drop j).flatten = G.flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    calc
      _ = ((G.take j).flatten ++ (G.drop j).flatten).drop (chunkPos G j) := congrArg (List.drop (chunkPos G j)) he.symm
      _ = _ := List.drop_left
  rw [hdrop, List.drop_eq_getElem_cons hj]
  simp only [List.flatten_cons]
  rw [List.take_append_of_le_length le_rfl, List.take_length]

omit [DecidableEq α] in
private theorem runRoot_val {g : List (StrSym α)} (hg : List.IsChain Eq g) :
    (runRoot g).val = StrSym.valL g := by
  cases g with
  | nil => rfl
  | cons A g =>
    simp only [runRoot, List.headD_cons]
    split
    next _ =>
      have hrep : A :: g = List.replicate (A :: g).length A :=
        List.eq_replicate_of_mem (fun B hB => by
          rcases List.mem_cons.mp hB with rfl | hB
          · rfl
          · exact ((List.pairwise_cons.mp hg.pairwise).1 B hB).symm)
      have he := congrArg StrSym.valL hrep
      rw [valL_replicate] at he
      exact he.symm
    next h =>
      have he : g = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
      subst g
      simp [StrSym.valL]

private def nextCut (lt : ℕ → StrSym α → StrSym α → Prop) (k : ℕ)
    (w : List (StrSym α)) (i : ℕ) : Prop :=
  if k % 2 = 1 then RunCut k w i else IsCut lt k w i

private def nextLabel (k : ℕ) (g : List (StrSym α)) : StrSym α :=
  if k % 2 = 1 then runRoot g
  else if 2 ≤ g.length then .tuple g else g.headD (.tuple [])

private structure RoundLayout (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) where
  pos : ℕ → ℕ
  valid : ∀ j ≤ (level lt S (k + 1)).length, pos j ≤ (level lt S k).length
  boundary : ∀ j ≤ (level lt S (k + 1)).length, bnd lt S (k + 1) j = bnd lt S k (pos j)
  cuts : ∀ i, nextCut lt (k + 1) (level lt S k) i ↔
    ∃ j ≤ (level lt S (k + 1)).length, pos j = i
  symbol : ∀ j < (level lt S (k + 1)).length,
    (level lt S (k + 1))[j]? =
      some (nextLabel (k + 1) (frag (level lt S k) (pos j) (pos (j + 1))))

private noncomputable def roundLayout (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) : RoundLayout lt S k := by
  classical
  let w := level lt S k
  by_cases hodd : (k + 1) % 2 = 1
  · let G := runParts (k + 1) w
    have hG := runParts_is_split (k + 1) w
    change G = _ at hG
    have hflat : G.flatten = w := by rw [hG, List.flatten_splitBy]
    have hnext : level lt S (k + 1) = G.map runRoot := by
      rw [level, DynStrings.round, if_pos hodd, runRound_as_parts]
    have hbound (j : ℕ) : chunkPos G j ≤ w.length := by
      have h' : (G.take j).flatten ++ (G.drop j).flatten = w := by
        rw [← List.flatten_append, List.take_append_drop, hflat]
      have hlen := congrArg List.length h'
      simp only [List.length_append] at hlen
      change (G.take j).flatten.length ≤ w.length
      omega
    refine ⟨chunkPos G, fun j _ => hbound j, ?_, ?_, ?_⟩
    · intro j _
      have htake : w.take (chunkPos G j) = (G.take j).flatten := hflat ▸ chunk_take G j
      unfold bnd
      rw [hnext, ← List.map_take, htake, valL_flatten, valL_eq_flatten, List.map_map]
      apply congrArg List.length
      apply congrArg List.flatten
      apply List.map_congr_left
      intro g hg
      have hg' : g ∈ G := List.mem_of_mem_take hg
      rw [hG] at hg'
      have hc := List.isChain_of_mem_splitBy hg'
      exact runRoot_val (hc.imp (fun {_ _} h => (of_decide_eq_true h).1))
    · intro i
      rw [nextCut, if_pos hodd, hnext, List.length_map, hG, ← split_cut_iff]
      simp [RunCut, w]
    · intro j hj
      rw [hnext, List.length_map] at hj
      have hs : frag w (chunkPos G j) (chunkPos G (j + 1)) = G[j] :=
        hflat ▸ chunk_slice G hj
      rw [hnext, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        nextLabel, if_pos hodd, hs]
  · let L := cuts lt (k + 1) w
    let B := blockIntervals lt (k + 1) w
    let f (i : ℕ) := L.getD i 0
    have hnext : level lt S (k + 1) = B.map (blockRoot w) := by
      rw [level, DynStrings.round, if_neg hodd, block_as_map]
    have hlen : (level lt S (k + 1)).length = L.length - 1 := by
      rw [hnext, List.length_map]
      change (L.zip L.tail).length = _
      rw [List.length_zip, List.length_tail, min_eq_right (Nat.sub_le _ _)]
    have hL : 0 < L.length := by
      obtain ⟨tail, heq, _⟩ := cuts_endpoints lt (k + 1) w
      change 0 < (cuts lt (k + 1) w).length
      simp [heq]
    have hidx (j : ℕ) (hj : j ≤ (level lt S (k + 1)).length) : j < L.length := by omega
    have hf {j : ℕ} (hj : j < L.length) : f j = L[j] := by
      simp [f, List.getD, List.getElem?_eq_getElem hj]
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [hf (hidx j hj)]
      exact (mem_cuts.mp (List.getElem_mem (hidx j hj))).1
    · intro j hj
      rw [hf (hidx j hj)]
      unfold bnd
      rw [level, DynStrings.round, if_neg hodd, block_prefix lt (k + 1) w (hidx j hj)]
    · intro i
      rw [nextCut, if_neg hodd]
      constructor
      · intro h
        change IsCut lt (k + 1) w i at h
        have hi : i ≤ w.length := by
          rcases h with h₀ | hn | h'
          · omega
          · omega
          · exact h'.2.1.le
        obtain ⟨j, hj, he⟩ := List.getElem_of_mem (mem_cuts.mpr ⟨hi, h⟩)
        change j < L.length at hj
        exact ⟨j, by omega, (hf hj).trans he⟩
      · rintro ⟨j, hj, rfl⟩
        rw [hf (hidx j hj)]
        exact (mem_cuts.mp (List.getElem_mem (hidx j hj))).2
    · intro j hj
      have hjB : j < B.length := by simpa only [hnext, List.length_map] using hj
      have hjz : j < (L.zip L.tail).length := hjB
      have hj₁ := hidx (j + 1) (Nat.succ_le_of_lt hj)
      have hj₀ := hidx j hj.le
      have he := List.getElem_zip (l := L) (l' := L.tail) (i := j) (h := hjz)
      rw [List.getElem_tail, ← hf hj₀, ← hf hj₁] at he
      have hp : (f j, f (j + 1)) ∈ blockIntervals lt (k + 1) w :=
        he ▸ List.getElem_mem hjB
      have hb := (block_valid hp).2
      rw [hnext, List.getElem?_map, List.getElem?_eq_getElem hjB, Option.map_some]
      change some (blockRoot w B[j]) = some _
      have he' : B[j] = (f j, f (j + 1)) := he
      rw [he', nextLabel, if_neg hodd, frag_length w hb]
      rfl

private theorem next_boundary_iff (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) (L : RoundLayout lt S k) {i : ℕ}
    (hi : i ≤ (level lt S k).length) :
    bnd lt S k i ∈ boundaries lt S (k + 1) ↔ nextCut lt (k + 1) (level lt S k) i := by
  constructor
  · intro h
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (L.cuts i).2 ⟨j, hj',
      bnd_inj lt S k (L.valid j hj') hi ((L.boundary j hj').symm.trans hji)⟩
  · intro h
    obtain ⟨j, hj, hji⟩ := (L.cuts i).1 h
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      (L.boundary j hj).trans (congrArg (bnd lt S k) hji)⟩

omit [DecidableEq α] in
private theorem runCut_nonlink {k j : ℕ} {w : List (StrSym α)} {A B : StrSym α}
    (hj : 0 < j) (hjn : j < w.length) (hA : w[j - 1]? = some A)
    (hB : w[j]? = some B) (h : ¬ RunCut k w j) : RunLink k A B := by
  change ¬ (j = 0 ∨ j = w.length ∨ 0 < j ∧ j < w.length ∧ _) at h
  by_contra hr
  apply h
  refine Or.inr (Or.inr ⟨hj, hjn, ?_⟩)
  rintro ⟨A', B', hA', hB', hR⟩
  rw [hA] at hA'
  rw [hB] at hB'
  exact hr (Option.some.inj hA'.symm ▸ Option.some.inj hB'.symm ▸ hR)

omit [DecidableEq α] in
private theorem next_noncut_active {lt : ℕ → StrSym α → StrSym α → Prop}
    {k j : ℕ} {w : List (StrSym α)} {A B : StrSym α} (hj : 0 < j) (hjn : j < w.length)
    (hA : w[j - 1]? = some A) (hB : w[j]? = some B) (h : ¬ nextCut lt k w j) :
    Active k A ∧ Active k B := by
  unfold nextCut at h
  split at h
  next _ =>
    obtain ⟨hab, ha⟩ := runCut_nonlink hj hjn hA hB h
    exact ⟨ha, hab ▸ ha⟩
  next _ =>
    constructor
    · by_contra hn
      exact h (Or.inr (Or.inr ⟨hj, hjn, Or.inl ⟨A, hA, hn⟩⟩))
    · by_contra hn
      exact h (Or.inr (Or.inr ⟨hj, hjn, Or.inr (Or.inl ⟨B, hB, hn⟩)⟩))

private theorem no_boundary_between (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k i : ℕ) (hi : i < (level lt S k).length) {z : ℕ}
    (hl : bnd lt S k i < z) (hr : z < bnd lt S k (i + 1)) :
    z ∉ boundaries lt S k := by
  intro hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hij : i < j := by
    by_contra! h
    exact (not_lt_of_ge ((bnd_order lt S k hj' hi.le).2 h)) hl
  exact (not_lt_of_ge ((bnd_order lt S k hi hj').2 (Nat.succ_le_of_lt hij))) hr


private theorem RoundLayout.pos_strict {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k : ℕ} (L : RoundLayout lt S k) {i j : ℕ}
    (hij : i < j) (hj : j ≤ (level lt S (k + 1)).length) : L.pos i < L.pos j := by
  have hi := hij.le.trans hj
  have h := bnd_strict lt S (k + 1) hij hj
  rw [L.boundary i hi, L.boundary j hj] at h
  exact lt_of_not_ge fun he => (not_lt_of_ge ((bnd_order lt S k (L.valid j hj) (L.valid i hi)).2 he)) h

private theorem RoundLayout.no_inner_cut {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k : ℕ} (L : RoundLayout lt S k) {i c : ℕ}
    (hi : i < (level lt S (k + 1)).length) (ha : L.pos i < c) (hb : c < L.pos (i + 1)) :
    ¬ nextCut lt (k + 1) (level lt S k) c := by
  intro hc
  obtain ⟨j, hj, rfl⟩ := (L.cuts c).1 hc
  have hij : i < j := by
    by_contra! h
    rcases h.eq_or_lt with h | h
    · rw [h] at ha
      exact (lt_irrefl _) ha
    · exact (not_lt_of_gt (L.pos_strict h hi.le)) ha
  rcases (Nat.succ_le_of_lt hij).eq_or_lt with h | h
  · rw [← h] at hb
    exact (lt_irrefl _) hb
  · exact (not_lt_of_gt (L.pos_strict h hj)) hb

private theorem bnd_mem (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) {i : ℕ} (hi : i ≤ (level lt S k).length) :
    bnd lt S k i ∈ boundaries lt S k :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩

private theorem boundary_back (lt : ℕ → StrSym α → StrSym α → Prop) (S : List α) :
    Antitone (boundaries lt S) := by
  apply antitone_nat_of_succ_le
  intro k z hz
  let L := roundLayout lt S k
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [L.boundary j hj']
  exact bnd_mem lt S k (L.valid j hj')

private theorem phrase_boundary {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k x y : ℕ} {A : StrSym α} (h : IsPhrase lt S k x y A) :
    x ∈ boundaries lt S k ∧ y ∈ boundaries lt S k := by
  obtain ⟨i, hi, rfl, rfl⟩ := h
  have hl := (List.getElem?_eq_some_iff.mp hi).1
  exact ⟨bnd_mem lt S k hl.le, bnd_mem lt S k hl⟩

private theorem indexed_phrase (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) {i : ℕ} (hi : i < (level lt S k).length) :
    IsPhrase lt S k (bnd lt S k i) (bnd lt S k (i + 1)) ((level lt S k)[i]) :=
  ⟨i, List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩, rfl, rfl⟩

private theorem frag_single {β : Type} (w : List β) {i : ℕ}
    (hi : i < w.length) : frag w i (i + 1) = [w[i]] := by
  have htake : w.take (i + 1) = w.take i ++ [w[i]] := List.take_succ_eq_append_getElem hi
  rw [frag, ← List.drop_take, htake, List.drop_append_of_le_length (by simp [hi.le])]
  simp

omit [DecidableEq α] in
private theorem nextLabel_single (k : ℕ) (A : StrSym α) : nextLabel k [A] = A := by
  simp [nextLabel, runRoot]

-- If the two endpoints survive, a one-symbol chunk keeps its label.
private theorem phrase_step_persist {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k x y : ℕ} {A : StrSym α}
    (h : IsPhrase lt S k x y A)
    (hx : x ∈ boundaries lt S (k + 1)) (hy : y ∈ boundaries lt S (k + 1)) :
    IsPhrase lt S (k + 1) x y A := by
  let L := roundLayout lt S k
  obtain ⟨i, hA, hix, hiy⟩ := h
  have hi := (List.getElem?_eq_some_iff.mp hA).1
  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
  obtain ⟨l, hl, hly⟩ := Finset.mem_image.mp hy
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hl' := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hJ : L.pos j = i :=
    bnd_inj lt S k (L.valid j hj') hi.le ((L.boundary j hj').symm.trans (hjx.trans hix.symm))
  have hL : L.pos l = i + 1 :=
    bnd_inj lt S k (L.valid l hl') hi ((L.boundary l hl').symm.trans (hly.trans hiy.symm))
  have hjl : j < l := by
    by_contra! h'
    rcases h'.eq_or_lt with he | h'
    · rw [← he, hL] at hJ
      omega
    · have hp := L.pos_strict h' hj'
      omega
  have hsucc : l = j + 1 := by
    by_contra! hne
    have hmid : j + 1 < l := by omega
    have h₁ : L.pos j < L.pos (j + 1) := L.pos_strict (Nat.lt_succ_self j) (hmid.le.trans hl')
    have h₂ := L.pos_strict hmid hl'
    omega
  subst l
  have hj0 : j < (level lt S (k + 1)).length := hl'
  have hlabel := L.symbol j hj0
  rw [hJ, hL, frag_single _ hi, nextLabel_single, (List.getElem?_eq_some_iff.mp hA).2] at hlabel
  exact ⟨j, hlabel, hjx, hly⟩

private theorem phrase_persist {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k l x y : ℕ} {A : StrSym α} (h : IsPhrase lt S k x y A)
    (hkl : k ≤ l) (hx : x ∈ boundaries lt S l) (hy : y ∈ boundaries lt S l) :
    IsPhrase lt S l x y A := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l hl ih =>
    have hp := boundary_back lt S (Nat.le_succ l)
    exact phrase_step_persist (ih (hp hx) (hp hy)) hx hy

private theorem adjacent_phrase_indices (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) {x y z : ℕ} {A B : StrSym α}
    (hA : IsPhrase lt S k x y A) (hB : IsPhrase lt S k y z B) :
    ∃ i, i + 1 < (level lt S k).length ∧ (level lt S k)[i]? = some A ∧
      (level lt S k)[i + 1]? = some B ∧ bnd lt S k i = x ∧ bnd lt S k (i + 1) = y := by
  obtain ⟨i, hi, hx, hy⟩ := hA
  obtain ⟨j, hj, hy', _⟩ := hB
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  have his := bnd_inj lt S k (Nat.succ_le_of_lt hi') hj'.le (hy.trans hy'.symm)
  subst j
  exact ⟨i, hj', hi, hj, hx, hy⟩

private theorem chunk_neighbors {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k : ℕ} (L : RoundLayout lt S k) {i c : ℕ}
    (hi : i < (level lt S (k + 1)).length) (ha : L.pos i < c) (hb : c < L.pos (i + 1)) :
    ∃ (h₀ : c - 1 < (level lt S k).length) (h₁ : c < (level lt S k).length),
      Active (k + 1) ((level lt S k)[c - 1]) ∧ Active (k + 1) ((level lt S k)[c]) := by
  have hbound := L.valid (i + 1) (Nat.succ_le_of_lt hi)
  have hc : c < (level lt S k).length := hb.trans_le hbound
  have hc' : c - 1 < (level lt S k).length := by omega
  exact ⟨hc', hc, next_noncut_active (by omega) hc
    (List.getElem?_eq_some_iff.mpr ⟨hc', rfl⟩)
    (List.getElem?_eq_some_iff.mpr ⟨hc, rfl⟩) (L.no_inner_cut hi ha hb)⟩

private theorem chunk_active {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k : ℕ} (L : RoundLayout lt S k) {i : ℕ}
    (hi : i < (level lt S (k + 1)).length) (hs : L.pos i + 1 < L.pos (i + 1)) :
    ∀ A ∈ frag (level lt S k) (L.pos i) (L.pos (i + 1)), Active (k + 1) A := by
  intro A hA
  let w := level lt S k
  let a := L.pos i
  let b := L.pos (i + 1)
  have hb : b ≤ w.length := L.valid (i + 1) (Nat.succ_le_of_lt hi)
  obtain ⟨j, hj, hval⟩ := List.getElem_of_mem hA
  have hj' : j < b - a := by rwa [frag_length _ hb] at hj
  have hab : a + j < w.length := by omega
  have he : w[a + j] = A := by simpa [w, a, frag] using hval
  by_cases h : j = 0
  · obtain ⟨_, _, hact, _⟩ := chunk_neighbors L hi (c := a + 1) (by omega) hs
    subst j
    simp only [Nat.add_zero] at he
    have hact' : Active (k + 1) (w[a]'(by simpa using hab)) := by simpa only [Nat.add_sub_cancel] using hact
    exact he ▸ hact'
  · obtain ⟨_, _, _, hact⟩ := chunk_neighbors L hi (c := a + j) (by omega) (by omega)
    exact he ▸ hact

omit [DecidableEq α] in
private theorem active_at_get {w : List (StrSym α)} {r i : ℕ} {A : StrSym α}
    (hA : w[i]? = some A) (ha : Active r A) :
    ¬ ∃ B, w[i]? = some B ∧ ¬ Active r B := by
  rintro ⟨B, hB, hb⟩
  exact hb (Option.some.inj (hA.symm.trans hB) ▸ ha)

omit [DecidableEq α] in
private theorem active_block_cut {lt : ℕ → StrSym α → StrSym α → Prop}
    {r i : ℕ} {w : List (StrSym α)} {A B : StrSym α}
    (hi : i + 1 < w.length) (hA : w[i]? = some A) (hB : w[i + 1]? = some B)
    (ha : Active r A) (hb : Active r B) (hc : IsCut lt r w (i + 1)) :
    0 < i ∧ ∃ Z, w[i - 1]? = some Z ∧ lt r A Z ∧ lt r A B := by
  rcases hc with hz | hn | ⟨_, _, h⟩
  · omega
  · omega
  rcases h with h | h | ⟨h₂, Z, A', B', hZ, hA', hB', hZA, hAB⟩
  · exact (active_at_get hA ha (by simpa using h)).elim
  · exact (active_at_get hB hb h).elim
  rw [Nat.add_sub_cancel] at hA'
  rw [hA, Option.some.injEq] at hA'
  rw [hB, Option.some.injEq] at hB'
  subst A' B'
  refine ⟨by omega, Z, ?_, hZA, hAB⟩
  simpa only [show i + 1 - 2 = i - 1 by omega] using hZ

omit [DecidableEq α] in
private theorem two_active_block_cuts_impossible {lt : ℕ → StrSym α → StrSym α → Prop}
    (hlt : IsOrderFamily lt) {r i : ℕ} (he : Even r) (hr : 2 ≤ r)
    {w : List (StrSym α)} {A B : StrSym α}
    (hi : i + 1 < w.length) (hA : w[i]? = some A) (hB : w[i + 1]? = some B)
    (ha : Active r A) (hb : Active r B) (hc₀ : IsCut lt r w i)
    (hc₁ : IsCut lt r w (i + 1)) : False := by
  obtain ⟨hip, Z, hZ, hAZ, _⟩ := active_block_cut hi hA hB ha hb hc₁
  let horder := hlt.strictTotal r he hr
  have hnZA : ¬ lt r Z A := fun hZA => asymm_of (lt r) hAZ hZA
  have hz : Active r Z := by
    by_contra hp
    exact hnZA (hlt.pausedFirst r he hr Z A hp ha)
  rcases hc₀ with h | h | ⟨_, _, h⟩
  · omega
  · omega
  rcases h with hp | hp | ⟨_, _, Z', A', _, hZ', hA', _, hZA⟩
  · exact active_at_get hZ hz hp
  · exact active_at_get hA ha hp
  · rw [hZ, Option.some.injEq] at hZ'
    rw [hA, Option.some.injEq] at hA'
    subst Z' A'
    exact hnZA hZA

-- Earlier births and the later endpoints force both children to survive
-- the proposed round, so the cuts before and between them both survive.
private theorem earlier_pair_cuts {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k e x y z : ℕ} {A B : StrSym α}
    (hA : IsPhrase lt S k x y A) (hB : IsPhrase lt S k y z B)
    (hA₀ : IsPhrase lt S A.cr x y A) (hB₀ : IsPhrase lt S B.cr y z B)
    (ha : A.cr ≤ e) (hb : B.cr ≤ e) (he : e + 1 ≤ k) :
    ∃ i, i + 1 < (level lt S e).length ∧ (level lt S e)[i]? = some A ∧
      (level lt S e)[i + 1]? = some B ∧ nextCut lt (e + 1) (level lt S e) i ∧
      nextCut lt (e + 1) (level lt S e) (i + 1) := by
  have hback := boundary_back lt S (show e ≤ k by omega)
  have hback' := boundary_back lt S he
  obtain ⟨hx, hy⟩ := phrase_boundary hA
  have hz := (phrase_boundary hB).2
  have hAl := phrase_persist hA₀ ha (hback hx) (hback hy)
  have hBl := phrase_persist hB₀ hb (hback hy) (hback hz)
  obtain ⟨i, hi, hAi, hBi, hix, hiy⟩ := adjacent_phrase_indices lt S e hAl hBl
  let L := roundLayout lt S e
  refine ⟨i, hi, hAi, hBi, ?_, ?_⟩
  · exact (next_boundary_iff lt S e L (by omega)).1 (hix ▸ hback' hx)
  · exact (next_boundary_iff lt S e L hi.le).1 (hiy ▸ hback' hy)

omit [DecidableEq α] in
private theorem equal_active_run_cut_impossible {r i : ℕ} {w : List (StrSym α)} {A : StrSym α}
    (hi : i + 1 < w.length) (hA : w[i]? = some A) (hB : w[i + 1]? = some A)
    (ha : Active r A) (hc : RunCut r w (i + 1)) : False := by
  rcases hc with h | h | ⟨_, _, hn⟩
  · omega
  · omega
  · exact hn ⟨A, A, by simpa using hA, hB, rfl, ha⟩

omit [DecidableEq α] in
private theorem crMax_le {w : List (StrSym α)} {k : ℕ}
    (h : ∀ A ∈ w, A.cr ≤ k) : StrSym.crMax w ≤ k := by
  induction w with
  | nil => simp [StrSym.crMax]
  | cons A w ih =>
    exact max_le (h A (by simp)) (ih fun B hB => h B (by simp [hB]))

omit [DecidableEq α] in
private theorem cr_le_crMax {w : List (StrSym α)} {A : StrSym α} (h : A ∈ w) :
    A.cr ≤ StrSym.crMax w := by
  induction w with
  | nil => simp at h
  | cons B w ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem first_eligible {P : ℕ → Prop} {k : ℕ}
    (h : P (k + 1)) (hmin : ∀ r ≤ k, P r → False) : sInf {r | P r} = k + 1 := by
  have hh : k + 1 ∈ {r | P r} := h
  have hl := Nat.sInf_mem ⟨_, hh⟩
  have hu := Nat.sInf_le hh
  by_contra! he
  exact hmin _ (by omega) hl

private theorem birth_of_run {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {k x y z m : ℕ} {A : StrSym α}
    (ho : Odd (k + 1)) (hcr : A.cr ≤ k) (ha : Active (k + 1) A)
    (hA : IsPhrase lt S k x y A) (hB : IsPhrase lt S k y z A)
    (hA₀ : IsPhrase lt S A.cr x y A) (hB₀ : IsPhrase lt S A.cr y z A) :
    (StrSym.run A m).cr = k + 1 := by
  rw [StrSym.cr]
  apply first_eligible ⟨ho, Nat.lt_succ_of_le hcr, ha⟩
  rintro r hr ⟨hor, hcrr, har⟩
  let e := r - 1
  have hR : e + 1 = r := by dsimp [e]; omega
  have he : e + 1 ≤ k := hR ▸ hr
  have heA : A.cr ≤ e := by dsimp [e]; omega
  obtain ⟨i, hi, hiA, hiB, _, hcut⟩ := earlier_pair_cuts hA hB hA₀ hB₀ heA heA he
  rw [nextCut, hR, if_pos (Nat.odd_iff.mp hor)] at hcut
  exact equal_active_run_cut_impossible hi hiA hiB har hcut

private theorem birth_of_tuple {lt : ℕ → StrSym α → StrSym α → Prop}
    (hlt : IsOrderFamily lt) {S : List α} {k x y z : ℕ} {A B : StrSym α}
    {g : List (StrSym α)} (he : Even (k + 1)) (hcr : ∀ C ∈ g, C.cr ≤ k)
    (ha : ∀ C ∈ g, Active (k + 1) C)
    (hAg : A ∈ g) (hBg : B ∈ g)
    (hA : IsPhrase lt S k x y A) (hB : IsPhrase lt S k y z B)
    (hA₀ : IsPhrase lt S A.cr x y A) (hB₀ : IsPhrase lt S B.cr y z B) :
    (StrSym.tuple g).cr = k + 1 := by
  rw [StrSym.cr]
  apply first_eligible ⟨he, Nat.lt_succ_of_le (crMax_le hcr), ha⟩
  rintro r hr ⟨her, hcrr, har⟩
  let e := r - 1
  have hR : e + 1 = r := by dsimp [e]; omega
  have he' : e + 1 ≤ k := hR ▸ hr
  have heA : A.cr ≤ e := by have := cr_le_crMax hAg; dsimp [e]; omega
  have heB : B.cr ≤ e := by have := cr_le_crMax hBg; dsimp [e]; omega
  obtain ⟨i, hi, hiA, hiB, hcut₀, hcut₁⟩ := earlier_pair_cuts hA hB hA₀ hB₀ heA heB he'
  have hrmod := Nat.even_iff.mp her
  rw [nextCut, hR, if_neg (by omega)] at hcut₀ hcut₁
  exact two_active_block_cuts_impossible hlt her (by omega) hi hiA hiB
    (har A hAg) (har B hBg) hcut₀ hcut₁

private theorem index_mem_frag {β : Type} (w : List β) {a b j : ℕ}
    (ha : a ≤ j) (hj : j < b) (hb : b ≤ w.length) : w[j]'(hj.trans_le hb) ∈ frag w a b := by
  have hi : j - a < (frag w a b).length := by rw [frag_length w hb]; omega
  have he : (frag w a b)[j - a] = w[j]'(hj.trans_le hb) := by
    simp only [frag, List.getElem_take, List.getElem_drop, show a + (j - a) = j by omega]
  exact he ▸ List.getElem_mem hi

private theorem frag_head {β : Type} (w : List β) {a b : ℕ}
    (hab : a < b) (hb : b ≤ w.length) (default : β) :
    (frag w a b).headD default = w[a]'(hab.trans_le hb) := by
  have hlen : 0 < b - a := by omega
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, frag, List.getElem?_take,
    if_pos hlen, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (hab.trans_le hb)]
  rfl

-- Induct over levels so the creation statement is available for every child
-- in the input word when the next round forms a new nonterminal.
private theorem phrase_creation (S : List α) (lt : ℕ → StrSym α → StrSym α → Prop)
    (hlt : IsOrderFamily lt) (k : ℕ) :
    ∀ (x y : ℕ) (A : StrSym α), IsPhrase lt S k x y A →
      A.cr ≤ k ∧ IsPhrase lt S A.cr x y A ∧
        (A.IsNonterminal → ¬ ∃ B, IsPhrase lt S (A.cr - 1) x y B) := by
  induction k with
  | zero =>
    intro x y A h
    obtain ⟨i, hi, hx, hy⟩ := h
    have hmem := List.mem_of_getElem? hi
    rw [level] at hmem
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hmem
    refine ⟨le_rfl, ⟨i, hi, hx, hy⟩, ?_⟩
    simp [StrSym.IsNonterminal]
  | succ k ih =>
    intro x y A h
    obtain ⟨i, hi, hx, hy⟩ := h
    have hlen := (List.getElem?_eq_some_iff.mp hi).1
    let L := roundLayout lt S k
    let w := level lt S k
    let a := L.pos i
    let b := L.pos (i + 1)
    let g := frag w a b
    have ha : a < b := L.pos_strict (Nat.lt_succ_self i) (Nat.succ_le_of_lt hlen)
    have hb : b ≤ w.length := L.valid (i + 1) (Nat.succ_le_of_lt hlen)
    have hx' : bnd lt S k a = x := (L.boundary i hlen.le).symm.trans hx
    have hy' : bnd lt S k b = y := (L.boundary (i + 1) (Nat.succ_le_of_lt hlen)).symm.trans hy
    have hlabel : A = nextLabel (k + 1) g := Option.some.inj (hi.symm.trans (L.symbol i hlen))
    by_cases hlarge : a + 1 < b
    · have hgl : 2 ≤ g.length := by change 2 ≤ (frag w a b).length; rw [frag_length w hb]; omega
      have hB : a < w.length := ha.trans_le hb
      have hC : a + 1 < w.length := hlarge.trans_le hb
      let B := w[a]
      let C := w[a + 1]
      have hBg : B ∈ g := index_mem_frag w le_rfl ha hb
      have hCg : C ∈ g := index_mem_frag w (Nat.le_succ _) hlarge hb
      have hBph : IsPhrase lt S k (bnd lt S k a) (bnd lt S k (a + 1)) B :=
        indexed_phrase lt S k hB
      have hCph : IsPhrase lt S k (bnd lt S k (a + 1)) (bnd lt S k (a + 1 + 1)) C :=
        indexed_phrase lt S k hC
      have hBb := ih _ _ _ hBph
      have hCb := ih _ _ _ hCph
      have hactive : ∀ D ∈ g, Active (k + 1) D := chunk_active L hlen hlarge
      have hcr : A.cr = k + 1 := by
        by_cases ho : (k + 1) % 2 = 1
        · have hc : ¬ RunCut (k + 1) w (a + 1) := by
            have h := L.no_inner_cut hlen (c := a + 1) (Nat.lt_succ_self _) hlarge
            simpa only [nextCut, if_pos ho] using h
          have hgetB : w[(a + 1) - 1]? = some B := by
            rw [Nat.add_sub_cancel]
            exact List.getElem?_eq_some_iff.mpr ⟨hB, rfl⟩
          have hgetC : w[a + 1]? = some C := List.getElem?_eq_some_iff.mpr ⟨hC, rfl⟩
          have hBC := (runCut_nonlink (by omega) hC hgetB hgetC hc).1
          have hhead : g.headD (.tuple []) = B := frag_head w ha hb _
          rw [hlabel, nextLabel, if_pos ho, runRoot, if_pos hgl, hhead]
          exact birth_of_run (Nat.odd_iff.mpr ho) hBb.1 (hactive B hBg) hBph
            (hBC.symm ▸ hCph) hBb.2.1 (hBC.symm ▸ hCb.2.1)
        · have he : Even (k + 1) := Nat.even_iff.mpr (by omega)
          have hchildren (D : StrSym α) (hD : D ∈ g) : D.cr ≤ k := by
            obtain ⟨j, hj, hjD⟩ := List.getElem_of_mem (mem_of_mem_frag hD)
            exact (ih _ _ _ (hjD ▸ indexed_phrase lt S k hj)).1
          rw [hlabel, nextLabel, if_neg ho, if_pos hgl]
          exact birth_of_tuple hlt he hchildren hactive hBg hCg hBph hCph hBb.2.1 hCb.2.1
      rw [hcr, Nat.add_sub_cancel]
      refine ⟨le_rfl, ⟨i, hi, hx, hy⟩, fun _ => ?_⟩
      rintro ⟨D, j, hj, hjx, hjy⟩
      have hjl := (List.getElem?_eq_some_iff.mp hj).1
      have hleft : x < bnd lt S k (a + 1) := hx' ▸
        bnd_strict lt S k (Nat.lt_succ_self a) hC.le
      have hright : bnd lt S k (a + 1) < y := hy' ▸ bnd_strict lt S k hlarge hb
      exact no_boundary_between lt S k j hjl (hjx ▸ hleft) (hjy ▸ hright) (bnd_mem lt S k hC.le)
    · have hsmall : b = a + 1 := by omega
      have ha' : a < w.length := ha.trans_le hb
      have he : g = [w[a]] := by change frag w a b = _; rw [hsmall, frag_single w ha']
      have hA : A = w[a] := by rw [hlabel, he, nextLabel_single]
      have hprev : IsPhrase lt S k x y A := by
        have hy'' : bnd lt S k (a + 1) = y := by rwa [hsmall] at hy'
        exact ⟨a, List.getElem?_eq_some_iff.mpr ⟨ha', hA.symm⟩, hx', hy''⟩
      obtain ⟨hcr, hborn, hnot⟩ := ih x y A hprev
      exact ⟨hcr.trans (Nat.le_succ k), hborn, hnot⟩

theorem solution {α : Type} [DecidableEq α] (S : List α)
    (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt) (k x y : ℕ) (A : StrSym α)
    (hA : StrSym.IsNonterminal A) (hph : IsPhrase lt S k x y A) :
    IsPhrase lt S (StrSym.cr A) x y A ∧ ¬ ∃ B, IsPhrase lt S (StrSym.cr A - 1) x y B := by
  obtain ⟨_, hborn, hnot⟩ := phrase_creation S lt hlt k x y A hph
  exact ⟨hborn, hnot hA⟩

/-- An occurrence at a later level persists through every level since
its intrinsic creation round, with the same two text boundaries. -/
theorem _root_.DynStrings.phrase_between_creation_and_occurrence
    {S : List α} {lt : ℕ → StrSym α → StrSym α → Prop} (hlt : IsOrderFamily lt)
    {k j x y : ℕ} {A : StrSym α} (atLater : IsPhrase lt S k x y A)
    (born : A.cr ≤ j) (earlier : j ≤ k) : IsPhrase lt S j x y A := by
  obtain ⟨_, created, _⟩ := phrase_creation S lt hlt k x y A atLater
  obtain ⟨left, right⟩ := phrase_boundary atLater
  exact phrase_persist created born (boundary_back lt S earlier left) (boundary_back lt S earlier right)

/-- Round compression never increases the number of phrases. -/
theorem _root_.DynStrings.level_length_antitone (S : List α)
    (lt : ℕ → StrSym α → StrSym α → Prop) :
    Antitone (fun k => (level lt S k).length) := by
  intro k l ordered
  induction l, ordered using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    let L := roundLayout lt S j
    have grows (i : ℕ) (hi : i ≤ (level lt S (j + 1)).length) : i ≤ L.pos i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i earlier =>
        exact Nat.succ_le_of_lt ((earlier (Nat.le_of_succ_le hi)).trans_lt (L.pos_strict (Nat.lt_succ_self i) hi))
    let n := (level lt S (j + 1)).length
    exact ((grows n le_rfl).trans (L.valid n le_rfl)).trans ih

/-- A child of a newly created record occurs in the preceding level,
which has at least two phrases. A run needs only its one distinct
child even when its expansion uses several copies. -/
theorem _root_.DynStrings.child_occurs_before_parent_creation
    {S : List α} {lt : ℕ → StrSym α → StrSym α → Prop} (orders : IsOrderFamily lt)
    {r x y : ℕ} {A parent : StrSym α} (created : parent.cr = r + 1)
    (parentPhrase : IsPhrase lt S (r + 1) x y parent)
    (child : match parent with
      | .term _ => False
      | .run B _ => A = B
      | .tuple children => A ∈ children) :
    1 < (level lt S r).length ∧ ∃ u v, IsPhrase lt S r u v A := by
  have nonterminal : parent.IsNonterminal := by
    cases parent <;> simp_all [StrSym.IsNonterminal]
  have noEarlier := (phrase_creation S lt orders (r + 1) x y parent parentPhrase).2.2 nonterminal
  rw [created, Nat.add_sub_cancel] at noEarlier
  obtain ⟨i, hParent, hx, hy⟩ := parentPhrase
  have hi := (List.getElem?_eq_some_iff.mp hParent).1
  let L := roundLayout lt S r
  let a := L.pos i
  let b := L.pos (i + 1)
  let w := level lt S r
  let g := frag w a b
  have hab : a < b := L.pos_strict (Nat.lt_succ_self _) hi
  have hb : b ≤ w.length := L.valid (i + 1) hi
  have hLabel : parent = nextLabel (r + 1) g := Option.some.inj (hParent.symm.trans (L.symbol i hi))
  have big : a + 1 < b := by
    by_contra! small
    have eq : b = a + 1 := by omega
    have ha : a < w.length := hab.trans_le hb
    have single : g = [w[a]] := by
      change frag w a b = _
      rw [eq, frag_single w ha]
    have hx' : bnd lt S r a = x := (L.boundary i hi.le).symm.trans hx
    have hy' : bnd lt S r (a + 1) = y := by
      rw [← eq]
      exact (L.boundary (i + 1) hi).symm.trans hy
    exact noEarlier ⟨w[a], a, List.getElem?_eq_some_iff.mpr ⟨ha, rfl⟩, hx', hy'⟩
  have large : 2 ≤ g.length := by
    change 2 ≤ (frag w a b).length
    rw [frag_length w hb]
    omega
  have childMember : A ∈ g := by
    rw [hLabel] at child
    by_cases odd : (r + 1) % 2 = 1
    · rw [nextLabel, if_pos odd, runRoot, if_pos large] at child
      have same : A = g.headD (.tuple []) := child
      rw [same]
      generalize hg : g = chunk at large ⊢
      cases chunk with
      | nil => simp at large
      | cons head tail => simp
    · simpa only [nextLabel, if_neg odd, if_pos large] using child
  obtain ⟨j, hj, label⟩ := List.getElem_of_mem (mem_of_mem_frag childMember)
  have more : 1 < w.length := by omega
  exact ⟨more, bnd lt S r j, bnd lt S r (j + 1), label ▸ indexed_phrase lt S r hj⟩

private theorem RoundLayout.covers {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {r : ℕ} (L : RoundLayout lt S r) {i : ℕ} (hi : i < (level lt S r).length) :
    ∃ j < (level lt S (r + 1)).length, L.pos j ≤ i ∧ i < L.pos (j + 1) := by
  classical
  let oldCount := (level lt S r).length
  let newCount := (level lt S (r + 1)).length
  have zeroCut : nextCut lt (r + 1) (level lt S r) 0 := by
    unfold nextCut
    split <;> exact Or.inl rfl
  obtain ⟨z, hz, posZero⟩ := (L.cuts 0).mp zeroCut
  have hz0 : z = 0 := by
    by_contra h
    have hlt := L.pos_strict (Nat.pos_of_ne_zero h) hz
    omega
  have first : L.pos 0 = 0 := hz0 ▸ posZero
  have endCut : nextCut lt (r + 1) (level lt S r) oldCount := by
    unfold nextCut
    split <;> exact Or.inr (Or.inl rfl)
  obtain ⟨e, he, posEnd⟩ := (L.cuts oldCount).mp endCut
  have crossing : ∃ j, j ≤ newCount ∧ i < L.pos j := ⟨e, he, posEnd.symm ▸ hi⟩
  obtain ⟨bound, after⟩ := Nat.find_spec crossing
  have positive : 0 < Nat.find crossing := by
    by_contra! h
    have eq : Nat.find crossing = 0 := by omega
    simp [eq, first] at after
  let j := Nat.find crossing - 1
  have next : j + 1 = Nat.find crossing := by omega
  refine ⟨j, by change j < newCount; omega, ?_, by simpa [next] using after⟩
  by_contra! above
  have newCrossing := Nat.find_min' crossing (show j ≤ newCount ∧ i < L.pos j from ⟨by omega, above⟩)
  omega

private theorem RoundLayout.odd_chunk_head {lt : ℕ → StrSym α → StrSym α → Prop}
    {S : List α} {r j i : ℕ} (L : RoundLayout lt S r) (odd : (r + 1) % 2 = 1)
    (hj : j < (level lt S (r + 1)).length) (below : L.pos j ≤ i) (above : i < L.pos (j + 1)) :
    (frag (level lt S r) (L.pos j) (L.pos (j + 1))).headD (.tuple []) =
      (level lt S r)[i]'(above.trans_le (L.valid (j + 1) hj)) := by
  let a := L.pos j
  let b := L.pos (j + 1)
  let w := level lt S r
  have endBound : b ≤ w.length := L.valid (j + 1) hj
  have startBound : a < b := below.trans_lt above
  have ha : a < w.length := startBound.trans_le endBound
  have same : ∀ n (hn : a + n < b), w[a + n]'(hn.trans_le endBound) = w[a] := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      let q := a + (n + 1)
      have aq : a < q := by omega
      have qb : q < b := hn
      have hCut : ¬ RunCut (r + 1) w q := by
        simpa only [nextCut, if_pos odd] using L.no_inner_cut hj aq qb
      have qBound : q < w.length := qb.trans_le endBound
      have predBound : a + n < w.length := by omega
      have predecessor : w[q - 1]? = some (w[a + n]'predBound) := by
        rw [show q - 1 = a + n by omega, List.getElem?_eq_getElem predBound]
      have current : w[q]? = some (w[q]'qBound) := List.getElem?_eq_getElem qBound
      have link := runCut_nonlink (by omega : 0 < q) qBound predecessor current hCut
      exact link.1.symm.trans (ih (by omega))
  have shift : a + (i - a) = i := by omega
  have hi : a + (i - a) < b := by rw [shift]; exact above
  have equal : w[i]'(above.trans_le endBound) = w[a] := by
    simpa only [shift] using same (i - a) hi
  exact (frag_head w startBound endBound _).trans equal.symm

/-- A symbol that disappears between consecutive levels was consumed
as a child of a record created by that round. -/
theorem _root_.DynStrings.parent_of_disappearing_symbol
    {S : List α} {lt : ℕ → StrSym α → StrSym α → Prop} (orders : IsOrderFamily lt)
    {A : StrSym α} {r : ℕ} (before : A ∈ level lt S r) (gone : A ∉ level lt S (r + 1)) :
    ∃ parent x y, parent.cr = r + 1 ∧ IsPhrase lt S (r + 1) x y parent ∧
      match parent with
      | .term _ => False
      | .run B _ => A = B
      | .tuple children => A ∈ children := by
  obtain ⟨i, hi, label⟩ := List.getElem_of_mem before
  let L := roundLayout lt S r
  obtain ⟨j, hj, lo, up⟩ := L.covers hi
  let p := (level lt S (r + 1))[j]
  let w := level lt S r
  let a := L.pos j
  let b := L.pos (j + 1)
  let g := frag w a b
  have hb : b ≤ w.length := L.valid (j + 1) hj
  have hp := indexed_phrase lt S (r + 1) hj
  have hLabel : p = nextLabel (r + 1) g :=
    Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans (L.symbol j hj))
  have large : a + 1 < b := by
    by_contra! small
    have eq : b = a + 1 := by omega
    have same : i = a := by omega
    have ha : a < w.length := by omega
    have single : g = [A] := by
      change frag w a b = _
      rw [eq, frag_single _ ha]
      have carries : w[a]'ha = A := by subst i; exact label
      rw [carries]
    have carried : p = A := hLabel.trans (by rw [single, nextLabel_single])
    exact gone (carried ▸ List.getElem_mem hj)
  have gLarge : 2 ≤ g.length := by
    change 2 ≤ (frag w a b).length
    rw [frag_length w hb]
    omega
  have bornAt : p.cr = r + 1 := by
    have noEarlier : ¬ p.cr ≤ r := by
      intro prior
      obtain ⟨l, found, fromEarlier, toEarlier⟩ :=
        phrase_between_creation_and_occurrence orders hp prior (Nat.le_succ r)
      have hl := (List.getElem?_eq_some_iff.mp found).1
      have middle : a + 1 ≤ w.length := by omega
      have fromOld : bnd lt S r l = bnd lt S r a := fromEarlier.trans (L.boundary j hj.le)
      have toOld : bnd lt S r (l + 1) = bnd lt S r b := toEarlier.trans (L.boundary (j + 1) hj)
      have lo' : bnd lt S r l < bnd lt S r (a + 1) := by
        rw [fromOld]
        exact bnd_strict lt S r (Nat.lt_succ_self _) middle
      have up' : bnd lt S r (a + 1) < bnd lt S r (l + 1) := by
        rw [toOld]
        exact bnd_strict lt S r large hb
      exact no_boundary_between lt S r l hl lo' up' (bnd_mem lt S r middle)
    have rank : p.cr ≤ r + 1 := (phrase_creation S lt orders (r + 1) _ _ _ hp).1
    omega
  refine ⟨p, _, _, bornAt, hp, ?_⟩
  rw [hLabel]
  by_cases odd : (r + 1) % 2 = 1
  · rw [nextLabel, if_pos odd, runRoot, if_pos gLarge]
    exact label.symm.trans (L.odd_chunk_head odd hj lo up).symm
  · rw [nextLabel, if_neg odd, if_pos gLarge]
    change A ∈ g
    exact label ▸ index_mem_frag w lo up hb

theorem _root_.DynStrings.symbol_creation_le_level
    {S : List α} {lt : ℕ → StrSym α → StrSym α → Prop} (orders : IsOrderFamily lt)
    {A : StrSym α} {k : ℕ} (here : A ∈ level lt S k) : A.cr ≤ k := by
  obtain ⟨i, hi, label⟩ := List.getElem_of_mem here
  exact (phrase_creation S lt orders k _ _ A (label ▸ indexed_phrase lt S k hi)).1

theorem _root_.DynStrings.parse_level_symbol_pos (lt : ℕ → StrSym α → StrSym α → Prop)
    (S : List α) (k : ℕ) {A : StrSym α} (here : A ∈ level lt S k) : 0 < A.len :=
  level_len_pos lt S k A here

end CreationHistory

namespace ParseTermination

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

theorem _root_.DynStrings.parse_level_value (lt : ℕ → StrSym α → StrSym α → Prop)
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

theorem _root_.DynStrings.parse_level_final_short (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt)
    (X : List α) {k : ℕ} (hk : kappa X.length ≤ k) : (level lt X k).length ≤ 1 := by
  let b : ℝ := 4 / 3
  let n : ℝ := X.length
  let t := ⌈Real.logb b (4 * max 2 n)⌉₊
  have hc : 2 * t ≤ k := hk
  have hb : 1 < b := by norm_num [b]
  have hx : 0 < 4 * max 2 n := mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _))
  have hpow : 4 * max 2 n ≤ b ^ t := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow hb hx).1 (Nat.le_ceil _)
  have hexp : (t : ℤ) ≤ (((k + 1 + 1) / 2 : ℕ) : ℤ) - 1 := by omega
  have hell : b ^ t ≤ ell (k + 1) := by
    unfold ell
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hb.le hexp
  have h4n : 4 * n ≤ ell (k + 1) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans (hpow.trans hell)
  have hpos : 0 < ell (k + 1) := hx.trans_le (hpow.trans hell)
  have hratio : 4 * n / ell (k + 1) ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using h4n)
  have hbound := (fact_4_4_local_sparsity_exact X k lt hlt).2
  have hlt₂ : ((level lt X k).length : ℝ) < 2 :=
    hbound.trans_le (by linarith only [hratio])
  have hnat : (level lt X k).length < 2 := by exact_mod_cast hlt₂
  omega

theorem val_of_head_at_final (lt : ℕ → StrSym α → StrSym α → Prop) (hlt : IsOrderFamily lt)
    (X : List α) : ((level lt X (kappa X.length)).head?.map StrSym.val).getD [] = X := by
  have hL := parse_level_final_short lt hlt X (k := kappa X.length) le_rfl
  have hval := parse_level_value lt X (kappa X.length)
  generalize level lt X (kappa X.length) = L at hL hval ⊢
  cases L with
  | nil => exact hval
  | cons A tail =>
    have ht : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hL; omega)
    subst tail
    simpa [StrSym.valL] using hval

theorem canonical_grammar_root_iff :
    ∀ (α : Type) [DecidableEq α] (lt : ℕ → StrSym α → StrSym α → Prop), IsOrderFamily lt →
      ∀ X Y : List α,
        (level lt X (kappa X.length)).head? = (level lt Y (kappa Y.length)).head? ↔ X = Y := by
  intro α _ lt hlt X Y
  constructor
  · intro he
    have hval := congrArg (fun p : Option (StrSym α) => (p.map StrSym.val).getD []) he
    exact (val_of_head_at_final lt hlt X).symm.trans (hval.trans (val_of_head_at_final lt hlt Y))
  · rintro rfl
    rfl

end ParseTermination

namespace ParseSymbolHistory

open DynStrings

private abbrev Order (α : Type) := StrSym α → StrSym α → Prop

variable {α : Type}

private theorem mem_unfolding [DecidableEq α] {w : List (StrSym α)} {A : StrSym α} :
    A ∈ StrSym.symsL w ↔ ∃ B ∈ w, A ∈ B.syms := by
  induction w with
  | nil => simp [StrSym.symsL]
  | cons B w ih => simp [StrSym.symsL, ih]

private theorem mem_own_unfolding [DecidableEq α] (A : StrSym α) : A ∈ A.syms := by
  cases A <;> simp [StrSym.syms]

private theorem crMax_le {w : List (StrSym α)} {k : ℕ}
    (h : ∀ A ∈ w, A.cr ≤ k) : StrSym.crMax w ≤ k := by
  induction w with
  | nil => simp [StrSym.crMax]
  | cons A w ih =>
    exact max_le (h A (by simp)) (ih fun B hB => h B (by simp [hB]))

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

private theorem block_no_interior_cut {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w) :
    b ≤ w.length ∧ ∀ c, a < c → c < b → ¬ IsCut lt k w c := by
  let L := cuts lt k w
  change (a, b) ∈ L.zip L.tail at h
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h
  rw [List.getElem_zip, List.getElem_tail] at heq
  have hlen : j + 1 < L.length := by
    simp only [List.length_zip, List.length_tail] at hj
    omega
  have hj' : j < L.length := Nat.lt_of_succ_lt hlen
  have ha : L[j] = a := congrArg Prod.fst heq
  have hb : L[j + 1] = b := (congrArg Prod.snd heq)
  have hbLen : b ≤ w.length := (mem_cuts.mp (hb ▸ List.getElem_mem hlen)).1
  refine ⟨hbLen, ?_⟩
  intro c hac hcb hc
  have hcL : c ∈ L := mem_cuts.mpr ⟨by omega, hc⟩
  obtain ⟨i, hi, heqc⟩ := List.getElem_of_mem hcL
  have hsorted := List.pairwise_iff_getElem.mp (show L.Pairwise (· < ·) from cuts_increasing lt k w)
  rcases lt_trichotomy i j with hij | hij | hij
  · have hca : c < a := calc
      c = L[i] := heqc.symm
      _ < L[j] := hsorted i j hi hj' hij
      _ = a := ha
    exact (not_lt_of_ge hac.le) hca
  · subst i
    exact (lt_irrefl _) (ha.symm.trans heqc ▸ hac)
  · rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with he | hlt
    · subst i
      exact (lt_irrefl _) (heqc.symm.trans hb ▸ hcb)
    · have hbc : b < c := calc
        b = L[j + 1] := hb.symm
        _ < L[i] := hsorted (j + 1) i hlen hi hlt
        _ = c := heqc
      exact (not_lt_of_ge hcb.le) hbc

private theorem active_in_block {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w)
    (hlen : 2 ≤ b - a) {A : StrSym α} (hA : A ∈ frag w a b) : Active k A := by
  obtain ⟨hb, hcuts⟩ := block_no_interior_cut h
  obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hA
  have hi' : i < b - a := by
    simp only [frag, List.length_take, List.length_drop] at hi
    omega
  have hj : a + i < w.length := by omega
  have hget : w[a + i]? = some A := by
    apply List.getElem?_eq_some_iff.mpr
    exact ⟨hj, by simpa [frag] using hval⟩
  by_contra hp
  by_cases ha : i = 0
  · apply hcuts (a + 1) (by omega) (by omega)
    exact Or.inr (Or.inr ⟨by omega, by omega, Or.inl ⟨A, by simpa [ha] using hget, hp⟩⟩)
  · apply hcuts (a + i) (by omega) (by omega)
    exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr (Or.inl ⟨A, hget, hp⟩)⟩)

private theorem mem_of_mem_frag {w : List (StrSym α)} {a b : ℕ} {A : StrSym α}
    (h : A ∈ frag w a b) : A ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

-- The property is inherited by older symbols in a new symbol's unfolding.
private def CreatedBy (k : ℕ) (A : StrSym α) : Prop :=
    A.cr ≤ k ∧ (A.IsTuple → Even A.cr ∧ 0 < A.cr)

variable [DecidableEq α]

private theorem round_preserves_createdBy (lt : ℕ → StrSym α → StrSym α → Prop)
    (w : List (StrSym α)) (k : ℕ) (hw : ∀ A ∈ StrSym.symsL w, CreatedBy k A) :
    ∀ A ∈ StrSym.symsL (DynStrings.round lt (k + 1) w), CreatedBy (k + 1) A := by
  classical
  have hold (B : StrSym α) (hB : B ∈ w) (A : StrSym α) (hA : A ∈ B.syms) :
      CreatedBy (k + 1) A :=
    let h := hw A (mem_unfolding.mpr ⟨B, hB, hA⟩)
    ⟨h.1.trans (Nat.le_succ k), h.2⟩
  have hcr (A : StrSym α) (hA : A ∈ w) : A.cr < k + 1 :=
    Nat.lt_succ_of_le (hw A (mem_unfolding.mpr ⟨A, hA, mem_own_unfolding A⟩)).1
  intro A hA
  obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
  unfold DynStrings.round at hB
  split at hB
  next hk =>
    obtain ⟨g, hg, hBg⟩ := List.mem_flatMap.mp hB
    have hsub (C : StrSym α) (hC : C ∈ g) : C ∈ w := by
      rw [← List.flatten_splitBy (fun a b : StrSym α => decide (a = b)) w]
      exact List.mem_flatten.mpr ⟨g, hg, hC⟩
    cases g with
    | nil => simp at hBg
    | cons C g =>
      dsimp only at hBg
      split at hBg
      next hc =>
        have hC : C ∈ w := hsub C (by simp)
        simp only [List.mem_singleton] at hBg
        subst B
        rw [StrSym.syms, Finset.mem_insert] at hAB
        rcases hAB with rfl | hAold
        · refine ⟨?_, by simp [StrSym.IsTuple]⟩
          rw [StrSym.cr]
          exact Nat.sInf_le ⟨Nat.odd_iff.mpr hk, hcr C hC, hc.2⟩
        · exact hold C hC A hAold
      next _ => exact hold B (hsub B hBg) A hAB
  next hk =>
    obtain ⟨⟨a, b⟩, hab, hBb⟩ := List.mem_flatMap.mp hB
    dsimp only at hBb
    split at hBb
    next hlen =>
      simp only [List.mem_singleton] at hBb
      subst B
      rw [StrSym.syms, Finset.mem_insert] at hAB
      rcases hAB with rfl | hAold
      · have hev : Even (k + 1) := Nat.even_iff.mpr (by omega)
        have hmax : StrSym.crMax (frag w a b) < k + 1 :=
          Nat.lt_succ_of_le (crMax_le fun C hC =>
            Nat.le_of_lt_succ (hcr C (mem_of_mem_frag hC)))
        have hvalid : k + 1 ∈ {j : ℕ | Even j ∧ StrSym.crMax (frag w a b) < j ∧
            ∀ C ∈ frag w a b, Active j C} :=
          ⟨hev, hmax, fun _ hC => active_in_block hab hlen hC⟩
        have hmin := Nat.sInf_mem ⟨k + 1, hvalid⟩
        exact ⟨Nat.sInf_le hvalid, fun _ => ⟨hmin.1, Nat.zero_lt_of_lt hmin.2.1⟩⟩
      · obtain ⟨C, hC, hAC⟩ := mem_unfolding.mp hAold
        exact hold C (mem_of_mem_frag hC) A hAC
    next _ => exact hold B (mem_of_mem_frag hBb) A hAB

private theorem level_createdBy (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : ∀ A ∈ StrSym.symsL (level lt X k), CreatedBy k A := by
  induction k with
  | zero =>
    intro A hA
    obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
    rw [level] at hB
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hB
    simp only [StrSym.syms, Finset.mem_singleton] at hAB
    subst A
    simp [CreatedBy, StrSym.cr, StrSym.IsTuple]
  | succ k ih => exact round_preserves_createdBy lt (level lt X k) k ih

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
private theorem flatten_blocks (r : ℕ → Order α) (k : ℕ) (w : List (StrSym α)) :
    ((blockIntervals r k w).map (fun p => frag w p.1 p.2)).flatten = w := by
  let L := cuts r k w
  obtain ⟨tail, hL, hend⟩ := cuts_endpoints r k w
  have hnonempty : L ≠ [] := by simp [L, hL]
  have hpos := List.length_pos_of_ne_nil hnonempty
  have hj : L.length - 1 < L.length := by omega
  have hj' : (L.zip L.tail).length = L.length - 1 := by
    simp [List.length_zip, min_eq_right (Nat.sub_le _ _)]
  have he := fragments_prefix w (cuts_increasing r k w) hj
  change (((L.zip L.tail).take (L.length - 1)).map _).flatten = frag w (L.headD 0) _ at he
  have hh : L.headD 0 = 0 := by simp [L, hL]
  have ht : L[L.length - 1] = w.length := by
    rw [← List.getLast_eq_getElem hnonempty]
    simpa [L, hL] using hend
  have htake : (L.zip L.tail).take (L.length - 1) = L.zip L.tail := by
    rw [← hj', List.take_length]
  rw [htake, hh, ht] at he
  simpa [frag, blockIntervals, L] using he

private theorem round_symbol_history (r : Order α) (k : ℕ) (w : List (StrSym α)) (A : StrSym α) :
    A ∈ StrSym.symsL (DynStrings.round (fun _ => r) k w) ↔
      A ∈ DynStrings.round (fun _ => r) k w ∨ A ∈ StrSym.symsL w := by
  classical
  unfold DynStrings.round
  split
  · unfold runRound
    let G := w.splitBy (fun A B : StrSym α => decide (A = B))
    have hG : G.flatten = w := List.flatten_splitBy _ _
    let f (g : List (StrSym α)) : List (StrSym α) :=
      match g with
      | [] => []
      | B :: _ => if 2 ≤ g.length ∧ Active k B then [.run B g.length] else g
    change A ∈ StrSym.symsL (G.flatMap f) ↔ A ∈ G.flatMap f ∨ A ∈ StrSym.symsL w
    have hsub (g : List (StrSym α)) (hg : g ∈ G) : g.Sublist w :=
      hG ▸ List.sublist_flatten_of_mem hg
    have heq (B C : StrSym α) {g : List (StrSym α)} (hg : B :: g ∈ G) (hC : C ∈ B :: g) :
        C = B := by
      have hc : (B :: g).IsChain Eq := (List.isChain_of_mem_splitBy hg).imp (by simp)
      rcases List.mem_cons.mp hC with h | h
      · exact h
      · exact ((List.pairwise_cons.mp hc.pairwise).1 C h).symm
    constructor
    · intro hA
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
      obtain ⟨g, hg, hBg⟩ := List.mem_flatMap.mp hB
      cases g with
      | nil => simp [f] at hBg
      | cons C g =>
        simp only [f] at hBg
        split at hBg
        next _ =>
          simp only [List.mem_singleton] at hBg
          subst B
          rw [StrSym.syms, Finset.mem_insert] at hAB
          rcases hAB with h | h
          · exact Or.inl (h ▸ hB)
          · exact Or.inr (mem_unfolding.mpr ⟨C, (hsub _ hg).subset (by simp), h⟩)
        next _ => exact Or.inr (mem_unfolding.mpr ⟨B, (hsub _ hg).subset hBg, hAB⟩)
    · rintro (h | h)
      · exact mem_unfolding.mpr ⟨A, h, mem_own_unfolding A⟩
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp h
      obtain ⟨g, hg, hBg⟩ := List.mem_flatten.mp (hG ▸ hB)
      cases g with
      | nil => simp at hBg
      | cons C g =>
        have he := heq C B hg hBg
        subst B
        by_cases ha : 2 ≤ g.length + 1 ∧ Active k C
        · exact mem_unfolding.mpr ⟨.run C (C :: g).length,
            List.mem_flatMap.mpr ⟨C :: g, hg, by dsimp [f]; rw [if_pos ha]; simp⟩,
            by simp [StrSym.syms, hAB]⟩
        · exact mem_unfolding.mpr ⟨C, List.mem_flatMap.mpr ⟨C :: g, hg, by dsimp [f]; rw [if_neg ha]; simp⟩, hAB⟩
  · unfold blockRound
    let L := blockIntervals (fun _ => r) k w
    let f (p : ℕ × ℕ) := if 2 ≤ p.2 - p.1 then [StrSym.tuple (frag w p.1 p.2)] else frag w p.1 p.2
    change A ∈ StrSym.symsL (L.flatMap f) ↔ A ∈ L.flatMap f ∨ A ∈ StrSym.symsL w
    constructor
    · intro hA
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
      obtain ⟨p, hp, hBp⟩ := List.mem_flatMap.mp hB
      simp only [f] at hBp
      split at hBp
      next _ =>
        simp only [List.mem_singleton] at hBp
        subst B
        rw [StrSym.syms, Finset.mem_insert] at hAB
        rcases hAB with h | h
        · exact Or.inl (h ▸ hB)
        obtain ⟨C, hC, hAC⟩ := mem_unfolding.mp h
        exact Or.inr (mem_unfolding.mpr ⟨C, mem_of_mem_frag hC, hAC⟩)
      next _ => exact Or.inr (mem_unfolding.mpr ⟨B, mem_of_mem_frag hBp, hAB⟩)
    · rintro (h | h)
      · exact mem_unfolding.mpr ⟨A, h, mem_own_unfolding A⟩
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp h
      rw [← flatten_blocks (fun _ => r) k w] at hB
      obtain ⟨g, hg, hBg⟩ := List.mem_flatten.mp hB
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      by_cases ha : 2 ≤ p.2 - p.1
      · exact mem_unfolding.mpr ⟨.tuple (frag w p.1 p.2),
          List.mem_flatMap.mpr ⟨p, hp, by simp [f, ha]⟩,
          Finset.mem_insert_of_mem (mem_unfolding.mpr ⟨B, hBg, hAB⟩)⟩
      · exact mem_unfolding.mpr ⟨B, List.mem_flatMap.mpr ⟨p, hp, by simpa [f, ha]⟩, hAB⟩

theorem _root_.DynStrings.parse_level_symbol_history (lt : ℕ → Order α) (X : List α) (k : ℕ) (A : StrSym α) :
    A ∈ StrSym.symsL (level lt X k) ↔ ∃ j ≤ k, A ∈ level lt X j := by
  induction k with
  | zero =>
    constructor
    · intro h
      obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp h
      obtain ⟨c, _, hc⟩ := List.mem_map.mp hB
      subst B
      simp only [StrSym.syms, Finset.mem_singleton] at hAB
      exact ⟨0, le_rfl, hAB ▸ hB⟩
    · rintro ⟨j, hj, hm⟩
      obtain rfl : j = 0 := by omega
      exact mem_unfolding.mpr ⟨A, hm, mem_own_unfolding A⟩
  | succ k ih =>
    have h := round_symbol_history (lt (k + 1)) (k + 1) (level lt X k) A
    change A ∈ StrSym.symsL (level lt X (k + 1)) ↔
      A ∈ level lt X (k + 1) ∨ A ∈ StrSym.symsL (level lt X k) at h
    rw [h, ih]
    constructor
    · rintro (hm | ⟨j, hj, hm⟩)
      · exact ⟨k + 1, le_rfl, hm⟩
      · exact ⟨j, by omega, hm⟩
    · rintro ⟨j, hj, hm⟩
      rcases lt_or_ge k j with hh | hh
      · obtain rfl : j = k + 1 := by omega
        exact Or.inl hm
      · exact Or.inr ⟨j, hh, hm⟩

end ParseSymbolHistory

open DynStrings

namespace DynStrings.Supplement

/-- A nonroot occurrence just before its parent round certifies the
earlier active order entries of that occurrence. Its text boundaries
persist back to its intrinsic creation round. -/
theorem neededPair_of_parent_interval {α : Type} [DecidableEq α]
    {lt : ℕ → StrSym α → StrSym α → Prop} (orders : IsOrderFamily lt)
    {W : Multiset (List α)} {X : List α} (member : X ∈ W) {A : StrSym α}
    {x y k parentRound : ℕ} (child : IsPhrase lt X (parentRound - 1) x y A)
    (nonroot : 1 < (level lt X (parentRound - 1)).length)
    (evenRound : Even k) (atLeastTwo : 2 ≤ k) (active : Active k A)
    (birth : A.cr < k) (parentBound : k ≤ parentRound) :
    (A, k) ∈ neededPairs lt W := by
  have predecessor : k - 1 ≤ parentRound - 1 := Nat.sub_le_sub_right parentBound _
  have h := phrase_between_creation_and_occurrence orders child (by omega) predecessor
  obtain ⟨i, found, _, _⟩ := h
  have nonSingleton : (level lt X (k - 1)).length ≠ 1 :=
    Nat.ne_of_gt (nonroot.trans_le (level_length_antitone X lt predecessor))
  exact ⟨evenRound, atLeastTwo, active, X, member, nonSingleton, List.mem_of_getElem? found⟩

theorem neededPair_of_parent_at_creation {α : Type} [DecidableEq α]
    {lt : ℕ → StrSym α → StrSym α → Prop} (orders : IsOrderFamily lt)
    {W : Multiset (List α)} {X : List α} (member : X ∈ W) {A parent : StrSym α}
    {x y k r : ℕ} (creation : parent.cr = r + 1) (atBirth : IsPhrase lt X (r + 1) x y parent)
    (child : match parent with
      | .term _ => False
      | .run B _ => A = B
      | .tuple children => A ∈ children)
    (evenRound : Even k) (atLeastTwo : 2 ≤ k) (active : Active k A)
    (birth : A.cr < k) (parentBound : k ≤ r + 1) :
    (A, k) ∈ neededPairs lt W := by
  obtain ⟨more, u, v, here⟩ := child_occurs_before_parent_creation orders creation atBirth child
  exact neededPair_of_parent_interval orders member (parentRound := r + 1)
    (by simpa using here) (by simpa using more) evenRound atLeastTwo active birth parentBound

private theorem spell_append {α : Type} (left right : List (StrSym α)) :
    StrSym.valL (left ++ right) = StrSym.valL left ++ StrSym.valL right := by
  induction left with
  | nil => rfl
  | cons A tail ih => simp [StrSym.valL, ih, List.append_assoc]

private theorem nonroot_symbol_shorter {α : Type} [DecidableEq α]
    (lt : ℕ → StrSym α → StrSym α → Prop) (X : List α) (k : ℕ) (A : StrSym α)
    (here : A ∈ level lt X k) (several : 1 < (level lt X k).length) : A.len < X.length := by
  obtain ⟨left, right, shape⟩ := List.append_of_mem here
  have val := parse_level_value lt X k
  rw [shape, spell_append, StrSym.valL] at val
  have sizes : (StrSym.valL left).length + A.len + (StrSym.valL right).length = X.length := by
    have eq := congrArg List.length val
    simp only [List.length_append] at eq
    change (StrSym.valL left).length + (A.len + (StrSym.valL right).length) = X.length at eq
    omega
  have positive : 0 < (StrSym.valL left).length + (StrSym.valL right).length := by
    cases left with
    | nil =>
      cases right with
      | nil => rw [shape] at several; simp at several
      | cons B tail =>
        have pos := parse_level_symbol_pos lt X k (A := B) (by rw [shape]; simp)
        simp only [StrSym.valL, List.length_append, List.length_nil, Nat.zero_add]
        change 0 < B.len + (StrSym.valL tail).length
        omega
    | cons B tail =>
      have pos := parse_level_symbol_pos lt X k (A := B) (by rw [shape]; simp)
      simp only [StrSym.valL, List.length_append]
      change 0 < B.len + (StrSym.valL tail).length + (StrSym.valL right).length
      omega
  omega

private theorem eventual_parent_of_nonroot {α : Type} [DecidableEq α]
    {lt : ℕ → StrSym α → StrSym α → Prop} (orders : IsOrderFamily lt)
    {X : List α} {A : StrSym α} {k : ℕ} (here : A ∈ level lt X k)
    (nonroot : 1 < (level lt X k).length) :
    ∃ r parent x y, k < r ∧ r ≤ kappa X.length ∧ parent.cr = r ∧ IsPhrase lt X r x y parent ∧
      match parent with
      | .term _ => False
      | .run B _ => A = B
      | .tuple children => A ∈ children := by
  classical
  let last := kappa X.length
  have hLast : (level lt X last).length ≤ 1 := parse_level_final_short lt orders X le_rfl
  have hK : k < last := by
    by_contra! exited
    have atMostOne := parse_level_final_short lt orders X exited
    exact Nat.not_le_of_lt nonroot atMostOne
  have absent : A ∉ level lt X last := by
    intro mem
    have value := parse_level_value lt X last
    have short := nonroot_symbol_shorter lt X k A here nonroot
    cases final : level lt X last with
    | nil => simp [final] at mem
    | cons B tail =>
      rw [final] at hLast
      have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hLast; omega)
      subst tail
      have equal : A = B := by simpa [final] using mem
      subst B
      rw [final] at value
      have eq : A.len = X.length := by
        simpa [StrSym.valL, StrSym.len] using congrArg List.length value
      omega
  have disappears : ∃ t, A ∉ level lt X (k + t) := by
    exact ⟨last - k, by rwa [show k + (last - k) = last by omega]⟩
  let t := Nat.find disappears
  have after : A ∉ level lt X (k + t) := Nat.find_spec disappears
  have positive : 0 < t := by
    by_contra! zero
    have eq : t = 0 := by omega
    exact after (by simpa [eq] using here)
  have bound : t ≤ last - k := Nat.find_min' disappears (show A ∉ level lt X (k + (last - k)) from
    by rwa [show k + (last - k) = last by omega])
  have still : A ∈ level lt X (k + (t - 1)) := by
    by_contra gone
    have earlier := Nat.find_min' disappears gone
    change t ≤ t - 1 at earlier
    omega
  have goneNext : A ∉ level lt X (k + (t - 1) + 1) := by
    rwa [show k + (t - 1) + 1 = k + t by omega]
  obtain ⟨parent, x, y, creation, phrase, child⟩ :=
    parent_of_disappearing_symbol orders still goneNext
  exact ⟨k + (t - 1) + 1, parent, x, y, by omega, by omega, creation, phrase, child⟩

/-- Round support is witnessed by a direct parent created in a member
string. A run contributes a single owning child slot. -/
def SupportsParentRound {α : Type} [DecidableEq α]
    (lt : ℕ → StrSym α → StrSym α → Prop) (W : Multiset (List α))
    (A : StrSym α) (r : ℕ) : Prop :=
  ∃ X ∈ W, ∃ parent x y,
    r ≤ kappa X.length ∧ parent.cr = r ∧ IsPhrase lt X r x y parent ∧
      match parent with
      | .term _ => False
      | .run B _ => A = B
      | .tuple children => A ∈ children

/-- The parse itself characterizes the needed order entries by an
active-even window ending at a supporting parent creation round. -/
theorem neededPair_iff_supporting_parent {α : Type} [DecidableEq α]
    {lt : ℕ → StrSym α → StrSym α → Prop} (orders : IsOrderFamily lt)
    (W : Multiset (List α)) (A : StrSym α) (k : ℕ) :
    (A, k) ∈ neededPairs lt W ↔
      Even k ∧ 2 ≤ k ∧ Active k A ∧ A.cr < k ∧ ∃ r, k ≤ r ∧ SupportsParentRound lt W A r := by
  constructor
  · rintro ⟨evenRound, atLeastTwo, active, X, member, nonsingle, here⟩
    change (level lt X (k - 1)).length ≠ 1 at nonsingle
    change A ∈ level lt X (k - 1) at here
    have nonroot : 1 < (level lt X (k - 1)).length := by
      have pos := List.length_pos_of_mem here
      omega
    obtain ⟨r, parent, x, y, after, bound, birthParent, phrase, child⟩ :=
      eventual_parent_of_nonroot orders here nonroot
    have birth := symbol_creation_le_level orders here
    exact ⟨evenRound, atLeastTwo, active, by omega, r, by omega,
      X, member, parent, x, y, bound, birthParent, phrase, child⟩
  · rintro ⟨evenRound, atLeastTwo, active, birth, r, after, X, member, parent, x, y,
      _, birthParent, phrase, child⟩
    cases r with
    | zero => omega
    | succ r =>
      exact neededPair_of_parent_at_creation orders member birthParent phrase child evenRound atLeastTwo
        active birth after

noncomputable def supportingRounds {α : Type} [DecidableEq α]
    (lt : ℕ → StrSym α → StrSym α → Prop) (W : Multiset (List α)) (A : StrSym α) : Finset ℕ := by
  classical
  exact (Finset.range (W.toFinset.sup (fun X => kappa X.length) + 1)).filter
    (SupportsParentRound lt W A)

theorem mem_supportingRounds {α : Type} [DecidableEq α]
    {lt : ℕ → StrSym α → StrSym α → Prop} {W : Multiset (List α)} {A : StrSym α} {r : ℕ} :
    r ∈ supportingRounds lt W A ↔ SupportsParentRound lt W A r := by
  classical
  simp only [supportingRounds, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · rintro h
    have support := h
    obtain ⟨X, member, _, _, _, bound, _, _, _⟩ := h
    have atMost : kappa X.length ≤ W.toFinset.sup (fun Y => kappa Y.length) :=
      Finset.le_sup (f := fun Y : List α => kappa Y.length) (Multiset.mem_toFinset.mpr member)
    exact ⟨Nat.lt_succ_of_le (bound.trans atMost), support⟩

noncomputable def maximumParentRound {α : Type} [DecidableEq α]
    (lt : ℕ → StrSym α → StrSym α → Prop) (W : Multiset (List α)) (A : StrSym α) : ℕ := by
  classical
  exact if present : (supportingRounds lt W A).Nonempty then (supportingRounds lt W A).max' present else 0

theorem le_maximumParentRound_iff {α : Type} [DecidableEq α]
    (lt : ℕ → StrSym α → StrSym α → Prop) (W : Multiset (List α)) (A : StrSym α)
    (k : ℕ) (positive : 0 < k) :
    k ≤ maximumParentRound lt W A ↔ ∃ r, k ≤ r ∧ SupportsParentRound lt W A r := by
  classical
  let rounds := supportingRounds lt W A
  by_cases present : rounds.Nonempty
  · have value : maximumParentRound lt W A = rounds.max' present := by
      unfold maximumParentRound
      rw [dif_pos present]
    rw [value]
    constructor
    · intro bound
      exact ⟨_, bound, mem_supportingRounds.mp (Finset.max'_mem rounds present)⟩
    · rintro ⟨r, bound, support⟩
      exact bound.trans (Finset.le_max' rounds _ (mem_supportingRounds.mpr support))
  · have value : maximumParentRound lt W A = 0 := by
      unfold maximumParentRound
      rw [dif_neg present]
    rw [value]
    constructor
    · intro bound
      omega
    · rintro ⟨r, _, support⟩
      exact (present ⟨r, mem_supportingRounds.mpr support⟩).elim

theorem neededPair_iff_maximum_parent_round {α : Type} [DecidableEq α]
    {lt : ℕ → StrSym α → StrSym α → Prop} (orders : IsOrderFamily lt)
    (W : Multiset (List α)) (A : StrSym α) (k : ℕ) :
    (A, k) ∈ neededPairs lt W ↔
      Even k ∧ 2 ≤ k ∧ Active k A ∧ A.cr < k ∧ k ≤ maximumParentRound lt W A := by
  rw [neededPair_iff_supporting_parent orders]
  constructor
  · rintro ⟨evenRound, enough, active, birth, support⟩
    exact ⟨evenRound, enough, active, birth, (le_maximumParentRound_iff lt W A k (by omega)).mpr support⟩
  · rintro ⟨evenRound, enough, active, birth, bound⟩
    exact ⟨evenRound, enough, active, birth, (le_maximumParentRound_iff lt W A k (by omega)).mp bound⟩

end DynStrings.Supplement

open DynStrings

namespace DynStrings.Supplement

/-- Count physical child slots of one grammar record. A run holds one
reference to its child, independent of the repetition exponent. -/
def parentChildSlots {α : Type} : StrSym α → List (StrSym α)
  | .term _ => []
  | .run child _ => [child]
  | .tuple children => children

private theorem mem_parentChildSlots {α : Type} (A P : StrSym α) :
    A ∈ parentChildSlots P ↔
      match P with
      | .term _ => False
      | .run B _ => A = B
      | .tuple children => A ∈ children := by
  cases P <;> simp [parentChildSlots]

private theorem grammar_iff_birth_phrase {α : Type} [DecidableEq α]
    {lt : ℕ → StrSym α → StrSym α → Prop} (orders : IsOrderFamily lt) (X : List α) (P : StrSym α) :
    P ∈ grammar lt X ↔ P.cr ≤ kappa X.length ∧ ∃ x y, IsPhrase lt X P.cr x y P := by
  unfold grammar
  rw [parse_level_symbol_history]
  constructor
  · rintro ⟨j, bound, here⟩
    have born := symbol_creation_le_level orders here
    obtain ⟨i, hi, label⟩ := List.getElem_of_mem here
    have phrase : IsPhrase lt X j (bnd lt X j i) (bnd lt X j (i + 1)) P :=
      ⟨i, List.getElem?_eq_some_iff.mpr ⟨hi, label⟩, rfl, rfl⟩
    exact ⟨born.trans bound, _, _, phrase_between_creation_and_occurrence orders phrase le_rfl born⟩
  · rintro ⟨bound, x, y, i, found, _, _⟩
    exact ⟨P.cr, bound, List.mem_of_getElem? found⟩

theorem supportsParentRound_iff_grammar_record {α : Type} [DecidableEq α]
    {lt : ℕ → StrSym α → StrSym α → Prop} (orders : IsOrderFamily lt)
    (W : Multiset (List α)) (A : StrSym α) (r : ℕ) :
    SupportsParentRound lt W A r ↔
      ∃ X ∈ W, ∃ P ∈ grammar lt X, P.cr = r ∧ A ∈ parentChildSlots P := by
  constructor
  · rintro ⟨X, member, P, x, y, bound, created, phrase, child⟩
    have atBirth : IsPhrase lt X P.cr x y P := by simpa only [created] using phrase
    have gram := (grammar_iff_birth_phrase orders X P).mpr ⟨created.symm ▸ bound, x, y, atBirth⟩
    exact ⟨X, member, P, gram, created, (mem_parentChildSlots A P).mpr child⟩
  · rintro ⟨X, member, P, gram, created, child⟩
    obtain ⟨bound, x, y, atBirth⟩ := (grammar_iff_birth_phrase orders X P).mp gram
    exact ⟨X, member, P, x, y, created ▸ bound, created, created ▸ atBirth, (mem_parentChildSlots A P).mp child⟩

/-- Each distinct stored parent contributes its own child slots once,
regardless of how many roots reach it. -/
noncomputable def parentRoundCount {α : Type} [DecidableEq α]
    (records : Finset (StrSym α)) (A : StrSym α) (r : ℕ) : ℕ :=
  ∑ P ∈ records, if P.cr = r then (parentChildSlots P).count A else 0

theorem parentRoundCount_remove_record {α : Type} [DecidableEq α]
    (records : Finset (StrSym α)) (A P : StrSym α) (r : ℕ) (present : P ∈ records) :
    parentRoundCount (records.erase P) A r =
      parentRoundCount records A r - (if P.cr = r then (parentChildSlots P).count A else 0) := by
  unfold parentRoundCount
  have erased := Finset.sum_erase_add records (fun B => if B.cr = r then (parentChildSlots B).count A else 0) present
  omega

private theorem parentRoundCount_pos_iff {α : Type} [DecidableEq α]
    (records : Finset (StrSym α)) (A : StrSym α) (r : ℕ) :
    0 < parentRoundCount records A r ↔ ∃ P ∈ records, P.cr = r ∧ A ∈ parentChildSlots P := by
  unfold parentRoundCount
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨P, present, positive⟩
    by_cases created : P.cr = r
    · refine ⟨P, present, created, ?_⟩
      by_contra absent
      simpa [created, List.count_eq_zero.mpr absent] using positive
    · simp [created] at positive
  · rintro ⟨P, present, created, child⟩
    refine ⟨P, present, ?_⟩
    rw [if_pos created]
    exact Nat.pos_of_ne_zero (fun h => (List.count_eq_zero.mp h) child)

theorem parentRoundCount_pos_of_child_slot {α : Type} [DecidableEq α]
    (records : Finset (StrSym α)) (A P : StrSym α) (present : P ∈ records)
    (child : A ∈ parentChildSlots P) : 0 < parentRoundCount records A P.cr :=
  (parentRoundCount_pos_iff records A P.cr).mpr ⟨P, present, rfl, child⟩

theorem parentRoundCount_live_iff_support {α : Type} [DecidableEq α]
    {lt : ℕ → StrSym α → StrSym α → Prop} (orders : IsOrderFamily lt)
    (W : Multiset (List α)) (A : StrSym α) (r : ℕ) :
    0 < parentRoundCount (W.toFinset.biUnion (grammar lt)) A r ↔ SupportsParentRound lt W A r := by
  classical
  rw [parentRoundCount_pos_iff, supportsParentRound_iff_grammar_record orders]
  constructor
  · rintro ⟨P, live, rank, child⟩
    obtain ⟨X, member, gram⟩ := Finset.mem_biUnion.mp live
    exact ⟨X, Multiset.mem_toFinset.mp member, P, gram, rank, child⟩
  · rintro ⟨X, member, P, gram, rank, child⟩
    exact ⟨P, Finset.mem_biUnion.mpr ⟨X, Multiset.mem_toFinset.mpr member, gram⟩, rank, child⟩

theorem needed_pair_iff_resident_parent_slot_counts {α : Type} [DecidableEq α]
    (lt : ℕ → StrSym α → StrSym α → Prop) (orders : IsOrderFamily lt)
    (W : Multiset (List α)) (A : StrSym α) (k : ℕ) :
    (A, k) ∈ neededPairs lt W ↔
      Even k ∧ 2 ≤ k ∧ Active k A ∧ A.cr < k ∧
        ∃ r, k ≤ r ∧ 0 < ∑ P ∈ W.toFinset.biUnion (grammar lt),
          if P.cr = r then
            (match P with
              | .term _ => []
              | .run child _ => [child]
              | .tuple children => children).count A
          else 0 := by
  change (A, k) ∈ neededPairs lt W ↔
    Even k ∧ 2 ≤ k ∧ Active k A ∧ A.cr < k ∧
      ∃ r, k ≤ r ∧ 0 < parentRoundCount (W.toFinset.biUnion (grammar lt)) A r
  simp only [parentRoundCount_live_iff_support orders, neededPair_iff_supporting_parent orders]

end DynStrings.Supplement

theorem solution {α : Type} [DecidableEq α] (lt : Nat → StrSym α → StrSym α → Prop) (orders : IsOrderFamily lt) (W : Multiset (List α)) (A : StrSym α) (k : Nat) : (A, k) ∈ neededPairs lt W ↔ Even k ∧ 2 ≤ k ∧ Active k A ∧ A.cr < k ∧ (∃ r : Nat, k ≤ r ∧ 0 < Finset.sum (W.toFinset.biUnion (grammar lt)) (fun P => if P.cr = r then List.count A (match P with | .term _ => [] | .run child _ => [child] | .tuple children => children) else 0)) :=
  needed_pair_iff_resident_parent_slot_counts lt orders W A k
