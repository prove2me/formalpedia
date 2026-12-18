-- Prove2me | solution 1 for LearnFairAlloc.fteInterval_mem_NP
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:04:12.345525+00:00
-- url     : https://prove2.me/submissions/ba104221-6388-4c60-a966-620fdfd6e886

import Mathlib
import Definitions.hex_b2.hex_99.Def_LearnFairAlloc_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_18.hex_75.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List_Size
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Theorems.hex_8b.hex_82.Thm_CookPvsNP_mem_P_of_polyReducible
import Theorems.hex_a3.hex_6e.Thm_SetCoverThreshold_SetCover_SCT_mealy_polyTime
import Theorems.hex_98.hex_f0.Thm_NetworkEquilibriumCLS_checkLang_mem_P_of_clib
set_option autoImplicit false
namespace NPM
open LearnFairAlloc
def symOf : FTSym → ℕ
  | .one => 1
  | .zero => 0
  | .sep => 2
def toSym : ℕ → FTSym
  | 0 => .zero
  | 1 => .one
  | _ => .sep
lemma toSym_symOf (a : FTSym) : toSym (symOf a) = a := by cases a <;> rfl
lemma symOf_lt (a : FTSym) : symOf a < 3 := by cases a <;> decide
def bitsOf : FTSym → List Bool
  | .one => [true, true]
  | .zero => [true, false]
  | .sep => [false]
def encS (s : List ℕ) : List Bool := s.flatMap (fun k => bitsOf (toSym k))
def decStep (st : Bool × List ℕ) (b : Bool) : Bool × List ℕ :=
  if st.1 then (false, (if b then 1 else 0) :: st.2) else if b then (true, st.2) else (false, 2 :: st.2)
def dec (x : List Bool) : List ℕ := (x.foldl decStep (false, [])).2.reverse
lemma dec_encS_aux (s acc : List ℕ) (hs : ∀ k ∈ s, k < 3) :
    (encS s).foldl decStep (false, acc) = (false, s.reverse ++ acc) := by
  induction s generalizing acc with
  | nil => rfl
  | cons a s ih =>
    have ha : a < 3 := hs a (by simp)
    have h' : ∀ k ∈ s, k < 3 := fun k hk => hs k (by simp [hk])
    simp only [encS, List.flatMap_cons, List.foldl_append] at ih ⊢
    have : (bitsOf (toSym a)).foldl decStep (false, acc) = (false, a :: acc) := by
      interval_cases a <;> simp [toSym, bitsOf, decStep]
    rw [this, ih _ h']
    simp
lemma dec_encS (s : List ℕ) (hs : ∀ k ∈ s, k < 3) : dec (encS s) = s := by
  simp [dec, dec_encS_aux s [] hs]
lemma encS_map (w : List FTSym) : encS (w.map symOf) = w.flatMap bitsOf := by
  simp [encS, List.flatMap_map, toSym_symOf]
lemma encS_eq (s : List ℕ) : encS s = (s.map toSym).flatMap bitsOf := by
  simp [encS, List.flatMap_map]
def hd (s : List ℕ) : ℕ := s.idxOf 2
def tl (s : List ℕ) : List ℕ := s.drop (hd s + 1)
def skipT (m : ℕ) (T : List ℕ) : List ℕ := (tl T).drop (2 * m)
def getT (m : ℕ) (T : List ℕ) : ℕ × List ℕ × List ℕ :=
  (hd T, (tl T).take m, ((tl T).drop m).take m)
def cnt (m : ℕ) (T : List ℕ) : ℕ :=
  ((List.range (T.length + 1)).map (fun j => ((skipT m)^[j] T).isEmpty)).idxOf true
def tuplesOf (m : ℕ) (T : List ℕ) : List (ℕ × List ℕ × List ℕ) :=
  (List.range (cnt m T)).map (fun j => getT m ((skipT m)^[j] T))
abbrev D := ℕ × ℕ × List (ℕ × List ℕ × List ℕ)
def raw (s : List ℕ) : D := (hd s, hd (tl s), tuplesOf (hd (tl s)) (tl (tl s)))
def encT (t : ℕ × List ℕ × List ℕ) : List ℕ := List.replicate t.1 1 ++ 2 :: (t.2.1 ++ t.2.2)
def enc (d : D) : List ℕ :=
  List.replicate d.1 1 ++ 2 :: (List.replicate d.2.1 1 ++ 2 :: d.2.2.flatMap encT)
lemma hd_rep (n : ℕ) (r : List ℕ) : hd (List.replicate n 1 ++ 2 :: r) = n := by
  induction n with
  | zero => simp [hd]
  | succ n ih => simp [hd, List.replicate_succ, List.idxOf_cons] at ih ⊢; exact ih
lemma tl_rep (n : ℕ) (r : List ℕ) : tl (List.replicate n 1 ++ 2 :: r) = r := by
  rw [tl, hd_rep]
  have : List.replicate n 1 ++ 2 :: r = (List.replicate n 1 ++ [2]) ++ r := by simp
  rw [this, List.drop_left' (by simp)]
def GoodT (m : ℕ) (t : ℕ × List ℕ × List ℕ) : Prop :=
  t.2.1.length = m ∧ t.2.2.length = m ∧ (∀ k ∈ t.2.1, k ≠ 2) ∧ (∀ k ∈ t.2.2, k ≠ 2)
lemma skipT_encT (m : ℕ) (t : ℕ × List ℕ × List ℕ) (ht : GoodT m t) (r : List ℕ) :
    skipT m (encT t ++ r) = r := by
  obtain ⟨h1, h2, -, -⟩ := ht
  simp only [skipT, encT, List.append_assoc, List.cons_append, tl_rep]
  rw [← List.append_assoc, List.drop_left' (by simp [h1, h2]; ring)]
lemma getT_encT (m : ℕ) (t : ℕ × List ℕ × List ℕ) (ht : GoodT m t) (r : List ℕ) :
    getT m (encT t ++ r) = t := by
  obtain ⟨h1, h2, -, -⟩ := ht
  obtain ⟨i, B, B'⟩ := t
  simp only at h1 h2
  simp only [getT, encT, List.append_assoc, List.cons_append, hd_rep, tl_rep]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [List.take_append, h1]
  · simp only
    rw [List.drop_left' h1, List.take_left' h2]
lemma skipT_nil (m : ℕ) : skipT m [] = [] := by simp [skipT, tl]
lemma iter_skip (m : ℕ) (L : List (ℕ × List ℕ × List ℕ)) (hL : ∀ t ∈ L, GoodT m t) (j : ℕ) :
    (skipT m)^[j] (L.flatMap encT) = (L.drop j).flatMap encT := by
  induction j generalizing L with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases L with
    | nil =>
      simp only [List.flatMap_nil, skipT_nil, List.drop_nil]
      have : ∀ k, (skipT m)^[k] [] = [] := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply, skipT_nil, ihk]
      exact this j
    | cons t L =>
      rw [List.flatMap_cons, skipT_encT m t (hL t (by simp))]
      rw [ih L (fun t' ht' => hL t' (by simp [ht']))]
      simp
lemma encT_ne (t : ℕ × List ℕ × List ℕ) : encT t ≠ [] := by simp [encT]
lemma flatMap_encT_nil (L : List (ℕ × List ℕ × List ℕ)) : L.flatMap encT = [] ↔ L = [] := by
  constructor
  · intro h
    cases L with
    | nil => rfl
    | cons t L => simp [encT] at h
  · rintro rfl; rfl
lemma len_le_flat (L : List (ℕ × List ℕ × List ℕ)) : L.length ≤ (L.flatMap encT).length := by
  induction L with
  | nil => simp
  | cons t L ih => simp [encT]; omega
lemma idxOf_rep (k : ℕ) (rest : List Bool) : (List.replicate k false ++ true :: rest).idxOf true = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.idxOf_cons_ne _ (by decide), ih]
lemma idxOf_split (k N : ℕ) (hk : k ≤ N) (p : ℕ → Bool) (hp : ∀ j, p j = decide (k ≤ j)) :
    ((List.range (N + 1)).map p).idxOf true = k := by
  have hN : N + 1 = k + ((N - k) + 1) := by omega
  rw [hN, List.range_add, List.map_append]
  have h1 : (List.range k).map p = List.replicate k false := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    rw [hp]; simp at hj; simp; omega
  rw [h1, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.add_zero]
  rw [hp k]
  simp only [le_refl, decide_true]
  exact idxOf_rep k _
lemma cnt_flat (m : ℕ) (L : List (ℕ × List ℕ × List ℕ)) (hL : ∀ t ∈ L, GoodT m t) :
    cnt m (L.flatMap encT) = L.length := by
  unfold cnt
  apply idxOf_split _ _ (len_le_flat L)
  intro j
  rw [iter_skip m L hL j, Bool.eq_iff_iff, List.isEmpty_iff, flatMap_encT_nil, List.drop_eq_nil_iff]
  simp
lemma tuplesOf_flat (m : ℕ) (L : List (ℕ × List ℕ × List ℕ)) (hL : ∀ t ∈ L, GoodT m t) :
    tuplesOf m (L.flatMap encT) = L := by
  unfold tuplesOf
  rw [cnt_flat m L hL]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [iter_skip m L hL j]
  have hj : j < L.length := by simpa using h1
  rw [List.drop_eq_getElem_cons hj, List.flatMap_cons]
  exact getT_encT m _ (hL _ (List.getElem_mem hj)) _
lemma raw_enc (d : D) (hd' : ∀ t ∈ d.2.2, GoodT d.2.1 t) : raw (enc d) = d := by
  obtain ⟨n, m, L⟩ := d
  simp only at hd'
  simp only [raw, enc, hd_rep, tl_rep, tuplesOf_flat m L hd']
def bit (r : List ℕ) (p : ℕ) : Bool := decide (r.getD p 0 = 1)
def itvN (L R p : ℕ) : Bool := decide (L ≤ p) && decide (p ≤ R)
def isInt (m : ℕ) (r : List ℕ) : Bool :=
  (List.range (m + 1)).any fun L => (List.range (m + 1)).any fun R =>
    (List.range m).all fun p => bit r p == itvN L R p
def isAC (m : ℕ) (r : List ℕ) : Bool :=
  (List.range (m + 1)).any fun L => (List.range (m + 1)).any fun R =>
    (List.range m).all (fun p => !itvN L R p || bit r p) &&
    (List.range m).all (fun p => (List.range m).all fun q =>
      !(bit r p && !itvN L R p) || !(bit r q && !itvN L R q) || decide (p = q))
def setOf (m : ℕ) (r : List ℕ) : Finset (Fin m) := Finset.univ.filter fun p => bit r p.val = true
lemma mem_setOf (m : ℕ) (r : List ℕ) (p : Fin m) : p ∈ setOf m r ↔ bit r p.val = true := by
  simp [setOf]
lemma itv_mem (m : ℕ) (L R : ℕ) (p : Fin m) : p ∈ itv m L R ↔ itvN L R p.val = true := by
  simp [itv, itvN]
lemma itv_clip (m : ℕ) (L R : ℤ) : ∃ L' R' : ℕ, L' < m + 1 ∧ R' < m + 1 ∧ itv m L R = itv m L' R' := by
  by_cases hne : (itv m L R).Nonempty
  · obtain ⟨p, hp⟩ := hne
    simp only [itv, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨L.toNat, min R.toNat m, by omega, by omega, ?_⟩
    ext q
    simp only [itv, Finset.mem_filter, Finset.mem_univ, true_and]
    have := q.isLt
    omega
  · refine ⟨m, 0, by omega, by omega, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    ext q
    simp only [itv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, false_iff]
    have := q.isLt
    omega
lemma isInt_iff (m : ℕ) (r : List ℕ) : isInt m r = true ↔ IsIntervalBundle (setOf m r) := by
  constructor
  · intro h
    simp only [isInt, List.any_eq_true, List.all_eq_true, List.mem_range] at h
    obtain ⟨L, -, R, -, h⟩ := h
    refine ⟨L, R, ?_⟩
    ext p
    have hp := h p.val p.isLt
    rw [itv_mem, setOf, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    revert hp; cases bit r p.val <;> cases itvN L R p.val <;> simp
  · rintro ⟨L, R, hS⟩
    obtain ⟨L', R', hL, hR, he⟩ := itv_clip m L R
    rw [he] at hS
    simp only [isInt, List.any_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨L', hL, R', hR, fun p hp => ?_⟩
    have h1 := congrArg (fun S => (⟨p, hp⟩ : Fin m) ∈ S) hS
    simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and, itv_mem] at h1
    revert h1; cases bit r p <;> cases itvN L' R' p <;> simp
lemma isAC_iff (m : ℕ) (r : List ℕ) : isAC m r = true ↔ IsAlmostContiguousBundle (setOf m r) := by
  constructor
  · intro h
    simp only [isAC, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      List.all_eq_true] at h
    obtain ⟨L, -, R, -, h1, h2⟩ := h
    refine ⟨L, R, ?_, ?_⟩
    · intro p hp
      rw [itv_mem] at hp
      have := h1 p.val p.isLt
      simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [hp] using this
    · rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_sdiff, setOf, Finset.mem_filter, Finset.mem_univ, true_and, itv_mem] at ha hb
      have := h2 a.val a.isLt b.val b.isLt
      simp [ha.1, ha.2, hb.1, hb.2] at this
      exact Fin.ext this
  · rintro ⟨L, R, hsub, hcard⟩
    obtain ⟨L', R', hL, hR, he⟩ := itv_clip m L R
    rw [he] at hsub hcard
    simp only [isAC, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.and_eq_true]
    refine ⟨L', hL, R', hR, fun p hp => ?_, fun p hp q hq => ?_⟩
    · have h1 := @hsub ⟨p, hp⟩
      simp only [itv_mem, setOf, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      cases hi : itvN L' R' p <;> simp_all
    · rw [Finset.card_le_one] at hcard
      by_cases hp1 : bit r p = true ∧ itvN L' R' p = false
      · by_cases hq1 : bit r q = true ∧ itvN L' R' q = false
        · have hpm : (⟨p, hp⟩ : Fin m) ∈ setOf m r \ itv m L' R' := by
            rw [Finset.mem_sdiff, mem_setOf, itv_mem]; simp [hp1.1, hp1.2]
          have hqm : (⟨q, hq⟩ : Fin m) ∈ setOf m r \ itv m L' R' := by
            rw [Finset.mem_sdiff, mem_setOf, itv_mem]; simp [hq1.1, hq1.2]
          have := hcard _ hpm _ hqm
          simp at this; simp [this]
        · have : ¬ (bit r q = true ∧ itvN L' R' q = false) := hq1
          cases hbq : bit r q <;> cases hiq : itvN L' R' q <;> simp_all
      · cases hbp : bit r p <;> cases hip : itvN L' R' p <;> simp_all
def rowOf (m : ℕ) (S : Finset (Fin m)) : List ℕ := List.ofFn fun p : Fin m => if p ∈ S then 1 else 0
lemma setOf_rowOf (m : ℕ) (S : Finset (Fin m)) : setOf m (rowOf m S) = S := by
  ext p
  rw [mem_setOf, bit, rowOf, List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_ofFn]
  split_ifs <;> simp_all
def RowOK (m : ℕ) (r : List ℕ) : Prop := r.length = m ∧ ∀ k ∈ r, k < 2
lemma rowOK_rowOf (m : ℕ) (S : Finset (Fin m)) : RowOK m (rowOf m S) := by
  refine ⟨by simp [rowOf], fun k hk => ?_⟩
  simp only [rowOf, List.mem_ofFn] at hk
  obtain ⟨p, rfl⟩ := hk
  split_ifs <;> omega
lemma rowOf_setOf (m : ℕ) (r : List ℕ) (hr : RowOK m r) : rowOf m (setOf m r) = r := by
  apply List.ext_getElem (by simp [rowOf, hr.1])
  intro p h1 h2
  simp only [rowOf, List.getElem_ofFn, mem_setOf, bit]
  rw [List.getD_eq_getElem _ _ h2]
  have := hr.2 _ (List.getElem_mem h2)
  split_ifs with h <;> simp_all <;> omega
lemma row_eq_iff (m : ℕ) (r r' : List ℕ) (hr : RowOK m r) (hr' : RowOK m r') :
    r = r' ↔ setOf m r = setOf m r' := by
  constructor
  · rintro rfl; rfl
  · intro h
    rw [← rowOf_setOf m r hr, ← rowOf_setOf m r' hr', h]
end NPM
namespace NPM
open LearnFairAlloc
def tupD {n m : ℕ} (τ : BlTuple n m) : ℕ × List ℕ × List ℕ := (τ.1.val, rowOf m τ.2.1, rowOf m τ.2.2)
lemma map_unary (k : ℕ) : (unaryCode k).map symOf = List.replicate k 1 := by
  simp [unaryCode, List.map_replicate, symOf]
lemma map_charCode (m : ℕ) (B : Finset (Fin m)) : (charCode m B).map symOf = rowOf m B := by
  simp only [charCode, rowOf, List.map_ofFn]
  congr 1
  funext p
  simp only [Function.comp]
  split_ifs <;> rfl
lemma map_tupleCode {n m : ℕ} (τ : BlTuple n m) : (tupleCode τ).map symOf = encT (tupD τ) := by
  simp [tupleCode, encT, tupD, map_unary, map_charCode, symOf]
lemma map_fteCode (n m : ℕ) (bl : List (BlTuple n m)) :
    (fteCode n m bl).map symOf = enc (n, m, bl.map tupD) := by
  simp only [fteCode, enc, List.map_append, map_unary, List.map_flatMap, List.flatMap_map]
  simp [symOf, map_tupleCode]
lemma goodT_tupD {n m : ℕ} (τ : BlTuple n m) : GoodT m (tupD τ) := by
  have h1 := rowOK_rowOf m τ.2.1
  have h2 := rowOK_rowOf m τ.2.2
  refine ⟨h1.1, h2.1, fun k hk => ?_, fun k hk => ?_⟩
  · have := h1.2 k hk; omega
  · have := h2.2 k hk; omega
lemma bit_rowOf (m : ℕ) (S : Finset (Fin m)) (p : ℕ) (hp : p < m) :
    bit (rowOf m S) p = decide ((⟨p, hp⟩ : Fin m) ∈ S) := by
  have := mem_setOf m (rowOf m S) ⟨p, hp⟩
  rw [setOf_rowOf] at this
  by_cases h : (⟨p, hp⟩ : Fin m) ∈ S
  · simp [h] at this ⊢; exact this
  · simp [h] at this ⊢; exact this
def tupOK (flag : Bool) (n m : ℕ) (t : ℕ × List ℕ × List ℕ) : Bool :=
  decide (t.1 < n) && decide (t.2.1.length = m) && decide (t.2.2.length = m) &&
  t.2.1.all (fun k => decide (k < 2)) && t.2.2.all (fun k => decide (k < 2)) &&
  (List.range m).all (fun p => !(bit t.2.1 p && bit t.2.2 p)) &&
  (!flag || (isInt m t.2.1 && isInt m t.2.2))
def validD (flag : Bool) (d : D) : Bool := d.2.2.all (tupOK flag d.1 d.2.1)
def rowsOf (n m : ℕ) (y : List ℕ) : List (List ℕ) := (List.range n).map fun i => (y.drop (i * m)).take m
def allocOK (n m : ℕ) (rs : List (List ℕ)) : Bool :=
  (List.range m).all fun p => (List.range n).any (fun i => bit (rs.getD i []) p) &&
    (List.range n).all (fun i => (List.range n).all fun j =>
      !(bit (rs.getD i []) p && bit (rs.getD j []) p) || decide (i = j))
def shapeOK (flag : Bool) (m : ℕ) (rs : List (List ℕ)) : Bool :=
  rs.all fun r => if flag then isInt m r else isAC m r
def consOK (n : ℕ) (rs : List (List ℕ)) (L : List (ℕ × List ℕ × List ℕ)) : Bool :=
  L.all fun t => !(decide (rs.getD t.1 [] = t.2.1)) ||
    (List.range n).all (fun j => decide (j = t.1) || !(decide (rs.getD j [] = t.2.2)))
def certOK (flag : Bool) (d : D) (y : List ℕ) : Bool :=
  decide (y.length = d.1 * d.2.1) && allocOK d.1 d.2.1 (rowsOf d.1 d.2.1 y) &&
    shapeOK flag d.2.1 (rowsOf d.1 d.2.1 y) && consOK d.1 (rowsOf d.1 d.2.1 y) d.2.2
def b2n (b : Bool) : ℕ := if b then 1 else 0
def check (flag : Bool) (p : List Bool × List Bool) : Bool :=
  decide (p.1 = encS (dec p.1)) && decide (dec p.1 = enc (raw (dec p.1))) &&
    validD flag (raw (dec p.1)) && certOK flag (raw (dec p.1)) (p.2.map b2n)
def Shape (flag : Bool) {n m : ℕ} (A : Fin n → Finset (Fin m)) : Prop :=
  if flag then IsContiguous A else IsAlmostContiguous A
def Rel (flag : Bool) (w : List FTSym) (y : List Bool) : Prop :=
  ∃ (n m : ℕ) (bl : List (BlTuple n m)) (A : Fin n → Finset (Fin m)),
    w = fteCode n m bl ∧ (∀ τ ∈ bl, Disjoint τ.2.1 τ.2.2) ∧
    (flag = true → ∀ τ ∈ bl, IsIntervalBundle τ.2.1 ∧ IsIntervalBundle τ.2.2) ∧
    y.length = n * m ∧ (∀ (i : Fin n) (p : Fin m), y.getD (i.val * m + p.val) false = decide (p ∈ A i)) ∧
    IsAllocation A ∧ Shape flag A ∧ ConsistentWith A {τ | τ ∈ bl}
lemma rows_getD (n m : ℕ) (y : List ℕ) (i : ℕ) (hi : i < n) :
    (rowsOf n m y).getD i [] = (y.drop (i * m)).take m := by
  simp [rowsOf, List.getD_eq_getElem?_getD, hi]
lemma rows_bit (n m : ℕ) (y : List Bool) (i p : ℕ) (hi : i < n) (hp : p < m) :
    bit ((rowsOf n m (y.map b2n)).getD i []) p = y.getD (i * m + p) false := by
  rw [rows_getD n m _ i hi]
  simp only [bit, List.getD_eq_getElem?_getD, List.getElem?_take, hp, if_true, List.getElem?_drop,
    List.getElem?_map]
  cases h : y[i * m + p]? with
  | none => simp
  | some b => cases b <;> simp [b2n]
lemma rows_ok (n m : ℕ) (y : List Bool) (hy : y.length = n * m) (i : ℕ) (hi : i < n) :
    RowOK m ((rowsOf n m (y.map b2n)).getD i []) := by
  rw [rows_getD n m _ i hi]
  refine ⟨?_, fun k hk => ?_⟩
  · simp only [List.length_take, List.length_drop, List.length_map, hy]
    have h2 : (i + 1) * m ≤ n * m := Nat.mul_le_mul_right _ (by omega)
    have h3 : i * m + m ≤ n * m := by nlinarith
    omega
  · have hk' := List.mem_of_mem_take hk
    have hk'' := List.mem_of_mem_drop hk'
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hk''
    cases b <;> simp [b2n]
def cert {n m : ℕ} (A : Fin n → Finset (Fin m)) : List Bool :=
  List.ofFn fun k : Fin (n * m) =>
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at k; exact k.elim0)
    decide ((⟨k.val % m, Nat.mod_lt _ hm⟩ : Fin m) ∈
      A ⟨k.val / m, Nat.div_lt_of_lt_mul (by have := k.isLt; linarith [Nat.mul_comm n m])⟩)
lemma cert_length {n m : ℕ} (A : Fin n → Finset (Fin m)) : (cert A).length = n * m := by
  simp [cert]
lemma cert_getD {n m : ℕ} (A : Fin n → Finset (Fin m)) (i : Fin n) (p : Fin m) :
    (cert A).getD (i.val * m + p.val) false = decide (p ∈ A i) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact p.elim0)
  have hlt : i.val * m + p.val < n * m := by
    have := i.isLt; have := p.isLt
    calc i.val * m + p.val < i.val * m + m := by omega
      _ = (i.val + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right _ (by omega)
  rw [List.getD_eq_getElem _ _ (by rw [cert_length]; exact hlt)]
  simp only [cert, List.getElem_ofFn]
  have h1 : (i.val * m + p.val) / m = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt p.isLt, Nat.zero_add]
  have h2 : (i.val * m + p.val) % m = p.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]
  have e1 : (⟨(i.val * m + p.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = p := Fin.ext h2
  simp only [e1, show ((⟨(i.val * m + p.val) / m, by omega⟩ : Fin n)) = i from Fin.ext h1]
lemma disj_iff (m : ℕ) (S T : Finset (Fin m)) :
    (List.range m).all (fun p => !(bit (rowOf m S) p && bit (rowOf m T) p)) = true ↔ Disjoint S T := by
  rw [List.all_eq_true, Finset.disjoint_left]
  constructor
  · intro h p hpS hpT
    have := h p.val (List.mem_range.mpr p.isLt)
    rw [bit_rowOf m S p.val p.isLt, bit_rowOf m T p.val p.isLt] at this
    simp [hpS, hpT] at this
  · intro h p hp
    have hp' := List.mem_range.mp hp
    rw [bit_rowOf m S p hp', bit_rowOf m T p hp']
    by_cases hs : (⟨p, hp'⟩ : Fin m) ∈ S
    · simp [hs, h hs]
    · simp [hs]
lemma int_iff (m : ℕ) (S : Finset (Fin m)) : isInt m (rowOf m S) = true ↔ IsIntervalBundle S := by
  rw [isInt_iff, setOf_rowOf]
lemma tupOK_tupD (flag : Bool) {n m : ℕ} (τ : BlTuple n m) :
    tupOK flag n m (tupD τ) = true ↔
      Disjoint τ.2.1 τ.2.2 ∧ (flag = true → IsIntervalBundle τ.2.1 ∧ IsIntervalBundle τ.2.2) := by
  have h1 := rowOK_rowOf m τ.2.1
  have h2 := rowOK_rowOf m τ.2.2
  have a1 : (rowOf m τ.2.1).all (fun k => decide (k < 2)) = true :=
    List.all_eq_true.mpr (fun k hk => decide_eq_true (h1.2 k hk))
  have a2 : (rowOf m τ.2.2).all (fun k => decide (k < 2)) = true :=
    List.all_eq_true.mpr (fun k hk => decide_eq_true (h2.2 k hk))
  unfold tupOK tupD
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [disj_iff, Bool.or_eq_true, Bool.and_eq_true, int_iff, int_iff]
  have b1 : ∀ x ∈ rowOf m τ.2.1, x ≤ 1 := fun x hx => by have := h1.2 x hx; omega
  have b2 : ∀ x ∈ rowOf m τ.2.2, x ≤ 1 := fun x hx => by have := h2.2 x hx; omega
  cases flag <;> simp [τ.1.isLt, h1.1, h2.1] <;> intros <;> exact ⟨b1, b2⟩
lemma lift (flag : Bool) (n m : ℕ) (L : List (ℕ × List ℕ × List ℕ))
    (hL : ∀ t ∈ L, tupOK flag n m t = true) : ∃ bl : List (BlTuple n m), bl.map tupD = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons t L ih =>
    obtain ⟨bl, hbl⟩ := ih (fun t' ht' => hL t' (List.mem_cons_of_mem _ ht'))
    have ht := hL t (by simp)
    simp only [tupOK, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, -⟩ := ht
    refine ⟨(⟨t.1, h1⟩, setOf m t.2.1, setOf m t.2.2) :: bl, ?_⟩
    simp only [List.map_cons, hbl, tupD]
    rw [rowOf_setOf m _ ⟨h2, fun k hk => by simpa using List.all_eq_true.mp h4 k hk⟩,
      rowOf_setOf m _ ⟨h3, fun k hk => by simpa using List.all_eq_true.mp h5 k hk⟩]
def Aof (n m : ℕ) (y : List Bool) (i : Fin n) : Finset (Fin m) :=
  setOf m ((rowsOf n m (y.map b2n)).getD i.val [])
lemma mem_Aof (n m : ℕ) (y : List Bool) (i : Fin n) (p : Fin m) :
    p ∈ Aof n m y i ↔ y.getD (i.val * m + p.val) false = true := by
  unfold Aof
  rw [mem_setOf, rows_bit n m y i.val p.val i.isLt p.isLt]
lemma Aof_eq (n m : ℕ) (y : List Bool) (A : Fin n → Finset (Fin m))
    (h : ∀ (i : Fin n) (p : Fin m), y.getD (i.val * m + p.val) false = decide (p ∈ A i)) :
    A = Aof n m y := by
  funext i
  ext p
  rw [mem_Aof, h i p, decide_eq_true_eq]
lemma allocOK_iff (n m : ℕ) (rs : List (List ℕ)) :
    allocOK n m rs = true ↔ ∀ p < m, (∃ i < n, bit (rs.getD i []) p = true) ∧
      ∀ i < n, ∀ j < n, bit (rs.getD i []) p = true → bit (rs.getD j []) p = true → i = j := by
  unfold allocOK
  rw [List.all_eq_true]
  apply forall_congr'
  intro p
  rw [List.mem_range, Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
  apply imp_congr_right
  intro _
  apply and_congr
  · simp only [List.mem_range]
  · apply forall_congr'
    intro i
    rw [List.mem_range, List.all_eq_true]
    apply imp_congr_right
    intro _
    apply forall_congr'
    intro j
    rw [List.mem_range]
    apply imp_congr_right
    intro _
    cases bit (rs.getD i []) p <;> cases bit (rs.getD j []) p <;> simp
lemma alloc_iff (n m : ℕ) (y : List Bool) :
    allocOK n m (rowsOf n m (y.map b2n)) = true ↔ IsAllocation (Aof n m y) := by
  rw [allocOK_iff]
  have hb : ∀ (i : Fin n) (p : Fin m),
      bit ((rowsOf n m (y.map b2n)).getD i.val []) p.val = true ↔ p ∈ Aof n m y i :=
    fun i p => (mem_setOf _ _ _).symm
  constructor
  · intro h
    refine ⟨fun i j hij => Finset.disjoint_left.mpr fun p h1 h2 => hij (Fin.ext
      ((h p.val p.isLt).2 i.val i.isLt j.val j.isLt ((hb i p).mpr h1) ((hb j p).mpr h2))), fun p => ?_⟩
    obtain ⟨i, hi, hbi⟩ := (h p.val p.isLt).1
    exact ⟨⟨i, hi⟩, (hb ⟨i, hi⟩ p).mp hbi⟩
  · rintro ⟨hd, hc⟩ p hp
    refine ⟨?_, fun i hi j hj h1 h2 => ?_⟩
    · obtain ⟨i, hi⟩ := hc ⟨p, hp⟩
      exact ⟨i.val, i.isLt, (hb i ⟨p, hp⟩).mpr hi⟩
    · by_contra hij
      exact Finset.disjoint_left.mp (hd ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e)))
        ((hb ⟨i, hi⟩ ⟨p, hp⟩).mp h1) ((hb ⟨j, hj⟩ ⟨p, hp⟩).mp h2)
lemma all_rows (n m : ℕ) (z : List ℕ) (P : List ℕ → Prop) :
    (∀ r ∈ rowsOf n m z, P r) ↔ ∀ i : Fin n, P ((rowsOf n m z).getD i.val []) := by
  constructor
  · intro h i
    rw [rows_getD n m z i.val i.isLt]
    exact h _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have := h ⟨i, List.mem_range.mp hi⟩
    rwa [rows_getD n m z i (List.mem_range.mp hi)] at this
lemma shape_iff (flag : Bool) (n m : ℕ) (y : List Bool) :
    shapeOK flag m (rowsOf n m (y.map b2n)) = true ↔ Shape flag (Aof n m y) := by
  unfold shapeOK
  rw [List.all_eq_true, all_rows n m _ (fun r => (if flag then isInt m r else isAC m r) = true)]
  cases flag
  · simp only [Shape, IsAlmostContiguous, Bool.false_eq_true, ↓reduceIte]
    exact forall_congr' fun i => isAC_iff m _
  · simp only [Shape, IsContiguous, ↓reduceIte]
    exact forall_congr' fun i => isInt_iff m _
lemma cons_iff (n m : ℕ) (y : List Bool) (hy : y.length = n * m) (bl : List (BlTuple n m)) :
    consOK n (rowsOf n m (y.map b2n)) (bl.map tupD) = true ↔ ConsistentWith (Aof n m y) {τ | τ ∈ bl} := by
  have heq : ∀ (i : Fin n) (S : Finset (Fin m)),
      (rowsOf n m (y.map b2n)).getD i.val [] = rowOf m S ↔ Aof n m y i = S := by
    intro i S
    rw [row_eq_iff m _ _ (rows_ok n m y hy i.val i.isLt) (rowOK_rowOf m S), setOf_rowOf]
    rfl
  unfold consOK ConsistentWith
  rw [List.all_map, List.all_eq_true]
  apply forall_congr'
  intro τ
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  apply imp_congr_right
  intro _
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true]
  apply or_congr (not_congr (heq τ.1 τ.2.1))
  constructor
  · intro h j hj
    have := h j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h1 | h1
    · exact absurd (Fin.ext h1) hj
    · exact fun e => h1 ((heq j τ.2.2).mpr e)
  · intro h j hjr
    have hjn := List.mem_range.mp hjr
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases hj : j = τ.1.val
    · exact Or.inl hj
    · exact Or.inr fun e => h ⟨j, hjn⟩ (fun e' => hj (congrArg Fin.val e')) ((heq ⟨j, hjn⟩ τ.2.2).mp e)
lemma cert_iff (flag : Bool) (n m : ℕ) (bl : List (BlTuple n m)) (y : List Bool) :
    certOK flag (n, m, bl.map tupD) (y.map b2n) = true ↔
      y.length = n * m ∧ IsAllocation (Aof n m y) ∧ Shape flag (Aof n m y) ∧
        ConsistentWith (Aof n m y) {τ | τ ∈ bl} := by
  unfold certOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map]
  constructor
  · rintro ⟨⟨⟨hy, ha⟩, hs⟩, hc⟩
    exact ⟨hy, (alloc_iff n m y).mp ha, (shape_iff flag n m y).mp hs, (cons_iff n m y hy bl).mp hc⟩
  · rintro ⟨hy, ha, hs, hc⟩
    exact ⟨⟨⟨hy, (alloc_iff n m y).mpr ha⟩, (shape_iff flag n m y).mpr hs⟩, (cons_iff n m y hy bl).mpr hc⟩
lemma map_symOf_lt (w : List FTSym) : ∀ k ∈ w.map symOf, k < 3 := by
  intro k hk
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hk
  exact symOf_lt a
theorem check_of_rel (flag : Bool) (w : List FTSym) (y : List Bool) (h : Rel flag w y) :
    check flag (w.flatMap bitsOf, y) = true := by
  obtain ⟨n, m, bl, A, rfl, hdisj, hint, hy, hA, halloc, hshape, hcons⟩ := h
  have hA' := Aof_eq n m y A hA
  subst hA'
  have hs : dec ((fteCode n m bl).flatMap bitsOf) = enc (n, m, bl.map tupD) := by
    rw [← encS_map, dec_encS _ (map_symOf_lt _), map_fteCode]
  have hr : raw (enc (n, m, bl.map tupD)) = (n, m, bl.map tupD) := raw_enc _ (fun t ht => by
    obtain ⟨τ, -, rfl⟩ := List.mem_map.mp ht
    exact goodT_tupD τ)
  simp only [check]
  rw [hs, hr]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, (cert_iff flag n m bl y).mpr ⟨hy, halloc, hshape, hcons⟩⟩
  · rw [← map_fteCode, encS_map]
  · first | rfl | trivial
  · unfold validD
    rw [List.all_eq_true]
    intro t ht
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp ht
    exact (tupOK_tupD flag τ).mpr ⟨hdisj τ hτ, fun hf => hint hf τ hτ⟩
theorem rel_of_check (flag : Bool) (x y : List Bool) (h : check flag (x, y) = true) :
    ∃ w : List FTSym, x = w.flatMap bitsOf ∧ Rel flag w y := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  generalize raw (dec x) = d at h2 h3 h4
  obtain ⟨n, m, L⟩ := d
  unfold validD at h3
  obtain ⟨bl, rfl⟩ := lift flag n m L (fun t ht => List.all_eq_true.mp h3 t ht)
  have hw : dec x = (fteCode n m bl).map symOf := by rw [h2, map_fteCode]
  obtain ⟨hy, ha, hs, hc⟩ := (cert_iff flag n m bl y).mp h4
  have hok : ∀ τ ∈ bl, tupOK flag n m (tupD τ) = true :=
    fun τ hτ => List.all_eq_true.mp h3 _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
  refine ⟨fteCode n m bl, by rw [h1, hw, encS_map], n, m, bl, Aof n m y, rfl,
    fun τ hτ => ((tupOK_tupD flag τ).mp (hok τ hτ)).1,
    fun hf τ hτ => ((tupOK_tupD flag τ).mp (hok τ hτ)).2 hf, hy, fun i p => ?_, ha, hs, hc⟩
  rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_Aof]
theorem check_spec (flag : Bool) (x y : List Bool) :
    check flag (x, y) = true ↔ ∃ w : List FTSym, x = w.flatMap bitsOf ∧ Rel flag w y := by
  constructor
  · exact rel_of_check flag x y
  · rintro ⟨w, rfl, h⟩
    exact check_of_rel flag w y h
def Inst (flag : Bool) (w : List FTSym) : Prop :=
  ∃ (n m : ℕ) (bl : List (BlTuple n m)), w = fteCode n m bl ∧ (∀ τ ∈ bl, Disjoint τ.2.1 τ.2.2) ∧
    (flag = true → ∀ τ ∈ bl, IsIntervalBundle τ.2.1 ∧ IsIntervalBundle τ.2.2) ∧
    ∃ A : Fin n → Finset (Fin m), IsAllocation A ∧ Shape flag A ∧ ConsistentWith A {τ | τ ∈ bl}
lemma code_len (n m : ℕ) (bl : List (BlTuple n m)) : n + m ≤ (fteCode n m bl).length := by
  simp [fteCode, unaryCode]
  omega
theorem inst_iff (flag : Bool) (w : List FTSym) :
    Inst flag w ↔ ∃ y : List Bool, y.length ≤ w.length ^ 2 ∧ Rel flag w y := by
  constructor
  · rintro ⟨n, m, bl, rfl, hd, hi, A, ha, hs, hc⟩
    refine ⟨cert A, ?_, n, m, bl, A, rfl, hd, hi, cert_length A, cert_getD A, ha, hs, hc⟩
    rw [cert_length]
    have h := code_len n m bl
    calc n * m ≤ (n + m) * (n + m) := by nlinarith
      _ ≤ (fteCode n m bl).length * (fteCode n m bl).length := Nat.mul_le_mul h h
      _ = (fteCode n m bl).length ^ 2 := by ring
  · rintro ⟨y, -, n, m, bl, A, rfl, hd, hi, -, -, ha, hs, hc⟩
    exact ⟨n, m, bl, rfl, hd, hi, A, ha, hs, hc⟩
theorem fte_iff (w : List FTSym) : w ∈ FTELang ↔ Inst false w := by
  constructor
  · rintro ⟨n, m, bl, h1, h2, A, h3, h4, h5⟩
    exact ⟨n, m, bl, h1, h2, fun h => absurd h (by decide), A, h3, by simpa [Shape] using h4, h5⟩
  · rintro ⟨n, m, bl, h1, h2, -, A, h3, h4, h5⟩
    exact ⟨n, m, bl, h1, h2, A, h3, by simpa [Shape] using h4, h5⟩
theorem fteI_iff (w : List FTSym) : w ∈ FTEIntervalLang ↔ Inst true w := by
  constructor
  · rintro ⟨n, m, bl, h1, h2, h2', A, h3, h4, h5⟩
    exact ⟨n, m, bl, h1, h2, fun _ => h2', A, h3, by simpa [Shape] using h4, h5⟩
  · rintro ⟨n, m, bl, h1, h2, h2', A, h3, h4, h5⟩
    exact ⟨n, m, bl, h1, h2, h2' rfl, A, h3, by simpa [Shape] using h4, h5⟩
end NPM
namespace NPM
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
theorem add' {α : Type} {e : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableTidilyInPolyTime l e encUnary) (hr : ComputableTidilyInPolyTime r e encUnary) :
    ComputableTidilyInPolyTime (fun a => l a + r a) e encUnary := unary_add.comp (hl.prod hr)
theorem mul' {α : Type} {e : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableTidilyInPolyTime l e encUnary) (hr : ComputableTidilyInPolyTime r e encUnary) :
    ComputableTidilyInPolyTime (fun a => l a * r a) e encUnary := unary_mul.comp (hl.prod hr)
theorem or' {α : Type} {e : α ↪ List Bool} {l r : α → Bool}
    (hl : ComputableTidilyInPolyTime l e encBool) (hr : ComputableTidilyInPolyTime r e encBool) :
    ComputableTidilyInPolyTime (fun a => l a || r a) e encBool := bool_or.comp (hl.prod hr)
theorem not' {α : Type} {e : α ↪ List Bool} {l : α → Bool}
    (hl : ComputableTidilyInPolyTime l e encBool) :
    ComputableTidilyInPolyTime (fun a => !l a) e encBool := bool_not.comp hl
lemma foldl_rev (l acc : List Bool) : l.foldl (fun acc b => b :: acc) acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih => simp [ih]
theorem toL : ComputableTidilyInPolyTime (fun l : List Bool => l) encBits (encList encBool) := by
  have h := foldl_of_bounded_growth (encA := encBool) (encL := encBits) (encB := encList encBool) (growth := 3)
    (list := fun l : List Bool => l) (init := fun _ => ([] : List Bool))
    (step := fun acc b => b :: acc) id' (const _) (cons' (snd _ _) (fst _ _)) (by
      intro st v
      simp [encList_cons, length_frame, encBool_apply])
  have h2 := (listReverse encBool).comp h
  have e : (fun l : List Bool => l) = (List.reverse ∘ fun l : List Bool => l.foldl (fun acc b => b :: acc) []) := by
    funext l
    simp [foldl_rev]
  rw [e]
  exact h2
theorem b2nL : ComputableTidilyInPolyTime (fun y : List Bool => y.map b2n) encBits (encList encUnary) :=
  (map (of_finite b2n)).comp toL
theorem decStepP : ComputableTidilyInPolyTime (fun p : (Bool × List ℕ) × Bool => decStep p.1 p.2)
    (encPair (encPair encBool (encList encUnary)) encBool) (encPair encBool (encList encUnary)) := by
  unfold decStep
  exact cond (fst _ _).fst'
    (prod (const false) (cons' (cond (snd _ _) (const 1) (const 0)) (fst _ _).snd'))
    (cond (snd _ _) (prod (const true) (fst _ _).snd') (prod (const false) (cons' (const 2) (fst _ _).snd')))
theorem decP : ComputableTidilyInPolyTime dec encBits (encList encUnary) := by
  have h := foldl_of_bounded_growth (encA := encBool) (encL := encBits) (encB := encPair encBool (encList encUnary))
    (growth := 5) (list := fun l : List Bool => l) (init := fun _ => (false, ([] : List ℕ)))
    (step := decStep) id' (const _) decStepP (by
      rintro ⟨c, acc⟩ b
      cases c <;> cases b <;> simp [decStep, encPair_apply, encList_cons, length_frame, encBool_apply,
        encUnary_apply] <;> omega)
  exact (listReverse encUnary).comp h.snd'
def symBits (k : ℕ) : List Bool := if k = 0 then [true, false] else if k = 1 then [true, true] else [false]
lemma symBits_eq (k : ℕ) : symBits k = bitsOf (toSym k) := by
  rcases k with _ | _ | k <;> rfl
theorem symBitsP : ComputableTidilyInPolyTime symBits encUnary (encList encBool) := by
  unfold symBits
  exact ite_decide (decide_eq' id' (const 0)) (const _)
    (ite_decide (decide_eq' id' (const 1)) (const _) (const _))
theorem encSP : ComputableTidilyInPolyTime encS (encList encUnary) (encList encBool) := by
  have h := flatMapWithInput (f := fun (_ : List ℕ) k => symBits k) (encB := encBool) id'
    (symBitsP.comp (snd _ _))
  have e : encS = fun s : List ℕ => s.flatMap (fun k => symBits k) := by
    funext s
    simp [encS, symBits_eq]
  rw [e]
  exact h
abbrev ns : List ℕ ↪ List Bool := encList encUnary
abbrev eT : ℕ × List ℕ × List ℕ ↪ List Bool := encPair encUnary (encPair ns ns)
abbrev eD : D ↪ List Bool := encPair encUnary (encPair encUnary (encList eT))
theorem hdP : ComputableTidilyInPolyTime hd ns encUnary := by
  unfold hd
  exact idxOfWithInput id' (const 2)
theorem tlP : ComputableTidilyInPolyTime tl ns ns := by
  unfold tl
  exact listDropWithInput id' (add' hdP (const 1))
theorem skipTP : ComputableTidilyInPolyTime (fun st : ℕ × List ℕ => skipT st.1 st.2)
    (encPair encUnary ns) ns := by
  unfold skipT
  exact listDropWithInput (tlP.comp (snd _ _)) (mul' (const 2) (fst _ _))
lemma skipT_len (m : ℕ) (T : List ℕ) : (ns (skipT m T)).length ≤ (ns T).length :=
  length_encList_sublist encUnary ((List.drop_sublist _ _).trans (List.drop_sublist _ _))
lemma iter_pair (j : ℕ) (st : ℕ × List ℕ) :
    (fun st : ℕ × List ℕ => (st.1, skipT st.1 st.2))^[j] st = (st.1, (skipT st.1)^[j] st.2) := by
  induction j generalizing st with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
theorem iterP : ComputableTidilyInPolyTime (fun q : (ℕ × List ℕ) × ℕ => (skipT q.1.1)^[q.2] q.1.2)
    (encPair (encPair encUnary ns) encUnary) ns := by
  have h := iterate_of_bounded_growth (encState := encPair encUnary ns)
    (count := fun q : (ℕ × List ℕ) × ℕ => q.2) (init := fun q => q.1)
    (step := fun st : ℕ × List ℕ => (st.1, skipT st.1 st.2)) (growth := 0)
    (snd _ _) (fst _ _) ((fst _ _).prod skipTP) (by
      rintro ⟨m, T⟩
      simp only [encPair_apply, List.length_append]
      have := skipT_len m T
      omega)
  have h2 := h.snd'
  have e : (fun q : (ℕ × List ℕ) × ℕ => (skipT q.1.1)^[q.2] q.1.2) =
      fun q => ((fun st : ℕ × List ℕ => (st.1, skipT st.1 st.2))^[q.2] q.1).2 := by
    funext q
    rw [iter_pair]
  rw [e]
  exact h2
theorem cntP : ComputableTidilyInPolyTime (fun p : ℕ × List ℕ => cnt p.1 p.2) (encPair encUnary ns)
    encUnary := by
  unfold cnt
  exact idxOfWithInput (encA := encBool)
    (mapWithInput (range.comp (add' ((length_list encUnary).comp (snd _ _)) (const 1)))
      ((listIsEmpty' encUnary).comp iterP)) (const true)
theorem getTP : ComputableTidilyInPolyTime (fun p : ℕ × List ℕ => getT p.1 p.2) (encPair encUnary ns)
    eT := by
  unfold getT
  exact prod (hdP.comp (snd _ _)) (prod (listTakeWithInput (tlP.comp (snd _ _)) (fst _ _))
    (listTakeWithInput (listDropWithInput (tlP.comp (snd _ _)) (fst _ _)) (fst _ _)))
theorem tuplesP : ComputableTidilyInPolyTime (fun p : ℕ × List ℕ => tuplesOf p.1 p.2)
    (encPair encUnary ns) (encList eT) := by
  unfold tuplesOf
  exact mapWithInput (range.comp cntP) (getTP.comp (prod (fst _ _).fst' iterP))
theorem rawP : ComputableTidilyInPolyTime raw ns eD := by
  unfold raw
  exact prod hdP (prod (hdP.comp tlP) (tuplesP.comp (prod (hdP.comp tlP) (tlP.comp tlP))))
theorem encTP : ComputableTidilyInPolyTime encT eT ns := by
  unfold encT
  exact listAppend' (replicate (fst _ _) (const 1))
    (cons' (const 2) (listAppend' (snd _ _).fst' (snd _ _).snd'))
theorem encP : ComputableTidilyInPolyTime enc eD ns := by
  unfold enc
  exact listAppend' (replicate (fst _ _) (const 1)) (cons' (const 2)
    (listAppend' (replicate (snd _ _).fst' (const 1))
      (cons' (const 2) (flatMapWithInput (snd _ _).snd' (encTP.comp (snd _ _))))))
abbrev nss : List (List ℕ) ↪ List Bool := encList ns
theorem bitP : ComputableTidilyInPolyTime (fun q : List ℕ × ℕ => bit q.1 q.2) (encPair ns encUnary)
    encBool := by
  unfold bit
  exact decide_eq' (listGetD (encA := encUnary) 0) (const 1)
theorem bitW {γ : Type} {e : γ ↪ List Bool} {r : γ → List ℕ} {p : γ → ℕ}
    (hr : ComputableTidilyInPolyTime r e ns) (hp : ComputableTidilyInPolyTime p e encUnary) :
    ComputableTidilyInPolyTime (fun x => bit (r x) (p x)) e encBool := bitP.comp (hr.prod hp)
theorem itvW {γ : Type} {e : γ ↪ List Bool} {L R p : γ → ℕ}
    (hL : ComputableTidilyInPolyTime L e encUnary) (hR : ComputableTidilyInPolyTime R e encUnary)
    (hp : ComputableTidilyInPolyTime p e encUnary) :
    ComputableTidilyInPolyTime (fun x => itvN (L x) (R x) (p x)) e encBool := by
  unfold itvN
  exact bool_and' (unary_le' hL hp) (unary_le' hp hR)
theorem rowW {γ : Type} {e : γ ↪ List Bool} {rs : γ → List (List ℕ)} {i : γ → ℕ}
    (hrs : ComputableTidilyInPolyTime rs e nss) (hi : ComputableTidilyInPolyTime i e encUnary) :
    ComputableTidilyInPolyTime (fun x => (rs x).getD (i x) []) e ns :=
  (listGetD (encA := ns) []).comp (hrs.prod hi)
theorem isIntP : ComputableTidilyInPolyTime (fun q : ℕ × List ℕ => isInt q.1 q.2) (encPair encUnary ns)
    encBool := by
  unfold isInt
  exact anyWithInput (range.comp (add' (fst _ _) (const 1)))
    (anyWithInput (range.comp (add' (fst _ _).fst' (const 1)))
      (allWithInput (range.comp (fst _ _).fst'.fst')
        (beq (bitW (fst _ _).fst'.fst'.snd' (snd _ _))
          (itvW (fst _ _).fst'.snd' (fst _ _).snd' (snd _ _)))))
theorem isACP : ComputableTidilyInPolyTime (fun q : ℕ × List ℕ => isAC q.1 q.2) (encPair encUnary ns)
    encBool := by
  unfold isAC
  exact anyWithInput (range.comp (add' (fst _ _) (const 1)))
    (anyWithInput (range.comp (add' (fst _ _).fst' (const 1)))
      (bool_and'
        (allWithInput (range.comp (fst _ _).fst'.fst')
          (or' (not' (itvW (fst _ _).fst'.snd' (fst _ _).snd' (snd _ _)))
            (bitW (fst _ _).fst'.fst'.snd' (snd _ _))))
        (allWithInput (range.comp (fst _ _).fst'.fst')
          (allWithInput (range.comp (fst _ _).fst'.fst'.fst')
            (or' (or'
              (not' (bool_and' (bitW (fst _ _).fst'.fst'.fst'.snd' (fst _ _).snd')
                (not' (itvW (fst _ _).fst'.fst'.snd' (fst _ _).fst'.snd' (fst _ _).snd'))))
              (not' (bool_and' (bitW (fst _ _).fst'.fst'.fst'.snd' (snd _ _))
                (not' (itvW (fst _ _).fst'.fst'.snd' (fst _ _).fst'.snd' (snd _ _))))))
              (decide_eq' (fst _ _).snd' (snd _ _)))))))
theorem rowsP : ComputableTidilyInPolyTime (fun q : (ℕ × ℕ) × List ℕ => rowsOf q.1.1 q.1.2 q.2)
    (encPair (encPair encUnary encUnary) ns) nss := by
  unfold rowsOf
  exact mapWithInput (range.comp (fst _ _).fst')
    (listTakeWithInput (listDropWithInput (fst _ _).snd' (mul' (snd _ _) (fst _ _).fst'.snd'))
      (fst _ _).fst'.snd')
theorem allocP : ComputableTidilyInPolyTime (fun q : (ℕ × ℕ) × List (List ℕ) => allocOK q.1.1 q.1.2 q.2)
    (encPair (encPair encUnary encUnary) nss) encBool := by
  unfold allocOK
  exact allWithInput (range.comp (fst _ _).snd')
    (bool_and'
      (anyWithInput (range.comp (fst _ _).fst'.fst')
        (bitW (rowW (fst _ _).fst'.snd' (snd _ _)) (fst _ _).snd'))
      (allWithInput (range.comp (fst _ _).fst'.fst')
        (allWithInput (range.comp (fst _ _).fst'.fst'.fst')
          (or' (not' (bool_and' (bitW (rowW (fst _ _).fst'.fst'.snd' (fst _ _).snd') (fst _ _).fst'.snd')
              (bitW (rowW (fst _ _).fst'.fst'.snd' (snd _ _)) (fst _ _).fst'.snd')))
            (decide_eq' (fst _ _).snd' (snd _ _))))))
theorem shapeP (flag : Bool) : ComputableTidilyInPolyTime
    (fun q : ℕ × List (List ℕ) => shapeOK flag q.1 q.2) (encPair encUnary nss) encBool := by
  unfold shapeOK
  exact allWithInput (snd _ _)
    (cond (condition := fun _ => flag) (const flag) (isIntP.comp (prod (fst _ _).fst' (snd _ _)))
      (isACP.comp (prod (fst _ _).fst' (snd _ _))))
theorem consP : ComputableTidilyInPolyTime
    (fun q : ℕ × List (List ℕ) × List (ℕ × List ℕ × List ℕ) => consOK q.1 q.2.1 q.2.2)
    (encPair encUnary (encPair nss (encList eT))) encBool := by
  unfold consOK
  exact allWithInput (snd _ _).snd'
    (or' (not' (decide_eq' (rowW (fst _ _).snd'.fst' (snd _ _).fst') (snd _ _).snd'.fst'))
      (allWithInput (range.comp (fst _ _).fst')
        (or' (decide_eq' (snd _ _) (fst _ _).snd'.fst')
          (not' (decide_eq' (rowW (fst _ _).fst'.snd'.fst' (snd _ _)) (fst _ _).snd'.snd'.snd')))))
theorem certP (flag : Bool) : ComputableTidilyInPolyTime (fun q : D × List ℕ => certOK flag q.1 q.2)
    (encPair eD ns) encBool := by
  have d1 := (fst eD ns).fst'
  have d21 := (fst eD ns).snd'.fst'
  have d22 := (fst eD ns).snd'.snd'
  have y := snd eD ns
  have rows := rowsP.comp (prod (prod d1 d21) y)
  unfold certOK
  exact bool_and' (bool_and' (bool_and' (decide_eq' ((length_list encUnary).comp y) (mul' d1 d21))
    (allocP.comp (prod (prod d1 d21) rows))) ((shapeP flag).comp (prod d21 rows)))
    (consP.comp (prod d1 (prod rows d22)))
theorem tupOKP (flag : Bool) : ComputableTidilyInPolyTime
    (fun q : ℕ × ℕ × (ℕ × List ℕ × List ℕ) => tupOK flag q.1 q.2.1 q.2.2)
    (encPair encUnary (encPair encUnary eT)) encBool := by
  have n := fst encUnary (encPair encUnary eT)
  have m := (snd encUnary (encPair encUnary eT)).fst'
  have t1 := (snd encUnary (encPair encUnary eT)).snd'.fst'
  have t21 := (snd encUnary (encPair encUnary eT)).snd'.snd'.fst'
  have t22 := (snd encUnary (encPair encUnary eT)).snd'.snd'.snd'
  unfold tupOK
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (unary_lt' t1 n) (decide_eq' ((length_list encUnary).comp t21) m))
    (decide_eq' ((length_list encUnary).comp t22) m))
    (allWithInput t21 (unary_lt' (snd _ _) (const 2))))
    (allWithInput t22 (unary_lt' (snd _ _) (const 2))))
    (allWithInput (range.comp m) (not' (bool_and' (bitW (t21.comp (fst _ _)) (snd _ _))
      (bitW (t22.comp (fst _ _)) (snd _ _))))))
    (or' (not' (const flag)) (bool_and' (isIntP.comp (prod m t21)) (isIntP.comp (prod m t22))))
theorem validP (flag : Bool) : ComputableTidilyInPolyTime (validD flag) eD encBool := by
  have hq := prod (fst eD eT).fst' (prod (fst eD eT).snd'.fst' (snd eD eT))
  have ht := (tupOKP flag).comp hq
  have hl := (snd encUnary (encPair encUnary (encList eT))).snd'
  have h := allWithInput (test := fun (d : D) (t : ℕ × List ℕ × List ℕ) => tupOK flag d.1 d.2.1 t) hl ht
  exact h
theorem checkP (flag : Bool) : ComputableTidilyInPolyTime (check flag) (encPair encBits encBits)
    encBool := by
  have x := fst encBits encBits
  have sP := decP.comp x
  have dP := rawP.comp sP
  unfold check
  exact bool_and' (bool_and' (bool_and' (decide_eq' (toL.comp x) (encSP.comp sP))
    (decide_eq' sP (encP.comp dP))) ((validP flag).comp dP))
    ((certP flag).comp (prod dP (b2nL.comp (snd _ _))))
theorem checkC (flag : Bool) : ComputableInPolyTime (check flag) (encPair encBits encBits) encBool :=
  (checkP flag).computableInPolyTime
end NPM
namespace NPM
open LearnFairAlloc
def code : Option (FTSym ⊕ Bool) → List (Option (Bool ⊕ Bool))
  | none => [none]
  | some (Sum.inl s) => (bitsOf s).map (some ∘ Sum.inl)
  | some (Sum.inr b) => [some (Sum.inr b)]
def undec : List (Option (Bool ⊕ Bool)) → List (Option (FTSym ⊕ Bool))
  | [] => []
  | none :: r => none :: undec r
  | some (Sum.inr b) :: r => some (Sum.inr b) :: undec r
  | some (Sum.inl false) :: r => some (Sum.inl FTSym.sep) :: undec r
  | some (Sum.inl true) :: some (Sum.inl true) :: r => some (Sum.inl FTSym.one) :: undec r
  | some (Sum.inl true) :: some (Sum.inl false) :: r => some (Sum.inl FTSym.zero) :: undec r
  | some (Sum.inl true) :: r => undec r
lemma undec_code (w : List (Option (FTSym ⊕ Bool))) : undec (w.flatMap code) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons]
    rcases a with _ | (s | b)
    · simp [code, undec, ih]
    · cases s <;> simp [code, bitsOf, undec, ih]
    · simp [code, undec, ih]
lemma code_inj {w w' : List (Option (FTSym ⊕ Bool))} (h : w.flatMap code = w'.flatMap code) : w = w' := by
  rw [← undec_code w, h, undec_code]
def δ (_ : Unit) (a : Option (FTSym ⊕ Bool)) : Unit × List (Option (Bool ⊕ Bool)) := ((), code a)
lemma mealy_eq (w : List (Option (FTSym ⊕ Bool))) :
    SetCoverThreshold.SetCover.SCT.mealy δ () w = w.flatMap code := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [SetCoverThreshold.SetCover.SCT.mealy, δ, ih, List.flatMap_cons]
lemma code_poly : CookPvsNP.PolyTimeComputable (fun s : List (Option (FTSym ⊕ Bool)) => s.flatMap code) := by
  have h := SetCoverThreshold.SetCover.SCT.mealy_polyTime δ ()
  have e : SetCoverThreshold.SetCover.SCT.mealy δ () = fun s => s.flatMap code := funext mealy_eq
  rw [e] at h
  exact h
lemma flat_w (w : List FTSym) :
    (w.map (some ∘ Sum.inl : FTSym → Option (FTSym ⊕ Bool))).flatMap code =
      (w.flatMap bitsOf).map (some ∘ Sum.inl : Bool → Option (Bool ⊕ Bool)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, List.flatMap_cons, ih, List.map_append]
    rfl
lemma flat_y (y : List Bool) :
    (y.map (some ∘ Sum.inr : Bool → Option (FTSym ⊕ Bool))).flatMap code =
      y.map (some ∘ Sum.inr : Bool → Option (Bool ⊕ Bool)) := by
  induction y with
  | nil => rfl
  | cons a y ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    rfl
lemma flat_word (w : List FTSym) (y : List Bool) :
    (w.map (some ∘ Sum.inl : FTSym → Option (FTSym ⊕ Bool)) ++ none :: y.map (some ∘ Sum.inr)).flatMap code =
      (w.flatMap bitsOf).map (some ∘ Sum.inl : Bool → Option (Bool ⊕ Bool)) ++
        none :: y.map (some ∘ Sum.inr : Bool → Option (Bool ⊕ Bool)) := by
  rw [List.flatMap_append, List.flatMap_cons, flat_w, flat_y]
  rfl
theorem reduce_iff (flag : Bool) (s : List (Option (FTSym ⊕ Bool))) :
    s ∈ CookPvsNP.checkLang (Rel flag) ↔
      s.flatMap code ∈ CookPvsNP.checkLang (fun x y : List Bool => check flag (x, y) = true) := by
  constructor
  · rintro ⟨w, y, h, rfl⟩
    exact ⟨w.flatMap bitsOf, y, check_of_rel flag w y h, flat_word w y⟩
  · rintro ⟨x, y, h, hs⟩
    obtain ⟨w, rfl, hr⟩ := rel_of_check flag x y h
    refine ⟨w, y, hr, code_inj ?_⟩
    rw [hs, flat_word]
theorem checkLang_P (flag : Bool) :
    CookPvsNP.checkLang (Rel flag) ∈ CookPvsNP.P (Option (FTSym ⊕ Bool)) :=
  CookPvsNP.mem_P_of_polyReducible _ _ ⟨fun s => s.flatMap code, code_poly, reduce_iff flag⟩
    (NetworkEquilibriumCLS.checkLang_mem_P_of_clib _ (check flag) (checkC flag) (fun _ _ => Iff.rfl))
theorem np_of (flag : Bool) (L : CookPvsNP.Lang FTSym) (hL : ∀ w, w ∈ L ↔ Inst flag w) :
    L ∈ CookPvsNP.NP FTSym :=
  ⟨Bool, inferInstance, inferInstance, Rel flag, 2, checkLang_P flag,
    fun w => (hL w).trans (inst_iff flag w)⟩
end NPM
open LearnFairAlloc in
theorem solution : FTEIntervalLang ∈ CookPvsNP.NP FTSym := NPM.np_of true _ NPM.fteI_iff

