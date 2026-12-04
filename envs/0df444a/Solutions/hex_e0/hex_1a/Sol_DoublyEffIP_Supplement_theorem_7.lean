-- Prove2me | solution 1 for DoublyEffIP.Supplement.theorem_7
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:47:43.514637+00:00
-- url     : https://prove2.me/submissions/329a88d6-4839-472f-91bb-6ed23422c903

import Mathlib
import Definitions.hex_21.hex_fb.Def_DoublyEffIP_Supplement_Circuit
import Definitions.hex_65.hex_66.Def_DoublyEffIP_Supplement_circuitDepth
import Definitions.hex_89.hex_01.Def_DoublyEffIP_Supplement_IsImpl
import Definitions.hex_dc.hex_8c.Def_DoublyEffIP_Supplement_implShape
import Definitions.hex_e5.hex_84.Def_DoublyEffIP_Supplement_WinCfg
import Definitions.hex_b2.hex_23.Def_DoublyEffIP_Supplement_winWidth
import Definitions.hex_90.hex_bc.Def_DoublyEffIP_Supplement_bitAugLang
import Definitions.hex_9c.hex_70.Def_DoublyEffIP_Supplement_ppBatch
import Definitions.hex_7c.hex_8f.Def_DoublyEffIP_Supplement_IsLogSpaceUniform
import Definitions.hex_1a.hex_f6.Def_DoublyEffIP_Supplement_OProtocol
import Definitions.hex_9a.hex_9f.Def_DoublyEffIP_Supplement_IsSoundLDPIP
import Definitions.hex_fc.hex_f1.Def_AvgCaseTI_FieldPres
import Definitions.hex_ba.hex_80.Def_TreeEdgeRankPC_Transducer
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7
open DoublyEffIP DoublyEffIP.Supplement
/-- The family of predicate circuits: with `r = n / w`, gate 0 is the constant 1, then `r` leaf
additions, then `r - 1` multiplications in queue order (a balanced tree), then `1 +` the root. -/
def circ (w n B : ℕ) : Circuit where
  gates := [Gate.const true]
    ++ (List.range (n / w)).map (fun i => Gate.add (i * w + 5) (B + (i * w + 5)))
    ++ (List.range (n / w - 1)).map (fun j => Gate.mul (n + B + 1 + 2 * j) (n + B + 2 + 2 * j))
    ++ [Gate.add (n + B + 1 + 2 * (n / w - 1)) (n + B)]
  outputs := [n + B + 2 * (n / w - 1) + 2]

end DoublyEffIP.D7
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartT
open DoublyEffIP DoublyEffIP.Supplement
/-! ## The machine -/
/-- A work cell: a left-end mark and four binary counters as parallel tracks. -/
abbrev Cell := Bool × (Fin 4 → Option Bool)

def dec (s : Option Cell) : Cell := s.getD (false, fun _ => none)

inductive Op where
  | out (b : Bool)
  | inc (k : Fin 4)
  | pr (k : Fin 4)
  deriving DecidableEq

inductive Blk where
  | nB | bB | initB | leafB | mulB | finalB
  deriving DecidableEq

instance : Fintype Blk :=
  Fintype.ofList [.nB, .bB, .initB, .leafB, .mulB, .finalB] (fun x => by cases x <;> simp)

inductive Mode where
  | leaf | skip | mul
  deriving DecidableEq

instance : Fintype Mode := Fintype.ofList [.leaf, .skip, .mul] (fun x => by cases x <;> simp)

inductive Ctl (w : ℕ) where
  | start
  | scanN
  | scanB
  | rew (second : Bool)
  | chunk (m : Mode) (k : Fin w)
  | halt
  deriving DecidableEq, Fintype

inductive Micro where
  | fetch
  | incC (k : Fin 4)
  | back
  | prS (k : Fin 4)
  | pa (k : Fin 4) (c z : Bool)
  | pb (k : Fin 4) (c z : Bool)
  | pc (k : Fin 4) (c z : Bool)
  | pe1
  | pe2
  deriving DecidableEq, Fintype

inductive St (w : ℕ) where
  | ctl (c : Ctl w)
  | exec (b : Blk) (i : Fin (2 * w + 60)) (m : Micro)
  deriving DecidableEq, Fintype

def dbl (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

def lit (l : List Bool) : List Op := l.map Op.out

def blk (w : ℕ) : Blk → List Op
  | .nB => [.inc 2, .inc 3]
  | .bB => [.inc 1, .inc 2, .inc 3]
  | .initB => List.replicate 5 (.inc 0) ++ List.replicate 5 (.inc 1) ++ [.inc 2] ++
      lit (true :: Encoding.frame (encGate (.const true)))
  | .leafB => [.out true] ++ lit (dbl (encBin 0)) ++ [.pr 0, .pr 1, .out false] ++
      List.replicate w (.inc 0) ++ List.replicate w (.inc 1)
  | .mulB => [.out true] ++ lit (dbl (encBin 1)) ++
      [.pr 2, .inc 2, .pr 2, .inc 2, .out false]
  | .finalB => [.out true] ++ lit (dbl (encBin 0)) ++
      [.pr 2, .pr 3, .out false, .out false, .inc 2, .out true, .pr 2, .out false, .out false]

lemma blk_length (w : ℕ) (b : Blk) : (blk w b).length < 2 * w + 60 := by
  cases b <;>
    simp [blk, lit, dbl, encBin, encGate, Encoding.frame, SqrtLogSpace.countWord,
      show Nat.bits 2 = [false, true] by decide, show Nat.bits 1 = [true] by decide] <;> omega

end DoublyEffIP.D7.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable {w : ℕ}
def first (hw : 0 < w) : Fin w := ⟨0, hw⟩

def i0 : Fin (2 * w + 60) := ⟨0, by omega⟩

def nxt (i : Fin (2 * w + 60)) : Fin (2 * w + 60) :=
  if h : i.val + 1 < 2 * w + 60 then ⟨i.val + 1, h⟩ else i

def ret (hw : 0 < w) : Blk → Ctl w
  | .nB => .scanN
  | .bB => .scanB
  | .initB => .rew false
  | .leafB => .chunk .leaf (first hw)
  | .mulB => .chunk .mul (first hw)
  | .finalB => .halt

def onFull (hw : 0 < w) : Mode → St w
  | .leaf => .exec .leafB i0 .fetch
  | .skip => .ctl (.chunk .mul (first hw))
  | .mul => .exec .mulB i0 .fetch

def onFail : Mode → St w
  | .leaf => .ctl (.rew true)
  | .skip => .exec .finalB i0 .fetch
  | .mul => .exec .finalB i0 .fetch

abbrev Res (w : ℕ) := St w × Option Cell × Dir × Dir × Option Bool

def delta (hw : 0 < w) : St w → InSym → Option Cell → Res w
  | .ctl .start, _, _ => (.ctl .scanN, some (true, fun _ => none), .stay, .right, none)
  | .ctl .scanN, a, s =>
    match a with
    | .bit true => (.exec .nB i0 .fetch, s, .stay, .right, none)
    | _ => (.ctl .scanB, s, .stay, .right, none)
  | .ctl .scanB, a, s =>
    match a with
    | .bit true => (.exec .bB i0 .fetch, s, .stay, .right, none)
    | _ => (.exec .initB i0 .fetch, s, .stay, .stay, none)
  | .ctl (.rew b), a, s =>
    match a with
    | .leftEnd => (.ctl (.chunk (if b then .skip else .leaf) (first hw)), s, .stay, .right, none)
    | _ => (.ctl (.rew b), s, .stay, .left, none)
  | .ctl (.chunk m k), a, s =>
    match a with
    | .bit true =>
      (if h : k.val + 1 < w then .ctl (.chunk m ⟨k.val + 1, h⟩) else onFull hw m,
        s, .stay, .right, none)
    | _ => (onFail m, s, .stay, .stay, none)
  | .ctl .halt, _, s => (.ctl .halt, s, .stay, .stay, none)
  | .exec b i .fetch, _, s =>
    match (blk w b)[i.val]? with
    | none => (.ctl (ret hw b), s, .stay, .stay, none)
    | some (.out c) => (.exec b (nxt i) .fetch, s, .stay, .stay, some c)
    | some (.inc k) => (.exec b i (.incC k), s, .stay, .stay, none)
    | some (.pr k) => (.exec b i (.prS k), s, .stay, .stay, none)
  | .exec b i (.incC k), _, s =>
    if (dec s).2 k = some true then
      (.exec b i (.incC k), some ((dec s).1, Function.update (dec s).2 k (some false)),
        .right, .stay, none)
    else
      (.exec b i .back, some ((dec s).1, Function.update (dec s).2 k (some true)),
        .stay, .stay, none)
  | .exec b i .back, _, s =>
    if (dec s).1 then (.exec b (nxt i) .fetch, s, .stay, .stay, none)
    else (.exec b i .back, s, .left, .stay, none)
  | .exec b i (.prS k), _, s =>
    match (dec s).2 k with
    | some c => (.exec b i (.pa k c false), s, .stay, .stay, some true)
    | none =>
      if (dec s).1 then (.exec b i (.pa k false true), s, .stay, .stay, some true)
      else (.exec b i .pe2, s, .stay, .stay, some true)
  | .exec b i (.pa k c z), _, s => (.exec b i (.pb k c z), s, .stay, .stay, some true)
  | .exec b i (.pb k c z), _, s => (.exec b i (.pc k c z), s, .stay, .stay, some true)
  | .exec b i (.pc k c z), _, s =>
    if z then (.exec b i .pe1, s, .stay, .stay, some c)
    else (.exec b i (.prS k), s, .right, .stay, some c)
  | .exec b i .pe1, _, s => (.exec b i .pe2, s, .stay, .stay, some true)
  | .exec b i .pe2, _, s => (.exec b i .back, s, .stay, .stay, some false)

def isHalt : St w → Bool
  | .ctl .halt => true
  | _ => false

abbrev T (hw : 0 < w) : Transducer where
  Q := St w
  Γ := Cell
  start := .ctl .start
  halting := isHalt
  δ := delta hw

end DoublyEffIP.D7.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable {w : ℕ}
variable (hw : 0 < w)
/-! ## Configurations and reachability -/
def C (q : St w) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o : List Bool) : (T hw).Cfg :=
  { state := q
    inPos := pos
    left := (List.range i).reverse.map f
    head := f i
    right := (List.range' (i + 1) (len - (i + 1))).map f
    out := o }

lemma C_space (q : St w) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o : List Bool)
    (h : i < len) : (C hw q pos f i len o).space = len := by
  change ((List.range i).reverse.map f).length + 1
    + ((List.range' (i + 1) (len - (i + 1))).map f).length = len
  rw [List.length_map, List.length_map, List.length_reverse, List.length_range, List.length_range']
  omega

lemma map_update_of_notMem (f : ℕ → Option Cell) (i : ℕ) (s : Option Cell) (l : List ℕ)
    (h : i ∉ l) : l.map (Function.update f i s) = l.map f := by
  apply List.map_congr_left
  intro a ha
  have : a ≠ i := fun e => h (e ▸ ha)
  simp [Function.update_of_ne this]

end DoublyEffIP.D7.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable {w : ℕ}
variable (hw : 0 < w)
variable (x : List Bool)
lemma step_stay (q q' : St w) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o : List Bool)
    (s' : Option Cell) (di : Dir) (op : Option Bool) (hq : isHalt q = false)
    (hd : delta hw q (Transducer.readInput x pos) (f i) = (q', s', .stay, di, op)) :
    (T hw).step x (C hw q pos f i len o)
      = C hw q' (Transducer.moveInput x pos di) (Function.update f i s') i len (o ++ op.toList) := by
  have h1 : (List.range i).reverse.map (Function.update f i s') = (List.range i).reverse.map f :=
    map_update_of_notMem _ _ _ _ (by simp)
  have h2 : (List.range' (i + 1) (len - (i + 1))).map (Function.update f i s')
      = (List.range' (i + 1) (len - (i + 1))).map f :=
    map_update_of_notMem _ _ _ _ (by simp [List.mem_range'_1])
  unfold Transducer.step C
  rw [h1, h2]
  simp only [T, hq, Bool.false_eq_true, if_false]
  rw [hd]
  simp [Transducer.moveWork]

lemma step_right (q q' : St w) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o : List Bool)
    (s' : Option Cell) (di : Dir) (op : Option Bool) (hq : isHalt q = false)
    (hi : i < len) (hf : ∀ j, len ≤ j → f j = none)
    (hd : delta hw q (Transducer.readInput x pos) (f i) = (q', s', .right, di, op)) :
    (T hw).step x (C hw q pos f i len o)
      = C hw q' (Transducer.moveInput x pos di) (Function.update f i s') (i + 1)
          (max len (i + 2)) (o ++ op.toList) := by
  have h1 : (List.range (i+1)).reverse.map (Function.update f i s')
      = s' :: (List.range i).reverse.map f := by
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, Function.update_self]
    rw [map_update_of_notMem _ _ _ _ (by simp)]
  have h2 : (List.range' (i + 1 + 1) (max len (i + 2) - (i + 1 + 1))).map (Function.update f i s')
      = (List.range' (i + 1 + 1) (max len (i + 2) - (i + 1 + 1))).map f :=
    map_update_of_notMem _ _ _ _ (by simp [List.mem_range'_1])
  have h3 : Function.update f i s' (i+1) = f (i+1) := Function.update_of_ne (by omega) _ _
  have h4 : ((List.range' (i + 1) (len - (i + 1))).map f).headD none = f (i+1) := by
    rcases Nat.lt_or_ge (i+1) len with h | h
    · obtain ⟨d, hd'⟩ : ∃ d, len - (i+1) = d + 1 := ⟨len - (i+2), by omega⟩
      simp [hd', List.range'_succ]
    · have : len - (i+1) = 0 := by omega
      simp [this, hf (i+1) h]
  have h5 : ((List.range' (i + 1) (len - (i + 1))).map f).tail
      = (List.range' (i + 1 + 1) (max len (i + 2) - (i + 1 + 1))).map f := by
    have : max len (i + 2) - (i + 1 + 1) = len - (i+1) - 1 := by omega
    rw [this]
    rcases Nat.eq_zero_or_pos (len - (i+1)) with h | h
    · simp [h]
    · obtain ⟨d, hd'⟩ : ∃ d, len - (i+1) = d + 1 := ⟨len - (i+1) - 1, by omega⟩
      simp [hd', List.range'_succ]
  unfold Transducer.step C
  rw [h1, h2, h3]
  simp only [T, hq, Bool.false_eq_true, if_false]
  rw [hd]
  simp only [Transducer.moveWork]
  rw [h4, h5]

lemma step_left (q q' : St w) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o : List Bool)
    (s' : Option Cell) (di : Dir) (op : Option Bool) (hq : isHalt q = false)
    (hi : i + 1 < len)
    (hd : delta hw q (Transducer.readInput x pos) (f (i+1)) = (q', s', .left, di, op)) :
    (T hw).step x (C hw q pos f (i+1) len o)
      = C hw q' (Transducer.moveInput x pos di) (Function.update f (i+1) s') i len
          (o ++ op.toList) := by
  have h1 : (List.range i).reverse.map (Function.update f (i+1) s')
      = (List.range i).reverse.map f :=
    map_update_of_notMem _ _ _ _ (by simp)
  have h2 : (List.range' (i + 1) (len - (i + 1))).map (Function.update f (i+1) s')
      = s' :: (List.range' (i + 1 + 1) (len - (i + 1 + 1))).map f := by
    have : len - (i+1) = (len - (i+1+1)) + 1 := by omega
    rw [this, List.range'_succ, List.map_cons, Function.update_self,
      map_update_of_notMem _ _ _ _ (by simp [List.mem_range'_1])]
  have h3 : Function.update f (i+1) s' i = f i := Function.update_of_ne (by omega) _ _
  have h4 : (List.range (i+1)).reverse.map f = f i :: (List.range i).reverse.map f := by
    rw [List.range_succ, List.reverse_append]; rfl
  unfold Transducer.step C
  rw [h1, h2, h3]
  simp only [T, hq, Bool.false_eq_true, if_false]
  rw [hd, h4]
  simp [Transducer.moveWork]

end DoublyEffIP.D7.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable {w : ℕ}
variable (hw : 0 < w)
variable (x : List Bool)
variable (s : ℕ)
def Reaches (c c' : (T hw).Cfg) : Prop :=
  ∃ t, ((T hw).step x)^[t] c = c' ∧ ∀ u ≤ t, (((T hw).step x)^[u] c).space ≤ s

lemma Reaches.refl {c : (T hw).Cfg} (h : c.space ≤ s) : Reaches hw x s c c :=
  ⟨0, rfl, fun u hu => by
    obtain rfl : u = 0 := by omega
    exact h⟩

lemma Reaches.trans {a b c : (T hw).Cfg} (h1 : Reaches hw x s a b) (h2 : Reaches hw x s b c) :
    Reaches hw x s a c := by
  obtain ⟨t1, e1, s1⟩ := h1
  obtain ⟨t2, e2, s2⟩ := h2
  refine ⟨t2 + t1, by rw [Function.iterate_add_apply, e1, e2], fun u hu => ?_⟩
  rcases le_or_gt u t1 with h | h
  · exact s1 u h
  · obtain ⟨d, rfl⟩ : ∃ d, u = d + t1 := ⟨u - t1, by omega⟩
    rw [Function.iterate_add_apply, e1]
    exact s2 d (by omega)

lemma Reaches.single {a b : (T hw).Cfg} (e : (T hw).step x a = b) (ha : a.space ≤ s)
    (hb : b.space ≤ s) : Reaches hw x s a b := by
  refine ⟨1, e, fun u hu => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hu with rfl | rfl
  · exact ha
  · simpa [e] using hb

lemma reach_stay (q q' : St w) (pos pos' : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o o' : List Bool)
    (s' : Option Cell) (di : Dir) (op : Option Bool) (hq : isHalt q = false)
    (hi : i < len) (hs : len ≤ s)
    (hd : delta hw q (Transducer.readInput x pos) (f i) = (q', s', .stay, di, op))
    (hp : Transducer.moveInput x pos di = pos') (ho : o ++ op.toList = o') :
    Reaches hw x s (C hw q pos f i len o) (C hw q' pos' (Function.update f i s') i len o') := by
  subst hp ho
  refine Reaches.single hw x s (step_stay hw x q q' pos f i len o s' di op hq hd) ?_ ?_
  · rw [C_space _ _ _ _ _ _ _ hi]; exact hs
  · rw [C_space _ _ _ _ _ _ _ hi]; exact hs

/-- A step that touches neither the work tape nor the input head. -/
lemma reach_pure (q q' : St w) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o o' : List Bool)
    (op : Option Bool) (hq : isHalt q = false) (hi : i < len) (hs : len ≤ s)
    (hd : delta hw q (Transducer.readInput x pos) (f i) = (q', f i, .stay, .stay, op))
    (ho : o ++ op.toList = o') :
    Reaches hw x s (C hw q pos f i len o) (C hw q' pos f i len o') := by
  have := reach_stay hw x s q q' pos pos f i len o o' (f i) .stay op hq hi hs hd rfl ho
  rwa [Function.update_eq_self] at this

lemma reach_right (q q' : St w) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o o' : List Bool)
    (s' : Option Cell) (op : Option Bool) (hq : isHalt q = false)
    (hi : i < len) (hs : len ≤ s) (hs' : i + 2 ≤ s) (hf : ∀ j, len ≤ j → f j = none)
    (hd : delta hw q (Transducer.readInput x pos) (f i) = (q', s', .right, .stay, op))
    (ho : o ++ op.toList = o') :
    Reaches hw x s (C hw q pos f i len o)
      (C hw q' pos (Function.update f i s') (i+1) (max len (i+2)) o') := by
  subst ho
  refine Reaches.single hw x s
    (step_right hw x q q' pos f i len o s' .stay op hq hi hf hd) ?_ ?_
  · rw [C_space _ _ _ _ _ _ _ hi]; exact hs
  · show (C hw q' pos _ (i+1) (max len (i+2)) _).space ≤ s
    rw [C_space _ _ _ _ _ _ _ (by omega)]; omega

lemma reach_left (q q' : St w) (pos : ℕ) (f : ℕ → Option Cell) (i len : ℕ) (o : List Bool)
    (hq : isHalt q = false) (hi : i + 1 < len) (hs : len ≤ s)
    (hd : delta hw q (Transducer.readInput x pos) (f (i+1)) = (q', f (i+1), .left, .stay, none)) :
    Reaches hw x s (C hw q pos f (i+1) len o) (C hw q' pos f i len o) := by
  have h := step_left hw x q q' pos f i len o (f (i+1)) .stay none hq hi hd
  rw [Function.update_eq_self] at h
  simp only [Option.toList_none, List.append_nil] at h
  refine Reaches.single hw x s h ?_ ?_
  · rw [C_space _ _ _ _ _ _ _ hi]; exact hs
  · show (C hw q' pos f i len o).space ≤ s
    rw [C_space _ _ _ _ _ _ _ (by omega)]; exact hs

/-! ## Counter increment and printing -/
/-- Return the work head to the left end. -/
lemma reach_back (b : Blk) (k : Fin (2 * w + 60)) (pos : ℕ) (f : ℕ → Option Cell)
    (len : ℕ) (o : List Bool) (hs : len ≤ s) (hm : ∀ j, (dec (f j)).1 = decide (j = 0)) :
    ∀ i, i < len → Reaches hw x s (C hw (.exec b k .back) pos f i len o)
      (C hw (.exec b (nxt k) .fetch) pos f 0 len o) := by
  intro i
  induction i with
  | zero =>
    intro hi
    exact reach_pure hw x s _ _ pos f 0 len o o none rfl hi hs (by simp [delta, hm]) (by simp)
  | succ i ih =>
    intro hi
    refine (reach_left hw x s _ (.exec b k .back) pos f i len o rfl hi hs ?_).trans hw x s
      (ih (by omega))
    simp [delta, hm]

def incL : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: incL t

lemma bits_succ (n : ℕ) : (n + 1).bits = incL n.bits := by
  induction n using Nat.binaryRec' with
  | zero => simp [incL]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases b
    · have : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
      rw [this, Nat.bits_append_bit _ _ (by simp)]
      rfl
    · have : Nat.bit true n + 1 = Nat.bit false (n+1) := by simp [Nat.bit_val]; omega
      rw [this, Nat.bits_append_bit _ _ (by simp), ih]
      rfl

/-- The effect of the carry loop. -/
lemma reach_carry (b : Blk) (ix : Fin (2 * w + 60)) (k : Fin 4) (pos : ℕ) (o : List Bool) :
    ∀ (l : List Bool) (i : ℕ) (f : ℕ → Option Cell) (len : ℕ),
      (∀ j, (dec (f (i + j))).2 k = l[j]?) → (∀ j, len ≤ j → f j = none) → i < len → len ≤ s →
      i + (incL l).length + 1 ≤ s →
      ∃ (f' : ℕ → Option Cell) (i' len' : ℕ),
        Reaches hw x s (C hw (.exec b ix (.incC k)) pos f i len o)
          (C hw (.exec b ix .back) pos f' i' len' o) ∧
        (∀ j, len' ≤ j → f' j = none) ∧ i' < len' ∧ len' ≤ s ∧
        (∀ j, j < i → f' j = f j) ∧
        (∀ j, (dec (f' j)).1 = (dec (f j)).1) ∧
        (∀ j k', k' ≠ k → (dec (f' j)).2 k' = (dec (f j)).2 k') ∧
        (∀ j, (dec (f' (i + j))).2 k = (incL l)[j]?) := by
  intro l
  induction l with
  | nil =>
    intro i f len hl hf hi hs _
    have h0 : (dec (f i)).2 k = none := by simpa using hl 0
    set c : Cell := ((dec (f i)).1, Function.update (dec (f i)).2 k (some true)) with hc
    refine ⟨Function.update f i (some c), i, len, ?_, ?_, hi, hs, ?_, ?_, ?_, ?_⟩
    · exact reach_stay hw x s _ _ pos pos f i len o o (some c) .stay none rfl hi hs
        (by simp [delta, h0, hc]) rfl (by simp)
    · intro j hj
      rw [Function.update_of_ne (by omega)]
      exact hf j hj
    · intro j hj
      rw [Function.update_of_ne (by omega)]
    · intro j
      by_cases h : j = i
      · subst h; simp [dec, hc]
      · rw [Function.update_of_ne h]
    · intro j k' hk
      by_cases h : j = i
      · subst h; simp [dec, hc, hk]
      · rw [Function.update_of_ne h]
    · intro j
      cases j with
      | zero => simp [dec, hc, incL]
      | succ j =>
        rw [Function.update_of_ne (by omega), hl]
        simp [incL]
  | cons a t ih =>
    intro i f len hl hf hi hs hsz
    have h0 : (dec (f i)).2 k = some a := by simpa using hl 0
    cases a with
    | false =>
      set c : Cell := ((dec (f i)).1, Function.update (dec (f i)).2 k (some true)) with hc
      refine ⟨Function.update f i (some c), i, len, ?_, ?_, hi, hs, ?_, ?_, ?_, ?_⟩
      · exact reach_stay hw x s _ _ pos pos f i len o o (some c) .stay none rfl hi hs
          (by simp [delta, h0, hc]) rfl (by simp)
      · intro j hj
        rw [Function.update_of_ne (by omega)]
        exact hf j hj
      · intro j hj
        rw [Function.update_of_ne (by omega)]
      · intro j
        by_cases h : j = i
        · subst h; simp [dec, hc]
        · rw [Function.update_of_ne h]
      · intro j k' hk
        by_cases h : j = i
        · subst h; simp [dec, hc, hk]
        · rw [Function.update_of_ne h]
      · intro j
        cases j with
        | zero => simp [dec, hc, incL]
        | succ j =>
          rw [Function.update_of_ne (by omega), hl]
          simp [incL]
    | true =>
      set c : Cell := ((dec (f i)).1, Function.update (dec (f i)).2 k (some false)) with hc
      have hlen : (incL (true :: t)).length = (incL t).length + 1 := by simp [incL]
      have hpos : 0 < (incL t).length := by
        cases t with
        | nil => simp [incL]
        | cons a t => cases a <;> simp [incL]
      have hstep := reach_right hw x s (.exec b ix (.incC k)) (.exec b ix (.incC k)) pos f i len o o
        (some c) none rfl hi hs (by omega) hf (by simp [delta, h0, hc]) (by simp)
      set g := Function.update f i (some c) with hg
      have hgl : ∀ j, (dec (g (i + 1 + j))).2 k = t[j]? := by
        intro j
        rw [hg, Function.update_of_ne (by omega), show i + 1 + j = i + (j + 1) by omega, hl]
        simp
      have hgf : ∀ j, max len (i+2) ≤ j → g j = none := by
        intro j hj
        rw [hg, Function.update_of_ne (by omega)]
        exact hf j (by omega)
      obtain ⟨f', i', len', r, e1, e2, e3, e4, e5, e6, e7⟩ :=
        ih (i+1) g (max len (i+2)) hgl hgf (by omega) (by omega) (by omega)
      refine ⟨f', i', len', hstep.trans hw x s r, e1, e2, e3, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [e4 j (by omega), hg, Function.update_of_ne (by omega)]
      · intro j
        rw [e5 j]
        by_cases h : j = i
        · subst h; simp [hg, dec, hc]
        · rw [hg, Function.update_of_ne h]
      · intro j k' hk
        rw [e6 j k' hk]
        by_cases h : j = i
        · subst h; simp [hg, dec, hc, hk]
        · rw [hg, Function.update_of_ne h]
      · intro j
        cases j with
        | zero =>
          rw [Nat.add_zero, e4 i (by omega)]
          simp [hg, dec, hc, incL]
        | succ j =>
          rw [show i + (j+1) = i + 1 + j by omega, e7]
          simp [incL]

lemma reach_print (b : Blk) (ix : Fin (2 * w + 60)) (k : Fin 4) (pos : ℕ) (f : ℕ → Option Cell)
    (hm : ∀ j, (dec (f j)).1 = decide (j = 0)) :
    ∀ (l : List Bool) (i len : ℕ) (o : List Bool),
      (∀ j, (dec (f (i + j))).2 k = l[j]?) → (i = 0 → l ≠ []) →
      (∀ j, len ≤ j → f j = none) → i < len → len ≤ s → i + l.length + 1 ≤ s →
      ∃ i' len', Reaches hw x s (C hw (.exec b ix (.prS k)) pos f i len o)
          (C hw (.exec b ix .back) pos f i' len' (o ++ dbl (dbl l ++ [false]))) ∧
        (∀ j, len' ≤ j → f j = none) ∧ i' < len' ∧ len' ≤ s := by
  intro l
  induction l with
  | nil =>
    intro i len o hl hne hf hi hs _
    have h0 : (dec (f i)).2 k = none := by simpa using hl 0
    have hi0 : i ≠ 0 := fun h => hne h rfl
    refine ⟨i, len, ?_, hf, hi, hs⟩
    refine (reach_pure hw x s _ (.exec b ix .pe2) pos f i len o (o ++ [true]) (some true) rfl hi hs
      (by simp [delta, h0, hm, hi0]) rfl).trans hw x s ?_
    exact reach_pure hw x s _ (.exec b ix .back) pos f i len _ _ (some false) rfl hi hs
      (by simp [delta]) (by simp [dbl])
  | cons a t ih =>
    intro i len o hl _ hf hi hs hsz
    have h0 : (dec (f i)).2 k = some a := by simpa using hl 0
    simp only [List.length_cons] at hsz
    have r1 := reach_pure hw x s (.exec b ix (.prS k)) (.exec b ix (.pa k a false)) pos f i len o
      (o ++ [true]) (some true) rfl hi hs (by simp [delta, h0]) rfl
    have r2 := reach_pure hw x s (.exec b ix (.pa k a false)) (.exec b ix (.pb k a false)) pos f i
      len (o ++ [true]) (o ++ [true, true]) (some true) rfl hi hs (by simp [delta]) (by simp)
    have r3 := reach_pure hw x s (.exec b ix (.pb k a false)) (.exec b ix (.pc k a false)) pos f i
      len (o ++ [true, true]) (o ++ [true, true, true]) (some true) rfl hi hs (by simp [delta])
      (by simp)
    have r4 := reach_right hw x s (.exec b ix (.pc k a false)) (.exec b ix (.prS k)) pos f i
      len (o ++ [true, true, true]) (o ++ [true, true, true, a]) (f i) (some a) rfl hi hs
      (by omega) hf (by simp [delta]) (by simp)
    rw [Function.update_eq_self] at r4
    obtain ⟨i', len', r, e1, e2, e3⟩ := ih (i+1) (max len (i+2)) (o ++ [true, true, true, a])
      (fun j => by
        rw [show i + 1 + j = i + (j + 1) by omega, hl]; simp)
      (by omega) (fun j hj => hf j (by omega)) (by omega) (by omega) (by omega)
    refine ⟨i', len', ?_, e1, e2, e3⟩
    have e : o ++ [true, true, true, a] ++ dbl (dbl t ++ [false])
        = o ++ dbl (dbl (a :: t) ++ [false]) := by
      simp [dbl]
    rw [e] at r
    exact r1.trans hw x s (r2.trans hw x s (r3.trans hw x s (r4.trans hw x s r)))

/-! ## Blocks -/
abbrev Vals := Fin 4 → ℕ

def cellOf (V : Vals) (j : ℕ) : Cell := (decide (j = 0), fun k => (V k).bits[j]?)

def Good (V : Vals) (f : ℕ → Option Cell) (len : ℕ) : Prop :=
  (∀ j, dec (f j) = cellOf V j) ∧ (∀ j, len ≤ j → f j = none) ∧ 0 < len ∧ len ≤ s

def Go (q : St w) (pos : ℕ) (V : Vals) (o : List Bool)
    (q' : St w) (pos' : ℕ) (V' : Vals) (o' : List Bool) : Prop :=
  ∀ f len, Good s V f len → ∃ f' len', Good s V' f' len' ∧
    Reaches hw x s (C hw q pos f 0 len o) (C hw q' pos' f' 0 len' o')

lemma Go.trans {q1 q2 q3 : St w} {p1 p2 p3 : ℕ} {V1 V2 V3 : Vals} {o1 o2 o3 : List Bool}
    (h1 : Go hw x s q1 p1 V1 o1 q2 p2 V2 o2) (h2 : Go hw x s q2 p2 V2 o2 q3 p3 V3 o3) :
    Go hw x s q1 p1 V1 o1 q3 p3 V3 o3 := by
  intro f len hg
  obtain ⟨f2, l2, g2, r2⟩ := h1 f len hg
  obtain ⟨f3, l3, g3, r3⟩ := h2 f2 l2 g2
  exact ⟨f3, l3, g3, r2.trans hw x s r3⟩

lemma Go.refl (q : St w) (p : ℕ) (V : Vals) (o : List Bool) : Go hw x s q p V o q p V o := by
  intro f len hg
  refine ⟨f, len, hg, Reaches.refl hw x s ?_⟩
  rw [C_space _ _ _ _ _ _ _ hg.2.2.1]
  exact hg.2.2.2

/-- One step of the control: the work tape is untouched. -/
lemma Go.ctl {q q' : St w} {pos pos' : ℕ} {V : Vals} {o : List Bool} (di : Dir)
    (hq : isHalt q = false)
    (hd : ∀ c, delta hw q (Transducer.readInput x pos) c = (q', c, .stay, di, none))
    (hp : Transducer.moveInput x pos di = pos') : Go hw x s q pos V o q' pos' V o := by
  intro f len hg
  refine ⟨f, len, hg, ?_⟩
  have := reach_stay hw x s q q' pos pos' f 0 len o o (f 0) di none hq hg.2.2.1 hg.2.2.2
    (hd _) hp (by simp)
  rwa [Function.update_eq_self] at this

def opV : Op → Vals → Vals
  | .out _, V => V
  | .inc k, V => Function.update V k (V k + 1)
  | .pr _, V => V

def opO : Op → Vals → List Bool
  | .out b, _ => [b]
  | .inc _, _ => []
  | .pr k, V => dbl (encBin (V k))

def valsL : List Op → Vals → Vals
  | [], V => V
  | a :: t, V => valsL t (opV a V)

def outL : List Op → Vals → List Bool
  | [], _ => []
  | a :: t, V => opO a V ++ outL t (opV a V)

lemma le_opV (a : Op) (V : Vals) (k : Fin 4) : V k ≤ opV a V k := by
  cases a with
  | out _ => simp [opV]
  | pr _ => simp [opV]
  | inc j =>
    simp only [opV, Function.update_apply]
    split
    · subst_vars; omega
    · exact le_rfl

lemma le_valsL (l : List Op) (V : Vals) (k : Fin 4) : V k ≤ valsL l V k := by
  induction l generalizing V with
  | nil => exact le_rfl
  | cons a t ih => exact (le_opV a V k).trans (ih _)

lemma nxt_val (b : Blk) (i : Fin (2 * w + 60)) (h : i.val < (blk w b).length) :
    (nxt i).val = i.val + 1 := by
  have := blk_length w b
  unfold nxt
  rw [dif_pos (by omega)]

lemma go_op (M : ℕ) (hM : M.size + 1 ≤ s) (b : Blk) (i : Fin (2 * w + 60)) (a : Op)
    (ha : (blk w b)[i.val]? = some a) (pos : ℕ) (V : Vals) (o : List Bool)
    (hV : ∀ k, opV a V k ≤ M) :
    Go hw x s (.exec b i .fetch) pos V o (.exec b (nxt i) .fetch) pos (opV a V) (o ++ opO a V) := by
  intro f len hg
  obtain ⟨hdec, hf, hlen, hs⟩ := hg
  have hm : ∀ j, (dec (f j)).1 = decide (j = 0) := fun j => by rw [hdec]; rfl
  cases a with
  | out c =>
    exact ⟨f, len, ⟨hdec, hf, hlen, hs⟩, reach_pure hw x s _ _ pos f 0 len o _ (some c) rfl hlen hs
      (by simp [delta, ha]) rfl⟩
  | inc k =>
    have r1 := reach_pure hw x s (.exec b i .fetch) (.exec b i (.incC k)) pos f 0 len o o none
      rfl hlen hs (by simp [delta, ha]) (by simp)
    have hsz : (incL (V k).bits).length ≤ M.size := by
      rw [← bits_succ, Nat.size_eq_bits_len]
      have := hV k
      simp only [opV, Function.update_self] at this
      exact Nat.size_le_size this
    obtain ⟨f', i', len', r2, e1, e2, e3, _, e5, e6, e7⟩ :=
      reach_carry hw x s b i k pos o (V k).bits 0 f len
        (fun j => by rw [hdec]; simp [cellOf]) hf hlen hs (by omega)
    have hdec' : ∀ j, dec (f' j) = cellOf (opV (.inc k) V) j := by
      intro j
      refine Prod.ext ?_ (funext fun k' => ?_)
      · rw [e5, hdec]; rfl
      · by_cases h : k' = k
        · subst h
          have := e7 j
          rw [Nat.zero_add] at this
          rw [this]
          simp [cellOf, opV, bits_succ]
        · rw [e6 j k' h, hdec]
          simp [cellOf, opV, h]
    have r3 := reach_back hw x s b i pos f' len' o e3
      (fun j => by rw [hdec']; rfl) i' e2
    refine ⟨f', len', ⟨hdec', e1, by omega, e3⟩, ?_⟩
    simp only [opO, List.append_nil]
    exact r1.trans hw x s (r2.trans hw x s r3)
  | pr k =>
    have r1 := reach_pure hw x s (.exec b i .fetch) (.exec b i (.prS k)) pos f 0 len o o none
      rfl hlen hs (by simp [delta, ha]) (by simp)
    have hVk : V k ≤ M := by simpa [opV] using hV k
    have hsz : (V k).bits.length ≤ M.size := by
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le_size hVk
    have key : ∃ i' len', Reaches hw x s (C hw (.exec b i (.prS k)) pos f 0 len o)
          (C hw (.exec b i .back) pos f i' len' (o ++ dbl (encBin (V k)))) ∧
        (∀ j, len' ≤ j → f j = none) ∧ i' < len' ∧ len' ≤ s := by
      by_cases h0 : V k = 0
      · have hc : (dec (f 0)).2 k = none := by rw [hdec]; simp [cellOf, h0]
        have hm0 : (dec (f 0)).1 = true := by rw [hm]; rfl
        refine ⟨0, len, ?_, hf, hlen, hs⟩
        have p1 := reach_pure hw x s (.exec b i (.prS k)) (.exec b i (.pa k false true)) pos f 0
          len o (o ++ [true]) (some true) rfl hlen hs (by simp [delta, hc, hm0]) rfl
        have p2 := reach_pure hw x s (.exec b i (.pa k false true)) (.exec b i (.pb k false true))
          pos f 0 len (o ++ [true]) (o ++ [true, true]) (some true) rfl hlen hs (by simp [delta])
          (by simp)
        have p3 := reach_pure hw x s (.exec b i (.pb k false true)) (.exec b i (.pc k false true))
          pos f 0 len (o ++ [true, true]) (o ++ [true, true, true]) (some true) rfl hlen hs
          (by simp [delta]) (by simp)
        have p4 := reach_pure hw x s (.exec b i (.pc k false true)) (.exec b i .pe1)
          pos f 0 len (o ++ [true, true, true]) (o ++ [true, true, true, false]) (some false) rfl
          hlen hs (by simp [delta]) (by simp)
        have p5 := reach_pure hw x s (.exec b i .pe1) (.exec b i .pe2)
          pos f 0 len (o ++ [true, true, true, false]) (o ++ [true, true, true, false, true])
          (some true) rfl hlen hs (by simp [delta]) (by simp)
        have p6 := reach_pure hw x s (.exec b i .pe2) (.exec b i .back)
          pos f 0 len (o ++ [true, true, true, false, true])
          (o ++ dbl (encBin (V k))) (some false) rfl hlen hs (by simp [delta])
          (by simp [h0, encBin, SqrtLogSpace.countWord, Encoding.frame, dbl])
        exact p1.trans hw x s (p2.trans hw x s (p3.trans hw x s (p4.trans hw x s
          (p5.trans hw x s p6))))
      · have hne : (V k).bits ≠ [] := by
          intro h
          have := Nat.size_eq_bits_len (V k)
          rw [h] at this
          exact h0 (Nat.size_eq_zero.1 this.symm)
        have hframe : ∀ l : List Bool, Encoding.frame l = dbl l ++ [false] := by
          intro l
          induction l with
          | nil => rfl
          | cons a t ih =>
            show true :: a :: Encoding.frame t = _
            rw [ih]; rfl
        have henc : encBin (V k) = dbl (V k).bits ++ [false] := by
          rw [encBin, SqrtLogSpace.countWord, if_neg h0, hframe]
        rw [henc]
        exact reach_print hw x s b i k pos f hm (V k).bits 0 len o
          (fun j => by rw [hdec]; simp [cellOf]) (fun _ => hne) hf hlen hs (by omega)
    obtain ⟨i', len', r2, e1, e2, e3⟩ := key
    have r3 := reach_back hw x s b i pos f len' (o ++ dbl (encBin (V k))) e3 hm i' e2
    exact ⟨f, len', ⟨hdec, e1, by omega, e3⟩, r1.trans hw x s (r2.trans hw x s r3)⟩

lemma go_suffix (M : ℕ) (hM : M.size + 1 ≤ s) (b : Blk) (pos : ℕ) :
    ∀ (l : List Op) (i : Fin (2 * w + 60)), (blk w b).drop i.val = l →
      ∀ (V : Vals) (o : List Bool), (∀ k, valsL l V k ≤ M) →
      Go hw x s (.exec b i .fetch) pos V o (.ctl (ret hw b)) pos (valsL l V) (o ++ outL l V) := by
  intro l
  induction l with
  | nil =>
    intro i hi V o _
    have : (blk w b)[i.val]? = none := by
      rw [List.getElem?_eq_none_iff]
      exact List.drop_eq_nil_iff.1 hi
    simp only [valsL, outL, List.append_nil]
    exact Go.ctl hw x s .stay rfl (fun c => by simp [delta, this]) rfl
  | cons a t ih =>
    intro i hi V o hV
    have hlt : i.val < (blk w b).length := by
      by_contra h
      rw [List.drop_eq_nil_iff.2 (by omega)] at hi
      exact List.cons_ne_nil _ _ hi.symm
    rw [List.drop_eq_getElem_cons hlt] at hi
    obtain ⟨h1, h2⟩ := List.cons.inj hi
    have ha : (blk w b)[i.val]? = some a := by rw [List.getElem?_eq_getElem hlt, h1]
    have hn := nxt_val b i hlt
    refine (go_op hw x s M hM b i a ha pos V o
      (fun k => (le_valsL t _ k).trans (hV k))).trans hw x s ?_
    have := ih (nxt i) (by rw [hn]; exact h2) (opV a V) (o ++ opO a V) hV
    simpa [valsL, outL, List.append_assoc] using this

lemma go_blk (M : ℕ) (hM : M.size + 1 ≤ s) (b : Blk) (pos : ℕ) (V V' : Vals) (o o' : List Bool)
    (hv : valsL (blk w b) V = V') (ho : o ++ outL (blk w b) V = o') (hV : ∀ k, V' k ≤ M) :
    Go hw x s (.exec b i0 .fetch) pos V o (.ctl (ret hw b)) pos V' o' := by
  subst hv ho
  exact go_suffix hw x s M hM b pos (blk w b) i0 (by simp [i0]) V o hV

/-! ## Block effects -/
def vec (a b c d : ℕ) : Vals := ![a, b, c, d]

lemma vec_le (a b c d M : ℕ) (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M) :
    ∀ k, vec a b c d k ≤ M := by
  intro k
  fin_cases k <;> simpa [vec]

@[simp] lemma vec0 (a b c d : ℕ) : vec a b c d 0 = a := rfl

@[simp] lemma vec1 (a b c d : ℕ) : vec a b c d 1 = b := rfl

@[simp] lemma vec2 (a b c d : ℕ) : vec a b c d 2 = c := rfl

@[simp] lemma vec3 (a b c d : ℕ) : vec a b c d 3 = d := rfl

@[simp] lemma upd0 (a b c d v : ℕ) : Function.update (vec a b c d) 0 v = vec v b c d := by
  funext k; fin_cases k <;> simp [vec, Function.update]

@[simp] lemma upd1 (a b c d v : ℕ) : Function.update (vec a b c d) 1 v = vec a v c d := by
  funext k; fin_cases k <;> simp [vec, Function.update]

@[simp] lemma upd2 (a b c d v : ℕ) : Function.update (vec a b c d) 2 v = vec a b v d := by
  funext k; fin_cases k <;> simp [vec, Function.update]

@[simp] lemma upd3 (a b c d v : ℕ) : Function.update (vec a b c d) 3 v = vec a b c v := by
  funext k; fin_cases k <;> simp [vec, Function.update]

lemma valsL_append (l m : List Op) (V : Vals) : valsL (l ++ m) V = valsL m (valsL l V) := by
  induction l generalizing V with
  | nil => rfl
  | cons a t ih => exact ih _

lemma outL_append (l m : List Op) (V : Vals) :
    outL (l ++ m) V = outL l V ++ outL m (valsL l V) := by
  induction l generalizing V with
  | nil => rfl
  | cons a t ih => simp [outL, valsL, ih, List.append_assoc]

@[simp] lemma valsL_lit (l : List Bool) (V : Vals) : valsL (lit l) V = V := by
  induction l with
  | nil => rfl
  | cons a t ih => exact ih

@[simp] lemma outL_lit (l : List Bool) (V : Vals) : outL (lit l) V = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show [a] ++ outL (lit t) V = a :: t
    rw [ih]; rfl

lemma rep0 (m a b c d : ℕ) :
    valsL (List.replicate m (.inc 0)) (vec a b c d) = vec (a+m) b c d ∧
    outL (List.replicate m (.inc 0)) (vec a b c d) = [] := by
  induction m generalizing a with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    simp only [List.replicate_succ, valsL, outL, opV, opO, vec0, upd0, List.nil_append]
    rw [(ih _).1, (ih _).2]
    exact ⟨by rw [Nat.add_assoc, Nat.add_comm 1], rfl⟩

lemma rep1 (m a b c d : ℕ) :
    valsL (List.replicate m (.inc 1)) (vec a b c d) = vec a (b+m) c d ∧
    outL (List.replicate m (.inc 1)) (vec a b c d) = [] := by
  induction m generalizing b with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    simp only [List.replicate_succ, valsL, outL, opV, opO, vec1, upd1, List.nil_append]
    rw [(ih _).1, (ih _).2]
    exact ⟨by rw [Nat.add_assoc, Nat.add_comm 1], rfl⟩

lemma frame_eq (l : List Bool) : Encoding.frame l = dbl l ++ [false] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show true :: a :: Encoding.frame t = _
    rw [ih]; rfl

lemma dbl_append (l m : List Bool) : dbl (l ++ m) = dbl l ++ dbl m := by
  simp [dbl]

def gateOut (g : Gate) : List Bool := true :: Encoding.frame (encGate g)

lemma gateOut_add (i j : ℕ) : gateOut (.add i j)
    = [true] ++ dbl (encBin 0) ++ dbl (encBin i) ++ dbl (encBin j) ++ [false] := by
  simp only [gateOut, encGate]
  rw [frame_eq]
  simp [dbl_append]

lemma gateOut_mul (i j : ℕ) : gateOut (.mul i j)
    = [true] ++ dbl (encBin 1) ++ dbl (encBin i) ++ dbl (encBin j) ++ [false] := by
  simp only [gateOut, encGate]
  rw [frame_eq]
  simp [dbl_append]

lemma eff_n (c d : ℕ) (a b : ℕ) :
    valsL (blk w .nB) (vec a b c d) = vec a b (c+1) (d+1) ∧
    outL (blk w .nB) (vec a b c d) = [] := by
  simp [blk, valsL, outL, opV, opO]

lemma eff_b (a b c d : ℕ) :
    valsL (blk w .bB) (vec a b c d) = vec a (b+1) (c+1) (d+1) ∧
    outL (blk w .bB) (vec a b c d) = [] := by
  simp [blk, valsL, outL, opV, opO]

lemma eff_init (a b c d : ℕ) :
    valsL (blk w .initB) (vec a b c d) = vec (a+5) (b+5) (c+1) d ∧
    outL (blk w .initB) (vec a b c d) = gateOut (.const true) := by
  simp only [blk, valsL_append, outL_append, (rep0 _ _ _ _ _).1, (rep0 _ _ _ _ _).2,
    (rep1 _ _ _ _ _).1, (rep1 _ _ _ _ _).2]
  simp [valsL, outL, opV, opO, gateOut]

lemma eff_leaf (a b c d : ℕ) :
    valsL (blk w .leafB) (vec a b c d) = vec (a+w) (b+w) c d ∧
    outL (blk w .leafB) (vec a b c d) = gateOut (.add a b) := by
  simp only [blk, valsL_append, outL_append, valsL_lit, outL_lit, valsL, outL, opV, opO, vec0, vec1,
    (rep0 _ _ _ _ _).1, (rep0 _ _ _ _ _).2, (rep1 _ _ _ _ _).1, (rep1 _ _ _ _ _).2]
  refine ⟨trivial, ?_⟩
  simp [gateOut_add]

lemma eff_mul (a b c d : ℕ) :
    valsL (blk w .mulB) (vec a b c d) = vec a b (c+2) d ∧
    outL (blk w .mulB) (vec a b c d) = gateOut (.mul c (c+1)) := by
  simp only [blk, valsL_append, outL_append, valsL_lit, outL_lit, valsL, outL, opV, opO, upd2, vec2]
  refine ⟨trivial, ?_⟩
  simp [gateOut_mul]

lemma eff_final (a b c d : ℕ) :
    valsL (blk w .finalB) (vec a b c d) = vec a b (c+1) d ∧
    outL (blk w .finalB) (vec a b c d)
      = gateOut (.add c d) ++ [false] ++ ([true] ++ Encoding.frame (encBin (c+1)) ++ [false]) := by
  simp only [blk, valsL_append, outL_append, valsL_lit, outL_lit, valsL, outL, opV, opO, upd2, vec2,
    vec3]
  refine ⟨trivial, ?_⟩
  simp [gateOut_add, frame_eq (encBin (c+1))]

end DoublyEffIP.D7.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable {w : ℕ}
variable (hw : 0 < w)
variable (x : List Bool)
variable (s : ℕ)
variable (n B : ℕ)
/-! ## Control -/
lemma len_x : (implShape n B).length = n + B + 2 := by
  simp [implShape, Encoding.encodeNat]
  omega

lemma read_n (p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ n) :
    Transducer.readInput (implShape n B) p = .bit true := by
  have : (implShape n B)[p-1]? = some true := by
    unfold implShape Encoding.encodeNat
    rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate, if_pos (by omega)]
  simp [Transducer.readInput, show p ≠ 0 by omega, this]

lemma read_n0 : Transducer.readInput (implShape n B) (n+1) = .bit false := by
  have : (implShape n B)[n]? = some false := by
    unfold implShape Encoding.encodeNat
    rw [List.append_assoc, List.getElem?_append_right (by simp)]
    simp
  simp [Transducer.readInput, this]

lemma read_B (p : ℕ) (h1 : n + 2 ≤ p) (h2 : p ≤ n + B + 1) :
    Transducer.readInput (implShape n B) p = .bit true := by
  have : (implShape n B)[p-1]? = some true := by
    unfold implShape Encoding.encodeNat
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate, if_pos (by simp; omega)]
  simp [Transducer.readInput, show p ≠ 0 by omega, this]

lemma read_B0 : Transducer.readInput (implShape n B) (n+B+2) = .bit false := by
  have : (implShape n B)[n+B+1]? = some false := by
    unfold implShape Encoding.encodeNat
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    simp
  simp [Transducer.readInput, this]

lemma mv_right (p : ℕ) (h : p ≤ n + B + 2) :
    Transducer.moveInput (implShape n B) p .right = p + 1 := by
  simp only [Transducer.moveInput, len_x]
  omega

end DoublyEffIP.D7.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable {w : ℕ}
variable (hw : 0 < w)
variable (x : List Bool)
variable (s : ℕ)
variable (n B : ℕ)
variable (M : ℕ) (hM : M.size + 1 ≤ s) (hMn : 2 * (n + B) + 16 ≤ M)
include hM hMn
lemma go_scanN (o : List Bool) : ∀ d j, d + j = n →
    Go hw (implShape n B) s (.ctl .scanN) (j+1) (vec 0 0 j j) o
      (.ctl .scanN) (n+1) (vec 0 0 n n) o := by
  intro d
  induction d with
  | zero =>
    intro j hj
    obtain rfl : j = n := by omega
    exact Go.refl _ _ _ _ _ _ _
  | succ d ih =>
    intro j hj
    have h1 : Go hw (implShape n B) s (.ctl .scanN) (j+1) (vec 0 0 j j) o
        (.exec .nB i0 .fetch) (j+2) (vec 0 0 j j) o :=
      Go.ctl _ _ _ .right rfl
        (fun c => by rw [read_n n B (j+1) (by omega) (by omega)]; rfl)
        (mv_right n B _ (by omega))
    have h2 := go_blk hw (implShape n B) s M hM .nB (j+2) (vec 0 0 j j) (vec 0 0 (j+1) (j+1)) o o
      (eff_n _ _ _ _).1 (by rw [(eff_n _ _ _ _).2, List.append_nil])
      (vec_le _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    exact h1.trans _ _ _ (h2.trans _ _ _ (ih (j+1) (by omega)))

lemma go_scanB (o : List Bool) : ∀ d j, d + j = B →
    Go hw (implShape n B) s (.ctl .scanB) (n+j+2) (vec 0 j (n+j) (n+j)) o
      (.ctl .scanB) (n+B+2) (vec 0 B (n+B) (n+B)) o := by
  intro d
  induction d with
  | zero =>
    intro j hj
    obtain rfl : j = B := by omega
    exact Go.refl _ _ _ _ _ _ _
  | succ d ih =>
    intro j hj
    have h1 : Go hw (implShape n B) s (.ctl .scanB) (n+j+2) (vec 0 j (n+j) (n+j)) o
        (.exec .bB i0 .fetch) (n+j+3) (vec 0 j (n+j) (n+j)) o :=
      Go.ctl _ _ _ .right rfl
        (fun c => by rw [read_B n B (n+j+2) (by omega) (by omega)]; rfl)
        (mv_right n B _ (by omega))
    have h2 := go_blk hw (implShape n B) s M hM .bB (n+j+3) (vec 0 j (n+j) (n+j))
      (vec 0 (j+1) (n+(j+1)) (n+(j+1))) o o
      (eff_b _ _ _ _).1 (by rw [(eff_b _ _ _ _).2, List.append_nil])
      (vec_le _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    exact h1.trans _ _ _ (h2.trans _ _ _ (ih (j+1) (by omega)))

omit hM hMn in
lemma go_rew (b : Bool) (V : Vals) (o : List Bool) : ∀ p, p ≤ n + B + 2 →
    Go hw (implShape n B) s (.ctl (.rew b)) p V o
      (.ctl (.chunk (if b then .skip else .leaf) (first hw))) 1 V o := by
  intro p
  induction p with
  | zero =>
    intro _
    exact Go.ctl _ _ _ .right rfl (fun c => rfl) (mv_right n B 0 (by omega))
  | succ p ih =>
    intro hp
    have h1 : Go hw (implShape n B) s (.ctl (.rew b)) (p+1) V o (.ctl (.rew b)) p V o := by
      refine Go.ctl _ _ _ .left rfl (fun c => ?_) rfl
      have : ∃ a, Transducer.readInput (implShape n B) (p+1) = .bit a ∨
          Transducer.readInput (implShape n B) (p+1) = .rightEnd := by
        unfold Transducer.readInput
        rw [if_neg (by omega)]
        cases (implShape n B)[p+1-1]? with
        | none => exact ⟨true, Or.inr rfl⟩
        | some a => exact ⟨a, Or.inl rfl⟩
      obtain ⟨a, h | h⟩ := this <;> rw [h] <;> rfl
    exact h1.trans _ _ _ (ih (by omega))

omit hM hMn in
/-- A full chunk of `w` ones. -/
lemma go_chunk (m : Mode) (V : Vals) (o : List Bool) : ∀ d (k : Fin w) (p : ℕ),
    d + 1 + k.val = w → 1 ≤ p → p + d ≤ n →
    Go hw (implShape n B) s (.ctl (.chunk m k)) p V o (onFull hw m) (p + d + 1) V o := by
  intro d
  induction d with
  | zero =>
    intro k p hk hp hpn
    refine Go.ctl _ _ _ .right rfl (fun c => ?_) (mv_right n B p (by omega))
    rw [read_n n B p hp (by omega)]
    simp only [delta]
    rw [dif_neg (by omega)]
  | succ d ih =>
    intro k p hk hp hpn
    have hk' : k.val + 1 < w := by omega
    have h1 : Go hw (implShape n B) s (.ctl (.chunk m k)) p V o
        (.ctl (.chunk m ⟨k.val+1, hk'⟩)) (p+1) V o := by
      refine Go.ctl _ _ _ .right rfl (fun c => ?_) (mv_right n B p (by omega))
      rw [read_n n B p hp (by omega)]
      simp only [delta]
      rw [dif_pos hk']
    have h2 := ih ⟨k.val+1, hk'⟩ (p+1) (by simp; omega) (by omega) (by omega)
    rw [show p + 1 + d + 1 = p + (d+1) + 1 by omega] at h2
    exact h1.trans _ _ _ h2

omit hM hMn in
/-- A partial chunk: the block of ones ends before `w` ones are seen. -/
lemma go_partial (m : Mode) (V : Vals) (o : List Bool) : ∀ d (k : Fin w) (p : ℕ),
    d + k.val < w → 1 ≤ p → p + d = n + 1 →
    Go hw (implShape n B) s (.ctl (.chunk m k)) p V o (onFail m) (n+1) V o := by
  intro d
  induction d with
  | zero =>
    intro k p _ _ hpn
    obtain rfl : p = n + 1 := by omega
    exact Go.ctl _ _ _ .stay rfl (fun c => by rw [read_n0]; rfl) rfl
  | succ d ih =>
    intro k p hk hp hpn
    have hk' : k.val + 1 < w := by omega
    have h1 : Go hw (implShape n B) s (.ctl (.chunk m k)) p V o
        (.ctl (.chunk m ⟨k.val+1, hk'⟩)) (p+1) V o := by
      refine Go.ctl _ _ _ .right rfl (fun c => ?_) (mv_right n B p (by omega))
      rw [read_n n B p hp (by omega)]
      simp only [delta]
      rw [dif_pos hk']
    exact h1.trans _ _ _ (ih ⟨k.val+1, hk'⟩ (p+1) (by simp; omega) (by omega) (by omega))

lemma go_leaves : ∀ d i (o : List Bool), d + i = n / w →
    Go hw (implShape n B) s (.ctl (.chunk .leaf (first hw))) (i*w+1)
      (vec (i*w+5) (B+(i*w+5)) (n+B+1) (n+B)) o
      (.ctl (.rew true)) (n+1)
      (vec (n/w*w+5) (B+(n/w*w+5)) (n+B+1) (n+B))
      (o ++ (List.range' i d).flatMap (fun i => gateOut (.add (i*w+5) (B+(i*w+5))))) := by
  have hdm := Nat.div_add_mod n w
  have hmod := Nat.mod_lt n hw
  rw [Nat.mul_comm] at hdm
  intro d
  induction d with
  | zero =>
    intro i o hi
    obtain rfl : i = n / w := by omega
    simp only [List.range'_zero, List.flatMap_nil, List.append_nil]
    exact go_partial hw s n B .leaf _ _ (n % w) (first hw) _
      (by simpa [first] using hmod) (by omega) (by omega)
  | succ d ih =>
    intro i o hi
    have hiw : (i+1)*w ≤ n := by
      have : (i+1)*w ≤ n/w*w := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [Nat.add_mul, Nat.one_mul] at hiw
    have h1 := go_chunk hw s n B .leaf (vec (i*w+5) (B+(i*w+5)) (n+B+1) (n+B)) o (w-1) (first hw)
      (i*w+1) (by simp [first]; omega) (by omega) (by omega)
    rw [show i*w+1 + (w-1) + 1 = (i+1)*w+1 by rw [Nat.add_mul]; omega] at h1
    have h2 := go_blk hw (implShape n B) s M hM .leafB ((i+1)*w+1)
      (vec (i*w+5) (B+(i*w+5)) (n+B+1) (n+B))
      (vec ((i+1)*w+5) (B+((i+1)*w+5)) (n+B+1) (n+B)) o
      (o ++ gateOut (.add (i*w+5) (B+(i*w+5))))
      (by rw [(eff_leaf _ _ _ _).1]; congr 1 <;> rw [Nat.add_mul] <;> omega)
      (by rw [(eff_leaf _ _ _ _).2])
      (by
        have : (i+1)*w = i*w+w := by rw [Nat.add_mul, Nat.one_mul]
        exact vec_le _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    have h3 := ih (i+1) (o ++ gateOut (.add (i*w+5) (B+(i*w+5)))) (by omega)
    rw [List.range'_succ, List.flatMap_cons, ← List.append_assoc]
    exact h1.trans _ _ _ (h2.trans _ _ _ h3)

lemma go_muls (hw2 : 2 ≤ w) (a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    ∀ d j (o : List Bool), d + j + 1 = n / w →
    Go hw (implShape n B) s (.ctl (.chunk .mul (first hw))) ((j+1)*w+1)
      (vec a b (n+B+1+2*j) (n+B)) o
      (.exec .finalB i0 .fetch) (n+1)
      (vec a b (n+B+1+2*(n/w-1)) (n+B))
      (o ++ (List.range' j d).flatMap
        (fun j => gateOut (.mul (n+B+1+2*j) (n+B+2+2*j)))) := by
  have hdm := Nat.div_add_mod n w
  have hmod := Nat.mod_lt n hw
  rw [Nat.mul_comm] at hdm
  intro d
  induction d with
  | zero =>
    intro j o hj
    rw [show n / w - 1 = j by omega]
    have : j + 1 = n / w := by omega
    simp only [List.range'_zero, List.flatMap_nil, List.append_nil, this]
    exact go_partial hw s n B .mul _ _ (n % w) (first hw) _
      (by simpa [first] using hmod) (by omega) (by omega)
  | succ d ih =>
    intro j o hj
    have hjw : (j+2)*w ≤ n := by
      have : (j+2)*w ≤ n/w*w := Nat.mul_le_mul_right _ (by omega)
      omega
    have e2 : (j+2)*w = (j+1)*w+w := by rw [Nat.add_mul, Nat.add_mul]; omega
    have hq : n / w * 2 ≤ n := (Nat.mul_le_mul_left _ hw2).trans (Nat.div_mul_le_self n w)
    have h1 := go_chunk hw s n B .mul (vec a b (n+B+1+2*j) (n+B)) o (w-1) (first hw)
      ((j+1)*w+1) (by simp [first]; omega) (by omega) (by omega)
    rw [show (j+1)*w+1 + (w-1) + 1 = (j+1+1)*w+1 by rw [show j+1+1 = j+2 by omega]; omega] at h1
    have h2 := go_blk hw (implShape n B) s M hM .mulB ((j+1+1)*w+1)
      (vec a b (n+B+1+2*j) (n+B)) (vec a b (n+B+1+2*(j+1)) (n+B)) o
      (o ++ gateOut (.mul (n+B+1+2*j) (n+B+2+2*j)))
      (by rw [(eff_mul _ _ _ _).1]; congr 1)
      (by rw [(eff_mul _ _ _ _).2]; congr 3; omega)
      (vec_le _ _ _ _ _ ha hb (by omega) (by omega))
    have h3 := ih (j+1) (o ++ gateOut (.mul (n+B+1+2*j) (n+B+2+2*j))) (by omega)
    rw [List.range'_succ, List.flatMap_cons, ← List.append_assoc]
    exact h1.trans _ _ _ (h2.trans _ _ _ h3)

omit hM hMn in
lemma encodeList_eq {α : Type} (enc : α → List Bool) (l : List α) :
    Encoding.encodeList enc l
      = l.flatMap (fun a => true :: Encoding.frame (enc a)) ++ [false] := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [Encoding.encodeList, ih]

omit hM hMn in
lemma output_eq :
    encCircuit (circ w n B)
      = gateOut (.const true)
        ++ (List.range' 0 (n/w)).flatMap (fun i => gateOut (.add (i*w+5) (B+(i*w+5))))
        ++ (List.range' 0 (n/w-1)).flatMap (fun j => gateOut (.mul (n+B+1+2*j) (n+B+2+2*j)))
        ++ (gateOut (.add (n+B+1+2*(n/w-1)) (n+B)) ++ [false]
          ++ ([true] ++ Encoding.frame (encBin (n+B+1+2*(n/w-1)+1)) ++ [false])) := by
  have : n+B+2*(n/w-1)+2 = n+B+1+2*(n/w-1)+1 := by omega
  simp only [encCircuit, circ, encodeList_eq, ← List.range_eq_range', List.flatMap_append,
    List.flatMap_map, this]
  simp [gateOut, List.append_assoc]

lemma go_all (hw2 : 2 ≤ w) :
    ∃ pos V, Go hw (implShape n B) s (.ctl .scanN) 1 (vec 0 0 0 0) []
      (.ctl .halt) pos V (encCircuit (circ w n B)) := by
  have hdm := Nat.div_add_mod n w
  rw [Nat.mul_comm] at hdm
  have hq : n / w * 2 ≤ n := (Nat.mul_le_mul_left _ hw2).trans (Nat.div_mul_le_self n w)
  have a1 := go_scanN hw s n B M hM hMn [] n 0 (by omega)
  have a2 : Go hw (implShape n B) s (.ctl .scanN) (n+1) (vec 0 0 n n) []
      (.ctl .scanB) (n+2) (vec 0 0 n n) [] :=
    Go.ctl _ _ _ .right rfl (fun c => by rw [read_n0]; rfl) (mv_right n B _ (by omega))
  have a3 := go_scanB hw s n B M hM hMn [] B 0 (by omega)
  simp only [Nat.add_zero] at a3
  have a4 : Go hw (implShape n B) s (.ctl .scanB) (n+B+2) (vec 0 B (n+B) (n+B)) []
      (.exec .initB i0 .fetch) (n+B+2) (vec 0 B (n+B) (n+B)) [] :=
    Go.ctl _ _ _ .stay rfl (fun c => by rw [read_B0]; rfl) rfl
  have a5 := go_blk hw (implShape n B) s M hM .initB (n+B+2) (vec 0 B (n+B) (n+B))
    (vec (0*w+5) (B+(0*w+5)) (n+B+1) (n+B)) [] (gateOut (.const true))
    (by rw [(eff_init _ _ _ _).1]; simp)
    (by rw [(eff_init _ _ _ _).2]; rfl)
    (vec_le _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
  have a6 := go_rew hw s n B false (vec (0*w+5) (B+(0*w+5)) (n+B+1) (n+B))
    (gateOut (.const true)) (n+B+2) le_rfl
  have a7 := go_leaves hw s n B M hM hMn (n/w) 0 (gateOut (.const true)) (by omega)
  simp only [Nat.zero_mul, Nat.zero_add] at a5 a6 a7
  have a8 := go_rew hw s n B true (vec (n/w*w+5) (B+(n/w*w+5)) (n+B+1) (n+B))
    (gateOut (.const true) ++ (List.range' 0 (n/w)).flatMap
      (fun i => gateOut (.add (i*w+5) (B+(i*w+5))))) (n+1) (by omega)
  have pre := a1.trans _ _ _ (a2.trans _ _ _ (a3.trans _ _ _ (a4.trans _ _ _ (a5.trans _ _ _
    (a6.trans _ _ _ (a7.trans _ _ _ a8))))))
  simp only [if_true] at pre
  -- the multiplication gates
  have mid : ∃ pos, Go hw (implShape n B) s (.ctl (.chunk .skip (first hw))) 1
      (vec (n/w*w+5) (B+(n/w*w+5)) (n+B+1) (n+B))
      (gateOut (.const true) ++ (List.range' 0 (n/w)).flatMap
        (fun i => gateOut (.add (i*w+5) (B+(i*w+5)))))
      (.exec .finalB i0 .fetch) pos
      (vec (n/w*w+5) (B+(n/w*w+5)) (n+B+1+2*(n/w-1)) (n+B))
      (gateOut (.const true) ++ (List.range' 0 (n/w)).flatMap
        (fun i => gateOut (.add (i*w+5) (B+(i*w+5))))
        ++ (List.range' 0 (n/w-1)).flatMap
          (fun j => gateOut (.mul (n+B+1+2*j) (n+B+2+2*j)))) := by
    rcases Nat.eq_zero_or_pos (n/w) with h0 | h0
    · have hnw : n < w := by
        rcases Nat.div_eq_zero_iff.1 h0 with h | h
        · omega
        · exact h
      refine ⟨n+1, ?_⟩
      simp only [h0, Nat.zero_sub, Nat.mul_zero, Nat.add_zero, List.range'_zero, List.flatMap_nil,
        List.append_nil]
      exact go_partial hw s n B .skip _ _ n (first hw) 1 (by simpa [first] using hnw) le_rfl
        (by omega)
    · refine ⟨n+1, ?_⟩
      have hwn : w ≤ n := by
        by_contra h
        rw [Nat.div_eq_of_lt (by omega)] at h0
        omega
      have b1 := go_chunk hw s n B .skip (vec (n/w*w+5) (B+(n/w*w+5)) (n+B+1) (n+B))
        (gateOut (.const true) ++ (List.range' 0 (n/w)).flatMap
          (fun i => gateOut (.add (i*w+5) (B+(i*w+5))))) (w-1) (first hw) 1
        (by simp [first]; omega) le_rfl (by omega)
      rw [show 1 + (w-1) + 1 = (0+1)*w+1 by omega] at b1
      have b2 := go_muls hw s n B M hM hMn hw2 (n/w*w+5) (B+(n/w*w+5)) (by omega) (by omega)
        (n/w-1) 0 (gateOut (.const true) ++ (List.range' 0 (n/w)).flatMap
          (fun i => gateOut (.add (i*w+5) (B+(i*w+5))))) (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at b2
      exact b1.trans _ _ _ b2
  obtain ⟨pos, mid⟩ := mid
  have fin := go_blk hw (implShape n B) s M hM .finalB pos
    (vec (n/w*w+5) (B+(n/w*w+5)) (n+B+1+2*(n/w-1)) (n+B))
    (vec (n/w*w+5) (B+(n/w*w+5)) (n+B+1+2*(n/w-1)+1) (n+B)) _ (encCircuit (circ w n B))
    (eff_final _ _ _ _).1 (by rw [(eff_final _ _ _ _).2, output_eq])
    (vec_le _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
  exact ⟨_, _, pre.trans _ _ _ (mid.trans _ _ _ fin)⟩

end DoublyEffIP.D7.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartT
open DoublyEffIP DoublyEffIP.Supplement
variable {w : ℕ}
variable (hw : 0 < w)
variable (x : List Bool)
variable (s : ℕ)
variable (n B : ℕ)
variable (M : ℕ) (hM : M.size + 1 ≤ s) (hMn : 2 * (n + B) + 16 ≤ M)
include hM hMn
omit hM hMn
/-- A log-space transducer generates `circ w`. -/
theorem uniform_circ (w : ℕ) (hw : 6 ≤ w) :
    ∃ (T : Transducer) (c : ℕ), ∀ n B : ℕ,
      T.ComputesWithin (implShape n B) (encCircuit (circ w n B)) (c * (Nat.log 2 (n + B + 2) + 1)) := by
  have hw0 : 0 < w := by omega
  refine ⟨PartT.T hw0, 5, fun n B => ?_⟩
  set s := 5 * (Nat.log 2 (n + B + 2) + 1) with hs
  set M := 2 * (n + B) + 16 with hMdef
  have hM : M.size + 1 ≤ s := by
    have h1 : M.size ≤ Nat.log 2 (n+B+2) + 4 := by
      rw [Nat.size_le]
      have h2 : n+B+2 < 2 ^ (Nat.log 2 (n+B+2) + 1) := Nat.lt_pow_succ_log_self (by omega) _
      have h3 : 2 ^ (Nat.log 2 (n+B+2) + 4) = 8 * 2 ^ (Nat.log 2 (n+B+2) + 1) := by
        rw [pow_add, pow_add]; ring
      omega
    omega
  have hs1 : 1 ≤ s := by omega
  obtain ⟨pos, V, go⟩ := go_all hw0 s n B M hM le_rfl (by omega)
  -- the initial step
  have hinit : (PartT.T hw0).init = C hw0 (.ctl .start) 0 (fun _ => none) 0 1 [] := rfl
  set f0 : ℕ → Option Cell :=
    Function.update (fun _ => none) 0 (some (true, fun _ => none)) with hf0
  have r0 : Reaches hw0 (implShape n B) s (PartT.T hw0).init (C hw0 (.ctl .scanN) 1 f0 0 1 []) := by
    rw [hinit]
    exact reach_stay hw0 _ s _ _ 0 1 (fun _ => none) 0 1 [] [] _ .right none rfl (by omega) hs1
      rfl (mv_right n B 0 (by omega)) rfl
  have g0 : Good s (vec 0 0 0 0) f0 1 := by
    refine ⟨fun j => ?_, fun j hj => ?_, by omega, hs1⟩
    · have hv : ∀ k : Fin 4, vec 0 0 0 0 k = 0 := fun k => by fin_cases k <;> rfl
      by_cases h : j = 0
      · subst h
        simp [hf0, dec, cellOf, hv]
      · rw [hf0, Function.update_of_ne h]
        simp [dec, cellOf, h, hv]
    · rw [hf0, Function.update_of_ne (by omega)]
  obtain ⟨f, len, g, r⟩ := go f0 1 g0
  obtain ⟨t, et, st⟩ := r0.trans _ _ _ r
  have hhalt : ∀ u, ((PartT.T hw0).step (implShape n B))^[u]
      (C hw0 (.ctl .halt) pos f 0 len (encCircuit (circ w n B)))
      = C hw0 (.ctl .halt) pos f 0 len (encCircuit (circ w n B)) := by
    intro u
    exact Function.iterate_fixed rfl u
  refine ⟨⟨t, ?_, ?_⟩, fun u => ?_⟩
  · unfold Transducer.run
    rw [et]; rfl
  · unfold Transducer.run
    rw [et]; rfl
  · unfold Transducer.run
    rcases le_or_gt u t with h | h
    · exact st u h
    · obtain ⟨d, rfl⟩ : ∃ d, u = d + t := ⟨u - t, by omega⟩
      rw [Function.iterate_add_apply, et, hhalt, C_space _ _ _ _ _ _ _ g.2.2.1]
      exact g.2.2.2

end DoublyEffIP.D7.PartT
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7
open DoublyEffIP DoublyEffIP.Supplement
alias uniform_circ := DoublyEffIP.D7.PartT.uniform_circ

end DoublyEffIP.D7
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartM
open DoublyEffIP DoublyEffIP.Supplement
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
/-! ### Self-delimiting codes -/
lemma frame_prefix : ∀ (a b r s : List Bool), Encoding.frame a ++ r = Encoding.frame b ++ s →
    a = b ∧ r = s := by
  intro a
  induction a with
  | nil =>
    intro b r s h
    cases b with
    | nil => simpa [Encoding.frame] using h
    | cons y ys => simp [Encoding.frame] at h
  | cons x xs ih =>
    intro b r s h
    cases b with
    | nil => simp [Encoding.frame] at h
    | cons y ys =>
      have h' : x = y ∧ Encoding.frame xs ++ r = Encoding.frame ys ++ s := by
        simpa [Encoding.frame] using h
      obtain ⟨h1, h2⟩ := ih _ _ _ h'.2
      exact ⟨by rw [h'.1, h1], h2⟩

lemma toNat_bits (n : ℕ) : BinaryArithmetic.toNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [BinaryArithmetic.toNat]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    simp only [BinaryArithmetic.toNat, ih, Nat.bit_val, BinaryArithmetic.bitVal]
    cases b <;> simp <;> omega

lemma toNat_countWord (n : ℕ) : BinaryArithmetic.toNat (countWord n) = n := by
  unfold countWord
  split
  · next h => simp [h, BinaryArithmetic.toNat, BinaryArithmetic.bitVal]
  · exact toNat_bits n

lemma encBin_prefix (m n : ℕ) (r s : List Bool) (h : encBin m ++ r = encBin n ++ s) :
    m = n ∧ r = s := by
  obtain ⟨h1, h2⟩ := frame_prefix _ _ _ _ h
  refine ⟨?_, h2⟩
  have := congrArg BinaryArithmetic.toNat h1
  rwa [toNat_countWord, toNat_countWord] at this

lemma encGate_inj (g g' : Gate) (h : encGate g = encGate g') : g = g' := by
  have key : ∀ (m n : ℕ) (r s : List Bool), encBin m ++ r = encBin n ++ s → m = n ∧ r = s :=
    encBin_prefix
  cases g with
  | add i j =>
    cases g' with
    | add i' j' =>
      simp only [encGate, List.append_assoc] at h
      obtain ⟨-, h⟩ := key _ _ _ _ h
      obtain ⟨hi, h⟩ := key _ _ _ _ h
      have hj := key j j' [] [] (by rw [h])
      rw [hi, hj.1]
    | mul i' j' =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key _ _ _ _ h).1 (by decide)
    | const b =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key _ _ _ _ h).1 (by decide)
    | gen =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key 0 3 _ [] (by rw [h, List.append_nil])).1 (by decide)
  | mul i j =>
    cases g' with
    | add i' j' =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key _ _ _ _ h).1 (by decide)
    | mul i' j' =>
      simp only [encGate, List.append_assoc] at h
      obtain ⟨-, h⟩ := key _ _ _ _ h
      obtain ⟨hi, h⟩ := key _ _ _ _ h
      have hj := key j j' [] [] (by rw [h])
      rw [hi, hj.1]
    | const b =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key _ _ _ _ h).1 (by decide)
    | gen =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key 1 3 _ [] (by rw [h, List.append_nil])).1 (by decide)
  | const b =>
    cases g' with
    | add i' j' =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key _ _ _ _ h).1 (by decide)
    | mul i' j' =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key _ _ _ _ h).1 (by decide)
    | const b' =>
      simp only [encGate] at h
      obtain ⟨-, h⟩ := key _ _ _ _ h
      simp only [List.cons.injEq, and_true] at h
      rw [h]
    | gen =>
      simp only [encGate] at h
      exact absurd (key 2 3 _ [] (by rw [h, List.append_nil])).1 (by decide)
  | gen =>
    cases g' with
    | add i' j' =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key 3 0 [] _ (by rw [← h, List.append_nil])).1 (by decide)
    | mul i' j' =>
      simp only [encGate, List.append_assoc] at h
      exact absurd (key 3 1 [] _ (by rw [← h, List.append_nil])).1 (by decide)
    | const b' =>
      simp only [encGate] at h
      exact absurd (key 3 2 [] _ (by rw [← h, List.append_nil])).1 (by decide)
    | gen => rfl

lemma encodeList_prefix {α : Type*} (enc : α → List Bool)
    (henc : ∀ a b, enc a = enc b → a = b) : ∀ (l l' : List α) (r s : List Bool),
    Encoding.encodeList enc l ++ r = Encoding.encodeList enc l' ++ s → l = l' ∧ r = s := by
  intro l
  induction l with
  | nil =>
    intro l' r s h
    cases l' with
    | nil => simpa [Encoding.encodeList] using h
    | cons y ys => simp [Encoding.encodeList] at h
  | cons x xs ih =>
    intro l' r s h
    cases l' with
    | nil => simp [Encoding.encodeList] at h
    | cons y ys =>
      simp only [Encoding.encodeList, List.cons_append, List.cons.injEq, true_and,
        List.append_assoc] at h
      obtain ⟨h1, h2⟩ := frame_prefix _ _ _ _ h
      obtain ⟨h3, h4⟩ := ih _ _ _ h2
      exact ⟨by rw [henc _ _ h1, h3], h4⟩

lemma encCircuit_inj (C C' : Circuit) (h : encCircuit C = encCircuit C') : C = C' := by
  unfold encCircuit at h
  obtain ⟨h1, h2⟩ := encodeList_prefix encGate encGate_inj _ _ _ _ h
  have hb : ∀ a b : ℕ, encBin a = encBin b → a = b := fun a b hab =>
    (encBin_prefix a b [] [] (by rw [hab])).1
  have h3 := (encodeList_prefix encBin hb C.outputs C'.outputs [] [] (by rw [h2])).1
  cases C
  cases C'
  simp_all

/-! ### Determinism -/
lemma run_halted (T : Transducer) (x : List Bool) (t j : ℕ)
    (h : T.halting (T.run x t).state = true) : T.run x (t + j) = T.run x t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have : T.run x (t + (j + 1)) = T.step x (T.run x (t + j)) := by
      simp only [Transducer.run, ← add_assoc, Function.iterate_succ_apply']
    rw [this, ih]
    simp [Transducer.step, h]

lemma computes_det (T : Transducer) (x y y' : List Bool) (s s' : ℕ)
    (h : T.ComputesWithin x y s) (h' : T.ComputesWithin x y' s') : y = y' := by
  obtain ⟨⟨t, ht, ho⟩, -⟩ := h
  obtain ⟨⟨t', ht', ho'⟩, -⟩ := h'
  have h1 := run_halted T x t t' ht
  have h2 := run_halted T x t' t ht'
  rw [add_comm] at h2
  rw [← ho, ← ho', ← h1, h2]

lemma isImpl_det (T : Transducer) (sh : List Bool) (C C' : Circuit)
    (h : IsImpl T sh C) (h' : IsImpl T sh C') : C = C' := by
  obtain ⟨s, h⟩ := h
  obtain ⟨s', h'⟩ := h'
  exact encCircuit_inj _ _ (computes_det _ _ _ _ _ _ h h')

lemma trace_det {α : Type*} (f : α → Option α) : ∀ (n m : ℕ) (a b c : α),
    Trace f n a b → Trace f m a c → f b = none → f c = none → n = m ∧ b = c := by
  intro n
  induction n with
  | zero =>
    intro m a b c h h' hb hc
    cases h
    cases h' with
    | refl => exact ⟨rfl, rfl⟩
    | cons hs _ => rw [hb] at hs; cases hs
  | succ n ih =>
    intro m a b c h h' hb hc
    cases h with
    | cons hs ht =>
      cases h' with
      | refl => rw [hc] at hs; cases hs
      | cons hs' ht' =>
        rw [hs] at hs'
        cases hs'
        obtain ⟨h1, h2⟩ := ih _ _ _ _ ht ht' hb hc
        exact ⟨by rw [h1], h2⟩

lemma halted_none (M : PrimitiveMachine) (c : LocatedCfg M)
    (h : ∃ b : Bool, c.config.state = Sum.inl b) : locatedStep M c = none := by
  obtain ⟨b, hb⟩ := h
  simp [locatedStep, PrimitiveMachine.step, hb]

lemma haltsAt_det (M : PrimitiveMachine) (u : List Bool) (t t' : ℕ) (f f' : LocatedCfg M)
    (h : HaltsAt M u t f) (h' : HaltsAt M u t' f') : t = t' ∧ f = f' :=
  trace_det _ _ _ _ _ _ h.1 h'.1 (halted_none M _ h.2) (halted_none M _ h'.2)

lemma mk1_nth_nat (y : List Bool) (n : ℕ) :
    (Turing.Tape.mk₁ (y.map some)).nth (n : ℤ) = y[n]? := by
  have h : (Turing.Tape.mk₁ (y.map some)).nth (n : ℤ) = (y.map some).getI n := by
    simp [Turing.Tape.mk₁, Turing.Tape.mk₂]
  rw [h]
  by_cases hn : n < y.length
  · rw [List.getI_eq_getElem _ (by simpa using hn)]
    simp [hn]
  · rw [List.getI_eq_default _ (by simpa using not_lt.1 hn),
      List.getElem?_eq_none (not_lt.1 hn)]
    rfl

lemma mk1_inj (y y' : List Bool)
    (h : Turing.Tape.mk₁ (y.map some) = Turing.Tape.mk₁ (y'.map some)) : y = y' := by
  apply List.ext_getElem?
  intro n
  rw [← mk1_nth_nat, ← mk1_nth_nat, h]

lemma outputs_det (M : PrimitiveMachine) (out : Fin M.tapeCount) (u y y' : List Bool)
    (h : Outputs M out u y) (h' : Outputs M out u y') : y = y' := by
  obtain ⟨t, f, hh, -, ho⟩ := h
  obtain ⟨t', f', hh', -, ho'⟩ := h'
  obtain ⟨-, rfl⟩ := haltsAt_det _ _ _ _ _ _ hh hh'
  exact mk1_inj _ _ (ho.symm.trans ho')

lemma computesIn_det (M : PrimitiveMachine) (out : Fin M.tapeCount) (u y y' : List Bool)
    (t t' : ℕ) (h : ComputesIn M out u y t) (h' : ComputesIn M out u y' t') : y = y' := by
  obtain ⟨f, hh, ho⟩ := h
  obtain ⟨f', hh', ho'⟩ := h'
  obtain ⟨-, rfl⟩ := haltsAt_det _ _ _ _ _ _ hh hh'
  exact mk1_inj _ _ (ho.symm.trans ho')

/-! ### Blindness of a short run -/
structure Inv (M : PrimitiveMachine) (u : List Bool) (N n : ℕ) (c c' : M.Cfg) (p : ℤ) :
    Prop where
  lo : -(n : ℤ) ≤ p
  hi : p ≤ (n : ℤ)
  state : c.state = c'.state
  other : ∀ i, i ≠ M.inputTape → c.tapes i = c'.tapes i
  agree : ∀ z : ℤ, p + z < (N : ℤ) → (c.tapes M.inputTape).nth z = (c'.tapes M.inputTape).nth z
  far : ∀ z : ℤ, (n : ℤ) < p + z →
    (c.tapes M.inputTape).nth z = (Turing.Tape.mk₁ (u.map some)).nth (p + z)

lemma inv_mono (M : PrimitiveMachine) (u : List Bool) (N n : ℕ) (c c' d d' : M.Cfg) (p : ℤ)
    (I : Inv M u N n c c' p) (hs : d.state = d'.state)
    (hd : d.tapes = c.tapes) (hd' : d'.tapes = c'.tapes) :
    Inv M u N (n + 1) d d' p := by
  have h1 := I.lo
  have h2 := I.hi
  refine ⟨by push_cast; omega, by push_cast; omega, hs, ?_, ?_, ?_⟩
  · intro i hi; rw [hd, hd']; exact I.other i hi
  · intro z hz; rw [hd, hd']; exact I.agree z hz
  · intro z hz; rw [hd]; exact I.far z (by push_cast at hz; omega)

lemma inv_step (M : PrimitiveMachine) (u : List Bool) (N n : ℕ) (hn : n < N)
    (c c' d : M.Cfg) (p : ℤ) (I : Inv M u N n c c' p) (hs : M.step c = some d) :
    ∃ d' p', M.step c' = some d' ∧ Inv M u N (n + 1) d d' p' := by
  have hlo := I.lo
  have hhi := I.hi
  unfold PrimitiveMachine.step at hs ⊢
  rw [← I.state]
  cases hc : c.state with
  | inl b => rw [hc] at hs; simp at hs
  | inr q =>
    rw [hc] at hs
    simp only at hs ⊢
    have hhead : (c'.tapes (M.scan q)).head = (c.tapes (M.scan q)).head := by
      by_cases h : M.scan q = M.inputTape
      · rw [h]
        have := I.agree 0 (by omega)
        simpa using this.symm
      · rw [I.other _ h]
    rw [hhead]
    cases htr : M.transition q (c.tapes (M.scan q)).head with
    | inl ans =>
      rw [htr] at hs
      simp only [Option.some.injEq] at hs ⊢
      subst hs
      exact ⟨_, p, rfl, inv_mono M u N n c c' _ _ p I rfl rfl rfl⟩
    | inr qa =>
      obtain ⟨q', act⟩ := qa
      rw [htr] at hs
      simp only [Option.some.injEq] at hs ⊢
      subst hs
      by_cases h : M.scan q = M.inputTape
      swap
      · refine ⟨_, p, rfl, by push_cast; omega, by push_cast; omega, rfl, ?_, ?_, ?_⟩
        · intro i hi
          simp only [Function.update_apply]
          split
          · rw [I.other _ h]
          · exact I.other i hi
        · intro z hz
          simp only [Function.update_of_ne (Ne.symm h)]
          exact I.agree z hz
        · intro z hz
          simp only [Function.update_of_ne (Ne.symm h)]
          exact I.far z (by push_cast at hz; omega)
      · cases act with
        | move dir =>
          cases dir with
          | left =>
            refine ⟨_, p - 1, rfl, by push_cast; omega, by push_cast; omega, rfl, ?_, ?_, ?_⟩
            · intro i hi
              simp only [h, Function.update_of_ne hi]
              exact I.other i hi
            · intro z hz
              simp only [h, Function.update_self, Turing.Tape.move_left_nth]
              exact I.agree _ (by omega)
            · intro z hz
              simp only [h, Function.update_self, Turing.Tape.move_left_nth]
              rw [I.far (z - 1) (by push_cast at hz; omega)]
              congr 1
              omega
          | right =>
            refine ⟨_, p + 1, rfl, by push_cast; omega, by push_cast; omega, rfl, ?_, ?_, ?_⟩
            · intro i hi
              simp only [h, Function.update_of_ne hi]
              exact I.other i hi
            · intro z hz
              simp only [h, Function.update_self, Turing.Tape.move_right_nth]
              exact I.agree _ (by omega)
            · intro z hz
              simp only [h, Function.update_self, Turing.Tape.move_right_nth]
              rw [I.far (z + 1) (by push_cast at hz; omega)]
              congr 1
              omega
        | write sym =>
          refine ⟨_, p, rfl, by push_cast; omega, by push_cast; omega, rfl, ?_, ?_, ?_⟩
          · intro i hi
            simp only [h, Function.update_of_ne hi]
            exact I.other i hi
          · intro z hz
            simp only [h, Function.update_self, Turing.Tape.write_nth]
            split
            · rfl
            · exact I.agree z hz
          · intro z hz
            simp only [h, Function.update_self, Turing.Tape.write_nth]
            have hz0 : z ≠ 0 := by push_cast at hz; omega
            rw [if_neg hz0]
            exact I.far z (by push_cast at hz; omega)

lemma monitor_config {M : PrimitiveMachine} (c : LocatedCfg M) (cfg : M.Cfg) :
    (c.monitor cfg).config = cfg := by
  unfold LocatedCfg.monitor
  cases h : c.config.state with
  | inl b => rfl
  | inr q =>
    simp only [Sum.elim_inr]
    cases h' : M.transition q (c.config.tapes (M.scan q)).head with
    | inl b => rfl
    | inr x => rfl

lemma inv_trace (M : PrimitiveMachine) (u : List Bool) (N : ℕ) :
    ∀ (t n : ℕ), n + t < N → ∀ (a b a' : LocatedCfg M) (p : ℤ),
    Trace (locatedStep M) t a b → Inv M u N n a.config a'.config p →
    ∃ b' p', Trace (locatedStep M) t a' b' ∧ Inv M u N (n + t) b.config b'.config p' := by
  intro t
  induction t with
  | zero =>
    intro n _ a b a' p h I
    cases h
    exact ⟨a', p, Trace.refl _, I⟩
  | succ t ih =>
    intro n hn a b a' p h I
    cases h with
    | @cons _ _ m _ hs ht =>
      unfold locatedStep at hs
      rw [Option.map_eq_some_iff] at hs
      obtain ⟨d, hd, hm⟩ := hs
      obtain ⟨d', p', hd', I'⟩ := inv_step M u N n (by omega) _ _ _ p I hd
      have I'' : Inv M u N (n + 1) m.config (a'.monitor d').config p' := by
        rw [← hm, monitor_config, monitor_config]; exact I'
      obtain ⟨b', p'', hb, Ib⟩ := ih (n + 1) (by omega) _ _ _ p' ht I''
      refine ⟨b', p'', Trace.cons (b := a'.monitor d') ?_ hb, ?_⟩
      · simp [locatedStep, hd']
      · have e : n + (t + 1) = n + 1 + t := by omega
        rw [e]; exact Ib

lemma blind (M : PrimitiveMachine) (out : Fin M.tapeCount) (pre s s' y : List Bool) (t : ℕ)
    (ht : t + y.length + 2 < pre.length)
    (h : ComputesIn M out (pre ++ s) y t) : ComputesIn M out (pre ++ s') y t := by
  obtain ⟨f, ⟨htr, b, hb⟩, ho⟩ := h
  have I0 : Inv M (pre ++ s) pre.length 0 (locatedInit M (pre ++ s)).config
      (locatedInit M (pre ++ s')).config 0 := by
    refine ⟨by simp, by simp, rfl, ?_, ?_, ?_⟩
    · intro i hi
      simp [locatedInit, PrimitiveMachine.init, hi]
    · intro z hz
      simp only [locatedInit, PrimitiveMachine.init, if_true]
      cases z with
      | ofNat k =>
        have hk : k < pre.length := by simp at hz; omega
        change (Turing.Tape.mk₁ _).nth (k : ℤ) = (Turing.Tape.mk₁ _).nth (k : ℤ)
        rw [mk1_nth_nat, mk1_nth_nat, List.getElem?_append_left hk,
          List.getElem?_append_left hk]
      | negSucc k => rfl
    · intro z _
      simp [locatedInit, PrimitiveMachine.init]
  obtain ⟨f', p, htr', I⟩ := inv_trace M (pre ++ s) pre.length t 0 (by omega) _ _ _ 0 htr I0
  rw [zero_add] at I
  refine ⟨f', ⟨htr', b, by rw [← I.state]; exact hb⟩, ?_⟩
  by_cases hout : out = M.inputTape
  · exfalso
    have hlo := I.lo
    have hhi := I.hi
    have h1 := I.far ((pre.length - 1 : ℕ) - p) (by omega)
    rw [← hout, ho] at h1
    have e1 : p + (((pre.length - 1 : ℕ) : ℤ) - p) = ((pre.length - 1 : ℕ) : ℤ) := by omega
    have e2 : (((pre.length - 1 : ℕ) : ℤ) - p)
        = (((((pre.length - 1 : ℕ) : ℤ) - p).toNat : ℕ) : ℤ) := by omega
    rw [e1, e2, mk1_nth_nat, mk1_nth_nat] at h1
    rw [List.getElem?_eq_none (by omega), List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega)] at h1
    cases h1
  · rw [← I.other out hout]; exact ho

end DoublyEffIP.D7.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartM
open DoublyEffIP DoublyEffIP.Supplement
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
variable {R : Type*} [CommRing R]
/-! ### The circuit family -/
def gateVal (α : R) (vs : List R) : Gate → R
  | .add i j => vs.getD i 0 + vs.getD j 0
  | .mul i j => vs.getD i 0 * vs.getD j 0
  | .const b => if b then 1 else 0
  | .gen => α

def vals (α : R) (gs : List Gate) (inp : List R) : List R :=
  gs.foldl (fun vs g => vs ++ [gateVal α vs g]) inp

lemma evalCircuit_eq (α : R) (C : Circuit) (inp : List R) :
    evalCircuit α C inp = C.outputs.map fun o => (vals α C.gates inp).getD o 0 := by
  have h : (fun (vs : List R) (g : Gate) => vs ++ [match g with
      | .add i j => vs.getD i 0 + vs.getD j 0
      | .mul i j => vs.getD i 0 * vs.getD j 0
      | .const b => if b then 1 else 0
      | .gen => α]) = fun vs g => vs ++ [gateVal α vs g] := by
    funext vs g
    cases g <;> rfl
  unfold evalCircuit vals
  rw [← h]
  rfl

end DoublyEffIP.D7.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartM
open DoublyEffIP DoublyEffIP.Supplement
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
def depVal (ds : List ℕ) : Gate → ℕ
  | .add i j => max (ds.getD i 0) (ds.getD j 0) + 1
  | .mul i j => max (ds.getD i 0) (ds.getD j 0) + 1
  | _ => 0

def deps (gs : List Gate) (ds : List ℕ) : List ℕ :=
  gs.foldl (fun ds g => ds ++ [depVal ds g]) ds

lemma circuitDepth_eq (n : ℕ) (C : Circuit) :
    circuitDepth n C
      = C.outputs.foldl (fun m o => max m ((deps C.gates (List.replicate n 0)).getD o 0)) 0 := by
  have h : (fun (ds : List ℕ) (g : Gate) => ds ++ [match g with
      | .add i j => max (ds.getD i 0) (ds.getD j 0) + 1
      | .mul i j => max (ds.getD i 0) (ds.getD j 0) + 1
      | _ => 0]) = fun ds g => ds ++ [depVal ds g] := by
    funext ds g
    cases g <;> rfl
  unfold circuitDepth deps
  rw [← h]
  rfl

end DoublyEffIP.D7.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartM
open DoublyEffIP DoublyEffIP.Supplement
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
variable {α β : Type*} (f : List α → β → α)
def app (gs : List β) (l : List α) : List α := gs.foldl (fun vs g => vs ++ [f vs g]) l

lemma app_append (gs hs : List β) (l : List α) : app f (gs ++ hs) l = app f hs (app f gs l) := by
  simp [app, List.foldl_append]

lemma app_length (gs : List β) : ∀ l : List α, (app f gs l).length = l.length + gs.length := by
  induction gs with
  | nil => intro l; rfl
  | cons g gs ih =>
    intro l
    change (app f gs (l ++ [f l g])).length = _
    rw [ih]; simp; omega

lemma app_getD_lt (d : α) (gs : List β) : ∀ (l : List α) (i : ℕ), i < l.length →
    (app f gs l).getD i d = l.getD i d := by
  induction gs with
  | nil => intro l i _; rfl
  | cons g gs ih =>
    intro l i hi
    change (app f gs (l ++ [f l g])).getD i d = _
    rw [ih _ _ (by simp; omega), List.getD_append _ _ _ _ hi]

lemma app_getD_gate (d : α) (gs : List β) (l : List α) (m : ℕ) (hm : m < gs.length) :
    (app f gs l).getD (l.length + m) d = f (app f (gs.take m) l) gs[m] := by
  have h : gs = gs.take m ++ ([gs[m]] ++ gs.drop (m + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hm, List.take_append_drop]
  conv_lhs => rw [h, app_append, app_append]
  have hlen : (app f (gs.take m) l).length = l.length + m := by
    rw [app_length, List.length_take]; omega
  rw [app_getD_lt _ _ _ _ _ (by rw [app_length]; simp [hlen])]
  change (app f (gs.take m) l ++ [f (app f (gs.take m) l) gs[m]]).getD (l.length + m) d = _
  rw [List.getD_append_right _ _ _ _ (by omega), hlen]
  simp

/-- A value read from a wire below the current length is the final value of that wire. -/
lemma app_take_getD (d : α) (gs : List β) (l : List α) (m i : ℕ) (hm : m ≤ gs.length)
    (hi : i < l.length + m) :
    (app f (gs.take m) l).getD i d = (app f gs l).getD i d := by
  conv_rhs => rw [← List.take_append_drop m gs, app_append]
  exact (app_getD_lt _ _ _ _ _ (by rw [app_length, List.length_take]; omega)).symm

end DoublyEffIP.D7.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartM
open DoublyEffIP DoublyEffIP.Supplement
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
variable (w n B : ℕ)
lemma circ_length (hk : 1 ≤ n / w) : (circ w n B).gates.length = 2 * (n / w) + 1 := by
  simp [circ]; omega

lemma circ_get_zero (h : 0 < (circ w n B).gates.length) :
    (circ w n B).gates[0] = Gate.const true := by
  simp [circ]

lemma circ_get_leaf (i : ℕ) (hi : i < n / w) (h : 1 + i < (circ w n B).gates.length) :
    (circ w n B).gates[1 + i] = Gate.add (i * w + 5) (B + (i * w + 5)) := by
  simp only [circ]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by simp)]
  simp

lemma circ_get_mul (j : ℕ) (hj : j < n / w - 1)
    (h : 1 + (n / w) + j < (circ w n B).gates.length) :
    (circ w n B).gates[1 + (n / w) + j]
      = Gate.mul (n + B + 1 + 2 * j) (n + B + 2 + 2 * j) := by
  simp only [circ]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
  simp [Nat.add_comm 1 (n / w)]

lemma circ_get_last (hk : 1 ≤ n / w) (h : 2 * (n / w) < (circ w n B).gates.length) :
    (circ w n B).gates[2 * (n / w)]
      = Gate.add (n + B + 1 + 2 * (n / w - 1)) (n + B) := by
  simp only [circ]
  rw [List.getElem_append_right (by simp; omega)]
  have : 2 * (n / w) - ([Gate.const true]
      ++ (List.range (n / w)).map (fun i => Gate.add (i * w + 5) (B + (i * w + 5)))
      ++ (List.range (n / w - 1)).map
        (fun j => Gate.mul (n + B + 1 + 2 * j) (n + B + 2 + 2 * j))).length = 0 := by
    simp; omega
  simp only [this, List.getElem_cons_zero]

end DoublyEffIP.D7.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartM
open DoublyEffIP DoublyEffIP.Supplement
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
lemma prod_tree {R : Type*} [CommMonoid R] (k : ℕ) (V : ℕ → R)
    (hmul : ∀ j < k - 1, V (k + j) = V (2 * j) * V (2 * j + 1)) (hk : 1 ≤ k) :
    V (2 * k - 2) = ∏ i ∈ Finset.range k, V i := by
  have h : ∀ j ≤ k - 1, ∏ i ∈ Finset.Ico (2 * j) (k + j), V i = ∏ i ∈ Finset.range k, V i := by
    intro j
    induction j with
    | zero => intro _; rw [mul_zero, add_zero, Finset.range_eq_Ico]
    | succ j ih =>
      intro hj
      rw [← ih (by omega)]
      rw [Finset.prod_eq_prod_Ico_succ_bot (show 2 * j < k + j by omega),
        Finset.prod_eq_prod_Ico_succ_bot (show 2 * j + 1 < k + j by omega),
        show k + (j + 1) = k + j + 1 by omega,
        Finset.prod_Ico_succ_top (show 2 * (j + 1) ≤ k + j by omega),
        hmul j (by omega), show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
      ac_rfl
  have := h (k - 1) le_rfl
  rw [show 2 * (k - 1) = 2 * k - 2 by omega, show k + (k - 1) = 2 * k - 2 + 1 by omega,
    Finset.prod_Ico_succ_top le_rfl] at this
  simpa using this

lemma circ_eval {R : Type*} [CommRing R] (α : R) (w k B : ℕ) (hw : 6 ≤ w) (hk : 1 ≤ k)
    (inp : List R) (hinp : inp.length = k * w + B) :
    evalCircuit α (circ w (k * w) B) inp
      = [(∏ i ∈ Finset.range k, (inp.getD (i * w + 5) 0 + inp.getD (B + (i * w + 5)) 0)) + 1] := by
  have hdiv : k * w / w = k := Nat.mul_div_cancel _ (by omega)
  have hlen : (circ w (k * w) B).gates.length = 2 * k + 1 := by
    rw [circ_length _ _ _ (by omega), hdiv]
  set gs := (circ w (k * w) B).gates with hgs
  set F := app (gateVal α) gs inp with hF
  have hgate : ∀ m (hm : m < gs.length),
      F.getD (inp.length + m) 0 = gateVal α (app (gateVal α) (gs.take m) inp) gs[m] :=
    fun m hm => app_getD_gate _ _ _ _ _ hm
  have hprev : ∀ m i, m ≤ gs.length → i < inp.length + m →
      (app (gateVal α) (gs.take m) inp).getD i 0 = F.getD i 0 :=
    fun m i hm hi => app_take_getD _ _ _ _ _ _ hm hi
  have hxw : ∀ i < k, i * w + 5 < k * w := by
    intro i hi
    have : (i + 1) * w ≤ k * w := Nat.mul_le_mul_right _ hi
    rw [add_mul] at this; omega
  have h0 : F.getD (k * w + B) 0 = 1 := by
    have := hgate 0 (by omega)
    rw [add_zero, hinp] at this
    rw [this]
    simp only [hgs, circ_get_zero]
    rfl
  set V : ℕ → R := fun i => F.getD (k * w + B + 1 + i) 0 with hV
  have hleaf : ∀ i < k, V i = inp.getD (i * w + 5) 0 + inp.getD (B + (i * w + 5)) 0 := by
    intro i hi
    have hm : 1 + i < gs.length := by omega
    have := hgate (1 + i) hm
    rw [show inp.length + (1 + i) = k * w + B + 1 + i by omega] at this
    change F.getD (k * w + B + 1 + i) 0 = _
    rw [this]
    have hg : gs[1 + i] = Gate.add (i * w + 5) (B + (i * w + 5)) :=
      circ_get_leaf _ _ _ i (by omega) hm
    rw [hg]
    have := hxw i hi
    simp only [gateVal]
    rw [app_take_getD _ _ _ _ _ _ hm.le (by omega), app_take_getD _ _ _ _ _ _ hm.le (by omega),
      app_getD_lt _ _ _ _ _ (by omega), app_getD_lt _ _ _ _ _ (by omega)]
  have hmul : ∀ j < k - 1, V (k + j) = V (2 * j) * V (2 * j + 1) := by
    intro j hj
    have hm : 1 + k + j < gs.length := by omega
    have := hgate (1 + k + j) hm
    rw [show inp.length + (1 + k + j) = k * w + B + 1 + (k + j) by omega] at this
    change F.getD (k * w + B + 1 + (k + j)) 0 = _
    rw [this]
    have hg : gs[1 + k + j]
        = Gate.mul (k * w + B + 1 + 2 * j) (k * w + B + 2 + 2 * j) := by
      have := circ_get_mul w (k * w) B j (by omega) (by rw [hdiv]; exact hm)
      simpa only [hdiv] using this
    rw [hg]
    simp only [gateVal]
    rw [hprev _ _ hm.le (by omega), hprev _ _ hm.le (by omega)]
    change _ = F.getD (k * w + B + 1 + 2 * j) 0 * F.getD (k * w + B + 1 + (2 * j + 1)) 0
    rw [show k * w + B + 2 + 2 * j = k * w + B + 1 + (2 * j + 1) by omega]
  have hlast : F.getD (k * w + B + 2 * (k - 1) + 2) 0 = V (2 * k - 2) + 1 := by
    have hm : 2 * k < gs.length := by omega
    have := hgate (2 * k) hm
    rw [show inp.length + 2 * k = k * w + B + 2 * (k - 1) + 2 by omega] at this
    rw [this]
    have hg : gs[2 * k] = Gate.add (k * w + B + 1 + 2 * (k - 1)) (k * w + B) := by
      have := circ_get_last w (k * w) B (by omega) (by rw [hdiv]; exact hm)
      simpa only [hdiv] using this
    rw [hg]
    simp only [gateVal]
    rw [hprev _ _ hm.le (by omega), hprev _ _ hm.le (by omega), h0]
    rw [show k * w + B + 1 + 2 * (k - 1) = k * w + B + 1 + (2 * k - 2) by omega]
  rw [evalCircuit_eq]
  have ho : (circ w (k * w) B).outputs = [k * w + B + 2 * (k - 1) + 2] := by
    simp [circ, hdiv]
  rw [ho, List.map_singleton]
  change [F.getD (k * w + B + 2 * (k - 1) + 2) 0] = _
  rw [hlast, prod_tree k V hmul hk]
  congr 2
  exact Finset.prod_congr rfl fun i hi => hleaf i (Finset.mem_range.1 hi)

lemma circ_depth (w m B : ℕ) (hw : 6 ≤ w) :
    circuitDepth (2 ^ m * w + B) (circ w (2 ^ m * w) B) ≤ m + 2 := by
  set k := 2 ^ m with hk'
  have hk : 1 ≤ k := Nat.one_le_two_pow
  have hdiv : k * w / w = k := Nat.mul_div_cancel _ (by omega)
  have hlen : (circ w (k * w) B).gates.length = 2 * k + 1 := by
    rw [circ_length _ _ _ (by omega), hdiv]
  set gs := (circ w (k * w) B).gates with hgs
  set inp := List.replicate (k * w + B) (0 : ℕ) with hinp'
  have hinp : inp.length = k * w + B := by simp [hinp']
  set F := app depVal gs inp with hF
  have hgate : ∀ j (hj : j < gs.length),
      F.getD (inp.length + j) 0 = depVal (app depVal (gs.take j) inp) gs[j] :=
    fun j hj => app_getD_gate _ _ _ _ _ hj
  have hprev : ∀ j i, j ≤ gs.length → i < inp.length + j →
      (app depVal (gs.take j) inp).getD i 0 = F.getD i 0 :=
    fun j i hj hi => app_take_getD _ _ _ _ _ _ hj hi
  have hzero : ∀ i < k * w + B, inp.getD i 0 = 0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [hinp']
  have hxw : ∀ i < k, i * w + 5 < k * w := by
    intro i hi
    have : (i + 1) * w ≤ k * w := Nat.mul_le_mul_right _ hi
    rw [add_mul] at this; omega
  have h0 : F.getD (k * w + B) 0 = 0 := by
    have := hgate 0 (by omega)
    rw [add_zero, hinp] at this
    rw [this]
    simp only [hgs, circ_get_zero]
    rfl
  set V : ℕ → ℕ := fun i => F.getD (k * w + B + 1 + i) 0 with hV
  have hleaf : ∀ i < k, V i = 1 := by
    intro i hi
    have hj : 1 + i < gs.length := by omega
    have := hgate (1 + i) hj
    rw [show inp.length + (1 + i) = k * w + B + 1 + i by omega] at this
    change F.getD (k * w + B + 1 + i) 0 = _
    rw [this]
    have hg : gs[1 + i] = Gate.add (i * w + 5) (B + (i * w + 5)) :=
      circ_get_leaf _ _ _ i (by omega) hj
    rw [hg]
    have := hxw i hi
    simp only [depVal]
    rw [app_take_getD _ _ _ _ _ _ hj.le (by omega), app_take_getD _ _ _ _ _ _ hj.le (by omega),
      app_getD_lt _ _ _ _ _ (by omega), app_getD_lt _ _ _ _ _ (by omega),
      hzero _ (by omega), hzero _ (by omega)]
    rfl
  have hmul : ∀ j < k - 1, V (k + j) = max (V (2 * j)) (V (2 * j + 1)) + 1 := by
    intro j hj
    have hm : 1 + k + j < gs.length := by omega
    have := hgate (1 + k + j) hm
    rw [show inp.length + (1 + k + j) = k * w + B + 1 + (k + j) by omega] at this
    change F.getD (k * w + B + 1 + (k + j)) 0 = _
    rw [this]
    have hg : gs[1 + k + j]
        = Gate.mul (k * w + B + 1 + 2 * j) (k * w + B + 2 + 2 * j) := by
      have := circ_get_mul w (k * w) B j (by omega) (by rw [hdiv]; exact hm)
      simpa only [hdiv] using this
    rw [hg]
    simp only [depVal]
    rw [hprev _ _ hm.le (by omega), hprev _ _ hm.le (by omega)]
    change _ = max (F.getD (k * w + B + 1 + 2 * j) 0) (F.getD (k * w + B + 1 + (2 * j + 1)) 0) + 1
    rw [show k * w + B + 2 + 2 * j = k * w + B + 1 + (2 * j + 1) by omega]
  have hlev : ∀ i h, h ≤ m → i + 2 ^ (m - h) < 2 * k → V i ≤ h + 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro h hh hi
      by_cases hik : i < k
      · rw [hleaf i hik]; omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = k + j := ⟨i - k, by omega⟩
        have hpos : 1 ≤ 2 ^ (m - h) := Nat.one_le_two_pow
        cases h with
        | zero => simp only [Nat.sub_zero, ← hk'] at hi; omega
        | succ h =>
          have e : 2 ^ (m - h) = 2 * 2 ^ (m - (h + 1)) := by
            rw [← pow_succ']; congr 1; omega
          have hj : j < k - 1 := by omega
          rw [hmul j hj]
          have h1 := ih (2 * j) (by omega) h (by omega) (by omega)
          have h2 := ih (2 * j + 1) (by omega) h (by omega) (by omega)
          omega
  have hroot : V (2 * k - 2) ≤ m + 1 := by
    rcases eq_or_lt_of_le hk with h1 | h1
    · rw [hleaf _ (by omega)]; omega
    · exact hlev _ m le_rfl (by simp; omega)
  have hlast : F.getD (k * w + B + 2 * (k - 1) + 2) 0 ≤ m + 2 := by
    have hm : 2 * k < gs.length := by omega
    have := hgate (2 * k) hm
    rw [show inp.length + 2 * k = k * w + B + 2 * (k - 1) + 2 by omega] at this
    rw [this]
    have hg : gs[2 * k] = Gate.add (k * w + B + 1 + 2 * (k - 1)) (k * w + B) := by
      have := circ_get_last w (k * w) B (by omega) (by rw [hdiv]; exact hm)
      simpa only [hdiv] using this
    rw [hg]
    simp only [depVal]
    rw [hprev _ _ hm.le (by omega), hprev _ _ hm.le (by omega), h0]
    rw [show k * w + B + 1 + 2 * (k - 1) = k * w + B + 1 + (2 * k - 2) by omega]
    change max (V (2 * k - 2)) 0 + 1 ≤ m + 2
    omega
  rw [circuitDepth_eq]
  have ho : (circ w (k * w) B).outputs = [k * w + B + 2 * (k - 1) + 2] := by
    simp [circ, hdiv]
  rw [ho]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_max]
  exact hlast

/-! ### Degrees -/
open Polynomial in
lemma deg_app (gs : List Gate) : ∀ (vs : List (ZMod 2)[X]) (ds : List ℕ),
    vs.length = ds.length → (∀ i, (vs.getD i 0).natDegree ≤ 2 ^ ds.getD i 0) →
    ∀ i, ((app (gateVal (X : (ZMod 2)[X])) gs vs).getD i 0).natDegree
      ≤ 2 ^ (app depVal gs ds).getD i 0 := by
  induction gs with
  | nil => intro vs ds _ h i; exact h i
  | cons g gs ih =>
    intro vs ds hl h i
    change ((app (gateVal (X : (ZMod 2)[X])) gs (vs ++ [gateVal X vs g])).getD i 0).natDegree
      ≤ 2 ^ (app depVal gs (ds ++ [depVal ds g])).getD i 0
    apply ih
    · simp [hl]
    intro i
    rcases lt_trichotomy i vs.length with hi | hi | hi
    · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (hl ▸ hi)]
      exact h i
    · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega),
        show i - vs.length = 0 by omega, show i - ds.length = 0 by omega,
        List.getD_cons_zero, List.getD_cons_zero]
      have hmono : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b hab =>
        Nat.pow_le_pow_right (by omega) hab
      cases g with
      | add a b =>
        simp only [gateVal, depVal]
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (h a).trans (hmono _ _ (by omega))
        · exact (h b).trans (hmono _ _ (by omega))
      | mul a b =>
        simp only [gateVal, depVal]
        refine natDegree_mul_le.trans ?_
        rw [pow_succ, mul_two]
        exact add_le_add ((h a).trans (hmono _ _ (le_max_left _ _)))
          ((h b).trans (hmono _ _ (le_max_right _ _)))
      | const b =>
        cases b <;> simp [gateVal, depVal]
      | gen =>
        simp [gateVal, depVal]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp

lemma le_foldl_max (f : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ),
    a ≤ l.foldl (fun m o => max m (f o)) a ∧
    ∀ o ∈ l, f o ≤ l.foldl (fun m o => max m (f o)) a := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max a (f x))
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

open Polynomial in
lemma eval_deg (C : Circuit) (bs : List Bool) (N Dp : ℕ) (hN : bs.length = N)
    (hD : circuitDepth N C ≤ Dp) (q : (ZMod 2)[X])
    (hq : q ∈ evalCircuit (X : (ZMod 2)[X]) C (bitsIn _ bs)) : q.natDegree ≤ 2 ^ Dp := by
  rw [evalCircuit_eq, List.mem_map] at hq
  obtain ⟨o, ho, rfl⟩ := hq
  have h1 : ((vals (X : (ZMod 2)[X]) C.gates (bitsIn _ bs)).getD o 0).natDegree
      ≤ 2 ^ (deps C.gates (List.replicate N 0)).getD o 0 := by
    refine deg_app C.gates (bitsIn _ bs) (List.replicate N 0) (by simp [bitsIn, hN]) ?_ o
    intro i
    have : ((bitsIn (ZMod 2)[X] bs).getD i 0).natDegree = 0 := by
      rcases lt_or_ge i (bitsIn (ZMod 2)[X] bs).length with hi | hi
      · rw [List.getD_eq_getElem _ _ hi]
        simp only [bitsIn, List.getElem_map]
        split <;> simp
      · rw [List.getD_eq_default _ _ hi]; simp
    rw [this]; exact Nat.zero_le _
  refine h1.trans (Nat.pow_le_pow_right (by omega) (le_trans ?_ hD))
  rw [circuitDepth_eq]
  exact (le_foldl_max (fun o => (deps C.gates (List.replicate N 0)).getD o 0) C.outputs 0).2 o ho

end DoublyEffIP.D7.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartM
open DoublyEffIP DoublyEffIP.Supplement
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
lemma getD_map_hom (l : List R) (i : ℕ) : (l.map φ).getD i 0 = φ (l.getD i 0) := by
  rw [← map_zero φ, List.getD_map]

lemma vals_map (α : R) (gs : List Gate) : ∀ inp : List R,
    (vals α gs inp).map φ = vals (φ α) gs (inp.map φ) := by
  induction gs with
  | nil => intro inp; rfl
  | cons g gs ih =>
    intro inp
    change (vals α gs (inp ++ [gateVal α inp g])).map φ
      = vals (φ α) gs (inp.map φ ++ [gateVal (φ α) (inp.map φ) g])
    rw [ih, List.map_append, List.map_singleton]
    have : φ (gateVal α inp g) = gateVal (φ α) (inp.map φ) g := by
      cases g with
      | add i j => simp only [gateVal, getD_map_hom, map_add]
      | mul i j => simp only [gateVal, getD_map_hom, map_mul]
      | const b => cases b <;> simp [gateVal]
      | gen => rfl
    rw [this]

lemma eval_map (α : R) (C : Circuit) (inp : List R) :
    (evalCircuit α C inp).map φ = evalCircuit (φ α) C (inp.map φ) := by
  rw [evalCircuit_eq, evalCircuit_eq, ← vals_map, List.map_map]
  exact List.map_congr_left fun o _ => (getD_map_hom φ _ _).symm

lemma bitsIn_map (bs : List Bool) : (bitsIn R bs).map φ = bitsIn S bs := by
  unfold bitsIn
  rw [List.map_map]
  apply List.map_congr_left
  intro b _
  cases b <;> simp

end DoublyEffIP.D7.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7.PartM
open DoublyEffIP DoublyEffIP.Supplement
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open Polynomial in
lemma transport (P : AvgCaseTI.FieldPres) (hP : P.p = 2) :
    ∃ g : (ZMod 2)[X], g.Monic ∧ Irreducible g ∧ ∀ (C : Circuit) (bs : List Bool),
      (evalCircuit (AdjoinRoot.root P.f) C (bitsIn P.F bs) = [1] ↔
        (evalCircuit (X : (ZMod 2)[X]) C (bitsIn _ bs)).map (AdjoinRoot.mk g) = [1]) := by
  obtain ⟨p, hp, f, hm, hi⟩ := P
  change p = 2 at hP
  subst hP
  refine ⟨f, hm, hi, fun C bs => ?_⟩
  rw [eval_map, bitsIn_map, AdjoinRoot.mk_X]

open Polynomial in
lemma count_irr (R1 : (ZMod 2)[X]) (hR : R1 ≠ 0) (s : Finset (ZMod 2)[X])
    (hs : ∀ g ∈ s, g.Monic ∧ Irreducible g ∧ g ∣ R1) : s.card ≤ R1.natDegree := by
  have hdvd : ∏ g ∈ s, g ∣ R1 := by
    refine Finset.prod_dvd_of_coprime (fun a ha b hb hab => ?_) (fun g hg => (hs g hg).2.2)
    refine (hs a ha).2.1.coprime_iff_not_dvd.2 fun h => hab ?_
    exact eq_of_monic_of_associated (hs a ha).1 (hs b hb).1
      ((hs a ha).2.1.associated_of_dvd (hs b hb).2.1 h)
  have hdeg := natDegree_le_of_dvd hdvd hR
  rw [natDegree_prod _ _ (fun g hg => (hs g hg).1.ne_zero)] at hdeg
  refine le_trans ?_ hdeg
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun g hg => (hs g hg).2.1.natDegree_pos

/-! ### The machine and its batch strings -/
def M0 : PrimitiveMachine where
  tapeCount := 1
  stateCount := 1
  inputTape := 0
  start := 0
  scan _ := 0
  transition _ _ := Sum.inl true

def cc (b : Bool) : WinCfg M0 0 :=
  ⟨Sum.inl true, fun _ => (0 : Fin 1), fun _ _ => some b⟩

lemma winWidth_M0 : winWidth M0 0 = 6 := rfl

lemma step_cc (b : Bool) (n : ℕ) : (winStep M0 0)^[n] (cc b) = cc b :=
  Function.iterate_fixed rfl n

lemma winEnc_cc (b : Bool) : winEnc (cc b) = [false, true, false, true, true, b] := by
  cases b <;> rfl

lemma winEnc_length (c : WinCfg M0 0) : (winEnc c).length = 6 := by
  simp [winEnc, M0]

lemma winEnc_inj (c : WinCfg M0 0) (b : Bool) (h : winEnc c = winEnc (cc b)) : c = cc b := by
  rw [winEnc_cc] at h
  obtain ⟨st, hd, cl⟩ := c
  have hh : hd = fun _ => (0 : Fin 1) := funext fun i => Subsingleton.elim (α := Fin 1) _ _
  subst hh
  have hcl : cl = fun _ _ => cl (0 : Fin 1) (0 : Fin 1) := by
    funext i j
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hi, hj]
  generalize cl (0 : Fin 1) (0 : Fin 1) = o at hcl
  subst hcl
  rcases st with (_ | _) | q <;> rcases o with _ | v <;>
    simp [winEnc, M0, List.ofFn_succ] at h
  subst h
  rfl

lemma flatten_ofFn_length {α : Type*} (L : ℕ) : ∀ (k : ℕ) (f : Fin k → List α),
    (∀ i, (f i).length = L) → (List.ofFn f).flatten.length = k * L := by
  intro k
  induction k with
  | zero => intro f _; simp
  | succ k ih =>
    intro f h
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, h,
      ih _ (fun i => h _), add_mul, one_mul, add_comm]

lemma flatten_ofFn_get {α : Type*} (L : ℕ) : ∀ (k : ℕ) (f : Fin k → List α),
    (∀ i, (f i).length = L) → ∀ (i : Fin k) (r : ℕ), r < L →
    (List.ofFn f).flatten[i.val * L + r]? = (f i)[r]? := by
  intro k
  induction k with
  | zero => intro f _ i; exact i.elim0
  | succ k ih =>
    intro f h i r hr
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.val_zero, zero_mul, zero_add, List.getElem?_append_left (by rw [h]; exact hr)]
    · rw [Fin.val_succ, List.getElem?_append_right (by rw [h, add_mul]; omega), h,
        show (j.val + 1) * L + r - L = j.val * L + r by rw [add_mul]; omega]
      exact ih _ (fun i => h _) j r hr

lemma flatten_ofFn_inj {α : Type*} (L k : ℕ) (f g : Fin k → List α)
    (hf : ∀ i, (f i).length = L) (hg : ∀ i, (g i).length = L)
    (h : (List.ofFn f).flatten = (List.ofFn g).flatten) : f = g := by
  funext i
  apply List.ext_getElem?
  intro r
  by_cases hr : r < L
  · rw [← flatten_ofFn_get L k f hf i r hr, ← flatten_ofFn_get L k g hg i r hr, h]
  · rw [List.getElem?_eq_none (by rw [hf]; omega), List.getElem?_eq_none (by rw [hg]; omega)]

def xv {k : ℕ} (v : Fin k → Bool) : List Bool :=
  batchBits (M := M0) (S := 0) (fun i => (cc (v i), cc (v i)))

lemma xv_length {k : ℕ} (v : Fin k → Bool) : (xv v).length = k * 12 := by
  unfold xv batchBits
  exact flatten_ofFn_length 12 k _ (fun i => by simp [winEnc_length])

def ex (w k : ℕ) (e : Fin k → Bool) : List Bool :=
  List.ofFn fun p : Fin (k * w) =>
    decide (p.val % w = 5) && e ⟨p.val / w,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.isLt (Nat.mul_comm _ _))⟩

def desc (w k Z : ℕ) (d : Fin k → Bool) : List Bool :=
  List.replicate Z false ++ ex w k (fun i => !(d i))

lemma desc_length (w k Z : ℕ) (d : Fin k → Bool) : (desc w k Z d).length = Z + k * w := by
  simp [desc, ex]

lemma idx_lt (w k i : ℕ) (hw : 6 ≤ w) (hi : i < k) : i * w + 5 < k * w := by
  have : (i + 1) * w ≤ k * w := Nat.mul_le_mul_right _ hi
  rw [add_mul] at this; omega

lemma desc_get (w k Z : ℕ) (hw : 6 ≤ w) (d : Fin k → Bool) (i : Fin k) :
    (desc w k Z d)[Z + (i.val * w + 5)]? = some (!(d i)) := by
  have hlt := idx_lt w k i.val hw i.isLt
  have hm : (i.val * w + 5) % w = 5 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hd : (i.val * w + 5) / w = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      zero_add]
  unfold desc
  rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left]
  unfold ex
  rw [List.getElem?_ofFn, dif_pos hlt]
  simp [hm, hd]

def flat {k lam : ℕ} (Mm : Fin k → Fin (lam + 1) → WinCfg M0 0) : List Bool :=
  (flatMat fun i j => winEnc (Mm i j)).flatten

lemma flat_cc {k lam : ℕ} (v : Fin k → Bool) :
    (flat (lam := lam) fun i _ => cc (v i)).length = k * (6 * (lam + 1)) ∧
    ∀ i : Fin k, (flat (lam := lam) fun i _ => cc (v i))[i.val * (6 * (lam + 1)) + 5]?
      = some (v i) := by
  have e : (flat (lam := lam) fun i _ => cc (v i))
      = (List.ofFn fun i : Fin k =>
          (List.ofFn fun _ : Fin (lam + 1) => winEnc (cc (v i))).flatten).flatten := by
    unfold flat flatMat
    rw [List.flatten_flatten, List.map_ofFn]
    rfl
  have hl : ∀ i : Fin k,
      ((List.ofFn fun _ : Fin (lam + 1) => winEnc (cc (v i))).flatten).length
        = 6 * (lam + 1) := by
    intro i
    rw [flatten_ofFn_length 6 _ _ (fun _ => winEnc_length _), Nat.mul_comm]
  rw [e]
  refine ⟨flatten_ofFn_length _ _ _ hl, fun i => ?_⟩
  rw [flatten_ofFn_get _ _ _ hl i 5 (by omega), List.ofFn_succ, List.flatten_cons,
    List.getElem?_append_left (by rw [winEnc_length]; omega), winEnc_cc]
  rfl

lemma bitsIn_getD {R : Type*} [CommRing R] (bs : List Bool) (i : ℕ) (b : Bool)
    (h : bs[i]? = some b) : (bitsIn R bs).getD i 0 = if b then 1 else 0 := by
  rw [List.getD_eq_getElem?_getD]
  simp [bitsIn, h]

lemma pred_iff (lam k Z : ℕ) (hk : 1 ≤ k) (TΦ : Transducer)
    (hT : ∀ n B : ℕ, IsImpl TΦ (implShape n B) (circ (6 * (lam + 1)) n B))
    (v d : Fin k → Bool) :
    PredHolds (0 : ZMod 2) TΦ
      (bitsIn (ZMod 2) (flat (lam := lam) fun i _ => cc (v i))) (desc (6 * (lam + 1)) k Z d)
      ↔ v ≠ d := by
  set w := 6 * (lam + 1) with hw'
  have hw : 6 ≤ w := by omega
  obtain ⟨hfl, hfg⟩ := flat_cc (lam := lam) v
  rw [← hw'] at hfl hfg
  set fl := flat (lam := lam) fun i _ => cc (v i) with hfl'
  set D := desc w k Z d with hD
  have hDl : D.length = Z + k * w := desc_length _ _ _ _
  have hxl : (bitsIn (ZMod 2) fl).length = k * w := by simp [bitsIn, hfl]
  have heval : evalCircuit (0 : ZMod 2) (circ w (k * w) D.length)
      (bitsIn (ZMod 2) fl ++ bitsIn (ZMod 2) D)
      = [(∏ i : Fin k, ((if v i then (1 : ZMod 2) else 0) + (if !(d i) then 1 else 0))) + 1] := by
    rw [circ_eval _ w k D.length hw hk _ (by rw [List.length_append, hxl]; simp [bitsIn]),
      Finset.prod_range]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    have hlt := idx_lt w k i.val hw i.isLt
    congr 1
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact bitsIn_getD _ _ _ (hfg i)
    · rw [List.getD_append_right _ _ _ _ (by omega), hxl,
        show D.length + (i.val * w + 5) - k * w = Z + (i.val * w + 5) by omega]
      exact bitsIn_getD _ _ _ (desc_get w k Z hw d i)
  have hzero : (∏ i : Fin k, ((if v i then (1 : ZMod 2) else 0) + (if !(d i) then 1 else 0))) = 0
      ↔ v ≠ d := by
    have key : ∀ a b : Bool,
        ((if a then (1 : ZMod 2) else 0) + (if !b then 1 else 0)) = 0 ↔ a ≠ b := by decide
    rw [Finset.prod_eq_zero_iff, Ne, funext_iff, not_forall]
    simp only [Finset.mem_univ, true_and, key]
  have h1 : ∀ z : ZMod 2, ([z + 1] : List (ZMod 2)) = [1] ↔ z = 0 := by
    intro z
    rw [List.cons.injEq]
    simp
  unfold PredHolds
  rw [hxl]
  constructor
  · rintro ⟨C, hC, he⟩
    have := isImpl_det _ _ _ _ hC (hT (k * w) D.length)
    subst this
    rw [heval, h1] at he
    exact hzero.1 he
  · intro h
    exact ⟨_, hT _ _, by rw [heval, h1]; exact hzero.2 h⟩

lemma lang_iff (lam k Z : ℕ) (hlam : lam ≤ 1) (hk : 1 ≤ k) (TΦ : Transducer)
    (hT : ∀ n B : ℕ, IsImpl TΦ (implShape n B) (circ (6 * (lam + 1)) n B))
    (v d : Fin k → Bool) :
    xv v ∈ bitAugLang M0 0 1 lam TΦ (desc (6 * (lam + 1)) k Z d) k ↔ v ≠ d := by
  have hmm : midpointMatrix (winStep M0 0) 1 lam (fun i => (cc (v i), cc (v i)))
      = fun i _ => cc (v i) := by
    funext i j
    exact step_cc _ _
  constructor
  · rintro ⟨y, ⟨_, hΦ⟩, hx⟩
    have hy : ∀ i, y i = (cc (v i), cc (v i)) := by
      intro i
      unfold xv batchBits at hx
      have := flatten_ofFn_inj 12 k _ _
        (fun i => by simp [winEnc_length])
        (fun i => by simp [winEnc_length]) hx
      have hi := congrFun this i
      obtain ⟨h1, h2⟩ := List.append_inj hi (by rw [winEnc_length, winEnc_length])
      exact Prod.ext (winEnc_inj _ _ h1.symm) (winEnc_inj _ _ h2.symm)
    have hy' : y = fun i => (cc (v i), cc (v i)) := funext hy
    rw [hy'] at hΦ
    have h := hΦ hlam
    rw [hmm] at h
    exact (pred_iff lam k Z hk TΦ hT v d).1 h
  · intro h
    refine ⟨fun i => (cc (v i), cc (v i)), ⟨fun i => step_cc _ 1, fun _ => ?_⟩, rfl⟩
    rw [hmm]
    exact (pred_iff lam k Z hk TΦ hT v d).2 h

/-! ### Facts extracted from soundness -/
lemma extract {prot : OProtocol} {field : List Bool → AvgCaseTI.FieldPres} {TΨ : Transducer}
    {pp : List Bool} {N : ℕ} {L : Set (List Bool)} {σ : ℕ}
    {ℓB aB PB VB sizeB depthB descB : ℝ}
    (H : IsSoundLDPIP prot field TΨ pp N L σ ℓB aB PB VB sizeB depthB descB)
    (ℓ a : ℕ) (hℓ : prot.rounds pp = ℓ) (ha : prot.msgLen pp = a) :
    (field pp).p = 2 ∧ (ℓ : ℝ) ≤ ℓB ∧ (a : ℝ) ≤ aB ∧
    (∀ (qs as : Fin ℓ → List.Vector Bool a) (y : List Bool),
      Outputs prot.verifierM prot.verifierOut (verifierWord pp (msgs qs) (msgs as)) y →
      (y.length : ℝ) ≤ descB ∧
      ∃ C : Circuit, IsImpl TΨ (implShape N y.length) C ∧ (C.gates.length : ℝ) ≤ sizeB ∧
        (circuitDepth (N + y.length) C : ℝ) ≤ depthB) ∧
    ∀ x : List Bool, x.length = N →
      (∀ qs : Fin ℓ → List.Vector Bool a, ∃ (as : Fin ℓ → List.Vector Bool a) (t : Fin ℓ → ℕ),
        (∑ j, (t j : ℝ)) ≤ PB ∧
        ∀ j : Fin ℓ, ComputesIn prot.proverM prot.proverOut
          (proverWord pp x j.val ((msgs qs).take (j.val + 1))) (as j).toList (t j)) ∧
      (x ∈ L → ∀ qs as : Fin ℓ → List.Vector Bool a,
        (∀ j : Fin ℓ, ∃ t : ℕ, ComputesIn prot.proverM prot.proverOut
          (proverWord pp x j.val ((msgs qs).take (j.val + 1))) (as j).toList t) →
        ∃ y, Outputs prot.verifierM prot.verifierOut (verifierWord pp (msgs qs) (msgs as)) y ∧
          PredHolds (AdjoinRoot.root (field pp).f) TΨ (bitsIn (field pp).F x) y) ∧
      (x ∉ L → ∀ Pstar : List (List Bool) → List.Vector Bool a,
        Nat.card {qs : Fin ℓ → List.Vector Bool a // ∃ y,
            Outputs prot.verifierM prot.verifierOut
              (verifierWord pp (msgs qs)
                (msgs fun j : Fin ℓ => Pstar ((msgs qs).take (j.val + 1)))) y ∧
            PredHolds (AdjoinRoot.root (field pp).f) TΨ (bitsIn (field pp).F x) y} *
          2 ^ σ ≤ 2 ^ (ℓ * a)) := by
  subst hℓ ha
  obtain ⟨_, h2, h3, h4, _, h6, h7⟩ := H
  exact ⟨h2, h3, h4, h6, h7⟩

/-! ### Words of length at most `D` -/
def shortWords (D : ℕ) : Finset (List Bool) :=
  (Finset.range (D + 1)).biUnion fun n =>
    (Finset.univ : Finset (List.Vector Bool n)).image fun v => v.toList

lemma mem_shortWords (D : ℕ) (y : List Bool) (h : y.length ≤ D) : y ∈ shortWords D := by
  unfold shortWords
  rw [Finset.mem_biUnion]
  exact ⟨y.length, Finset.mem_range.2 (by omega),
    Finset.mem_image.2 ⟨⟨y, rfl⟩, Finset.mem_univ _, rfl⟩⟩

lemma card_shortWords (D : ℕ) : (shortWords D).card ≤ 2 ^ (D + 1) := by
  refine Finset.card_biUnion_le.trans ?_
  have h : ∀ n ∈ Finset.range (D + 1),
      ((Finset.univ : Finset (List.Vector Bool n)).image fun v => v.toList).card ≤ 2 ^ n := by
    intro n _
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, card_vector, Fintype.card_bool]
  refine (Finset.sum_le_sum h).trans ?_
  exact (Nat.geomSum_lt le_rfl (fun k hk => Finset.mem_range.1 hk)).le

/-! ### Polynomial versus exponential -/
lemma poly_lt_exp (K d : ℕ) : ∃ m0 : ℕ, ∀ m ≥ m0, K * m ^ d < 2 ^ m := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (r := 2) (by norm_num)
  have h' := h.def (c := 1 / ((K : ℝ) + 1)) (by positivity)
  rw [Filter.eventually_atTop] at h'
  obtain ⟨m0, hm0⟩ := h'
  refine ⟨m0, fun m hm => ?_⟩
  have := hm0 m hm
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have : (K : ℝ) * (m : ℝ) ^ d < 2 ^ m := by
    have hm' : (0 : ℝ) ≤ (m : ℝ) ^ d := by positivity
    nlinarith
  exact_mod_cast this

lemma final_poly (c : ℕ) : ∃ m0 : ℕ, ∀ m ≥ m0,
    (1 + (m + 2) ^ 2) * (c * 2 ^ c) * (c * 2 ^ c) + (1 + (m + 2) ^ 2) * (c * 2 ^ c)
      + 2 * (c * 2 ^ c) + c * ((m + 2) ^ 2 + m + 6) ^ c + 7 < 2 ^ m := by
  set P := c * 2 ^ c with hP
  obtain ⟨m0, hm0⟩ := poly_lt_exp (5 * P * P + 5 * P + 2 * P + c * 8 ^ c + 7) (2 * c + 2)
  refine ⟨max m0 2, fun m hm => ?_⟩
  have h2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  refine lt_of_le_of_lt ?_ (hm0 m (le_trans (le_max_left _ _) hm))
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have e1 : 1 + (m + 2) ^ 2 ≤ 5 * m ^ 2 := by nlinarith
  have e2 : (m + 2) ^ 2 + m + 6 ≤ 8 * m ^ 2 := by nlinarith
  set X := m ^ (2 * c + 2) with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hX2 : m ^ 2 ≤ X := Nat.pow_le_pow_right (by omega) (by omega)
  have hX3 : (m ^ 2) ^ c ≤ X := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have a1 : (1 + (m + 2) ^ 2) * P * P ≤ 5 * P * P * X :=
    calc (1 + (m + 2) ^ 2) * P * P ≤ (5 * X) * P * P :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 5 * P * P * X := by ring
  have a2 : (1 + (m + 2) ^ 2) * P ≤ 5 * P * X :=
    calc (1 + (m + 2) ^ 2) * P ≤ (5 * X) * P := Nat.mul_le_mul_right _ (by omega)
      _ = 5 * P * X := by ring
  have a3 : 2 * P ≤ 2 * P * X := Nat.le_mul_of_pos_right _ hX1
  have a4 : c * ((m + 2) ^ 2 + m + 6) ^ c ≤ c * 8 ^ c * X :=
    calc c * ((m + 2) ^ 2 + m + 6) ^ c ≤ c * (8 * m ^ 2) ^ c :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e2 _)
      _ = c * 8 ^ c * (m ^ 2) ^ c := by rw [mul_pow, mul_assoc]
      _ ≤ c * 8 ^ c * X := Nat.mul_le_mul_left _ hX3
  have a5 : 7 ≤ 7 * X := Nat.le_mul_of_pos_right _ hX1
  calc _ ≤ 5 * P * P * X + 5 * P * X + 2 * P * X + c * 8 ^ c * X + 7 * X := by omega
    _ = _ := by ring

/-! ### The counting argument for one class of `d` -/
lemma frame_append (a b : List Bool) :
    Encoding.frame (a ++ b)
      = a.foldr (fun b rest => true :: b :: rest) (Encoding.frame b) := by
  simp [Encoding.frame, List.foldr_append]

lemma foldr_frame (a s : List Bool) :
    a.foldr (fun b rest => true :: b :: rest) s
      = a.foldr (fun b rest => true :: b :: rest) [] ++ s := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [ih]

lemma foldr_frame_length (a : List Bool) :
    (a.foldr (fun b rest => true :: b :: rest) []).length = 2 * a.length := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [ih]; omega

/-- The prover cannot read the part of `desc` that depends on `d`. -/
lemma prover_blind (M : PrimitiveMachine) (out : Fin M.tapeCount) (w k Z : ℕ)
    (d d' : Fin k → Bool) (hdr x y : List Bool) (j : ℕ) (qs : List (List Bool)) (t : ℕ)
    (ht : t + y.length + 2 < Z)
    (h : ComputesIn M out
      (proverWord (hdr ++ Encoding.frame (desc w k Z d)) x j qs) y t) :
    ComputesIn M out (proverWord (hdr ++ Encoding.frame (desc w k Z d')) x j qs) y t := by
  set pre := Encoding.frame x ++ encBin j ++ Encoding.encodeList id qs ++ hdr
    ++ (List.replicate Z false).foldr (fun b rest => true :: b :: rest) [] with hpre
  have e : ∀ d : Fin k → Bool, proverWord (hdr ++ Encoding.frame (desc w k Z d)) x j qs
      = pre ++ Encoding.frame (ex w k (fun i => !(d i))) := by
    intro d
    unfold proverWord desc
    rw [frame_append, foldr_frame]
    simp only [hpre, List.append_assoc]
  have hlen : t + y.length + 2 < pre.length := by
    have : 2 * Z ≤ pre.length := by
      rw [hpre, List.length_append, foldr_frame_length, List.length_replicate]
      omega
    omega
  rw [e] at h ⊢
  exact blind M out pre _ _ y t hlen h

open Polynomial in
lemma class_bound
    (prot : OProtocol) (field : List Bool → AvgCaseTI.FieldPres) (TΨ : Transducer)
    (k w Z ℓ a P Dp PBn : ℕ) (hdr : List Bool) (L : (Fin k → Bool) → Set (List Bool))
    (ℓB aB PB VB sizeB depthB descB : (Fin k → Bool) → ℝ)
    (H : ∀ d, IsSoundLDPIP prot field TΨ (hdr ++ Encoding.frame (desc w k Z d)) (k * 12) (L d) 1
      (ℓB d) (aB d) (PB d) (VB d) (sizeB d) (depthB d) (descB d))
    (hL : ∀ v d : Fin k → Bool, xv v ∈ L d ↔ v ≠ d)
    (hPB : ∀ d, PB d ≤ (PBn : ℝ)) (hDesc : ∀ d, descB d ≤ (P : ℝ))
    (hDepth : ∀ d, depthB d ≤ (Dp : ℝ)) (haP : a ≤ P) (hZ : PBn + P + 2 < Z)
    (G : Finset (Fin k → Bool))
    (hG : ∀ d ∈ G, prot.rounds (hdr ++ Encoding.frame (desc w k Z d)) = ℓ ∧
      prot.msgLen (hdr ++ Encoding.frame (desc w k Z d)) = a) :
    G.card ≤ 2 * ((2 ^ Dp + 1) * (2 ^ (a * ℓ) * (2 ^ (P + 1) + 1))) := by
  classical
  rcases G.eq_empty_or_nonempty with hGe | ⟨ds, hds⟩
  · simp [hGe]
  set pp : (Fin k → Bool) → List Bool := fun d => hdr ++ Encoding.frame (desc w k Z d) with hpp
  have F := fun d (hd : d ∈ G) => extract (H d) ℓ a (hG d hd).1 (hG d hd).2
  have hx : ∀ v : Fin k → Bool, (xv v).length = k * 12 := fun v => xv_length v
  -- the honest answers, taken from `ds`
  have hans : ∀ (v : Fin k → Bool) (qs : Fin ℓ → List.Vector Bool a),
      ∃ as : Fin ℓ → List.Vector Bool a, ∀ d ∈ G, ∀ j : Fin ℓ, ∃ t,
        ComputesIn prot.proverM prot.proverOut
          (proverWord (pp d) (xv v) j.val ((msgs qs).take (j.val + 1))) (as j).toList t := by
    intro v qs
    obtain ⟨as, t, hsum, hc⟩ := ((F ds hds).2.2.2.2 (xv v) (hx v)).1 qs
    refine ⟨as, fun d _ j => ⟨t j, ?_⟩⟩
    have htj : t j ≤ PBn := by
      have h1 : (t j : ℝ) ≤ ∑ j, (t j : ℝ) :=
        Finset.single_le_sum (f := fun j => (t j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
          (Finset.mem_univ j)
      exact_mod_cast h1.trans (hsum.trans (hPB ds))
    refine prover_blind _ _ w k Z ds d hdr _ _ _ _ _ ?_ (hc j)
    rw [List.Vector.toList_length]
    omega
  choose ans hans using hans
  set vin : (Fin k → Bool) → (Fin ℓ → List.Vector Bool a) → (Fin ℓ → List.Vector Bool a)
      → List Bool := fun d qs as => verifierWord (pp d) (msgs qs) (msgs as) with hvin
  set Acc : (Fin k → Bool) → (Fin k → Bool) → (Fin ℓ → List.Vector Bool a) → Prop :=
    fun v d qs => ∃ y, Outputs prot.verifierM prot.verifierOut (vin d qs (ans v qs)) y ∧
      PredHolds (AdjoinRoot.root (field (pp d)).f) TΨ (bitsIn (field (pp d)).F (xv v)) y
    with hAcc
  have hcomp : ∀ v d, d ∈ G → v ≠ d → ∀ qs, Acc v d qs := by
    intro v d hd hvd qs
    exact ((F d hd).2.2.2.2 (xv v) (hx v)).2.1 ((hL v d).2 hvd) qs (ans v qs)
      (fun j => hans v qs d hd j)
  have hsound : ∀ d ∈ G,
      (Finset.univ.filter fun qs => Acc d d qs).card * 2 ≤ 2 ^ (ℓ * a) := by
    intro d hd
    let Pstar : List (List Bool) → List.Vector Bool a := fun l =>
      if h : ∃ r : List.Vector Bool a, ∃ t, ComputesIn prot.proverM prot.proverOut
          (proverWord (pp d) (xv d) (l.length - 1) l) r.toList t
      then h.choose else List.Vector.replicate a false
    have hP : ∀ qs : Fin ℓ → List.Vector Bool a,
        (fun j : Fin ℓ => Pstar ((msgs qs).take (j.val + 1))) = ans d qs := by
      intro qs
      funext j
      have hl : ((msgs qs).take (j.val + 1)).length - 1 = j.val := by
        have : (msgs qs).length = ℓ := by simp [msgs]
        rw [List.length_take, this]
        have := j.isLt
        omega
      have h0 := hans d qs d hd j
      have hex : ∃ r : List.Vector Bool a, ∃ t, ComputesIn prot.proverM prot.proverOut
          (proverWord (pp d) (xv d) (((msgs qs).take (j.val + 1)).length - 1)
            ((msgs qs).take (j.val + 1))) r.toList t := by
        rw [hl]; exact ⟨ans d qs j, h0⟩
      simp only [Pstar, dif_pos hex]
      have hs := hex.choose_spec
      generalize hex.choose = r at hs ⊢
      obtain ⟨t, ht⟩ := hs
      rw [hl] at ht
      obtain ⟨t', ht'⟩ := h0
      exact Subtype.ext (computesIn_det _ _ _ _ _ _ _ ht ht')
    have hnot : xv d ∉ L d := fun h => (hL d d).1 h rfl
    have := ((F d hd).2.2.2.2 (xv d) (hx d)).2.2 hnot Pstar
    simp only [hP, pow_one] at this
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    exact this
  -- double counting
  have htot : Fintype.card (Fin ℓ → List.Vector Bool a) = 2 ^ (ℓ * a) := by
    simp [← pow_mul, Nat.mul_comm]
  obtain ⟨qs, hqs⟩ : ∃ qs : Fin ℓ → List.Vector Bool a,
      G.card ≤ 2 * (G.filter fun d => ¬ Acc d d qs).card := by
    by_contra hcon
    push Not at hcon
    have hsum : ∑ qs : Fin ℓ → List.Vector Bool a, (G.filter fun d => ¬ Acc d d qs).card
        = ∑ d ∈ G, (Finset.univ.filter fun qs => ¬ Acc d d qs).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hlow : G.card * 2 ^ (ℓ * a)
        ≤ 2 * ∑ d ∈ G, (Finset.univ.filter fun qs => ¬ Acc d d qs).card := by
      rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun d hd => ?_
      have h1 := hsound d hd
      have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun qs : Fin ℓ → List.Vector Bool a => Acc d d qs)
      rw [Finset.card_univ, htot] at h2
      omega
    have hne : (Finset.univ : Finset (Fin ℓ → List.Vector Bool a)).Nonempty :=
      ⟨fun _ => List.Vector.replicate a false, Finset.mem_univ _⟩
    have hup : ∑ qs : Fin ℓ → List.Vector Bool a, 2 * (G.filter fun d => ¬ Acc d d qs).card
        < ∑ _qs : Fin ℓ → List.Vector Bool a, G.card :=
      Finset.sum_lt_sum_of_nonempty hne fun qs _ => hcon qs
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, htot, smul_eq_mul] at hup
    rw [Nat.mul_comm (2 ^ (ℓ * a))] at hup
    omega
  set R := G.filter fun d => ¬ Acc d d qs with hR
  refine hqs.trans (Nat.mul_le_mul_left 2 ?_)
  let out : (Fin k → Bool) → (Fin ℓ → List.Vector Bool a) → Option (List Bool) := fun d as =>
    if h : ∃ y, Outputs prot.verifierM prot.verifierOut (vin d qs as) y
    then some h.choose else none
  have hout : ∀ d as y, Outputs prot.verifierM prot.verifierOut (vin d qs as) y →
      out d as = some y := by
    intro d as y hy
    have hex : ∃ y, Outputs prot.verifierM prot.verifierOut (vin d qs as) y := ⟨y, hy⟩
    simp only [out, dif_pos hex, Option.some.injEq]
    exact outputs_det _ _ _ _ _ hex.choose_spec hy
  have hout' : ∀ d as y, out d as = some y →
      Outputs prot.verifierM prot.verifierOut (vin d qs as) y := by
    intro d as y hy
    simp only [out] at hy
    split at hy
    · next h =>
      simp only [Option.some.injEq] at hy
      rw [← hy]; exact h.choose_spec
    · cases hy
  let key : (Fin k → Bool) → (Fin ℓ → List.Vector Bool a) × Option (List Bool) :=
    fun d => (ans d qs, out d (ans d qs))
  let keys : Finset ((Fin ℓ → List.Vector Bool a) × Option (List Bool)) :=
    Finset.univ ×ˢ insert none ((shortWords P).image some)
  have hkeys : keys.card ≤ 2 ^ (a * ℓ) * (2 ^ (P + 1) + 1) := by
    rw [Finset.card_product, Finset.card_univ, htot, Nat.mul_comm ℓ a]
    refine Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans ?_)
    exact Nat.add_le_add_right (Finset.card_image_le.trans (card_shortWords P)) 1
  have hmaps : ∀ d ∈ R, key d ∈ keys := by
    intro d hd
    have hdG : d ∈ G := (Finset.mem_filter.1 hd).1
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩
    change out d (ans d qs) ∈ _
    cases h : out d (ans d qs) with
    | none => exact Finset.mem_insert_self _ _
    | some y =>
      refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_shortWords _ _ ?_))
      have := ((F d hdG).2.2.2.1 qs (ans d qs) y (hout' _ _ _ h)).1
      exact_mod_cast this.trans (hDesc d)
  refine (Finset.card_le_mul_card_image_of_maps_to hmaps (2 ^ Dp + 1) ?_).trans
    (Nat.mul_le_mul_left _ hkeys)
  rintro ⟨as, o⟩ _
  set Gp := R.filter fun d => key d = (as, o) with hGp
  have hmem : ∀ d ∈ Gp, d ∈ G ∧ ¬ Acc d d qs ∧ ans d qs = as ∧ out d as = o := by
    intro d hd
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hd
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    simp only [key, Prod.mk.injEq] at h2
    exact ⟨h3, h4, h2.1, h2.1 ▸ h2.2⟩
  by_cases hsmall : Gp.card ≤ 1
  · exact hsmall.trans (Nat.le_add_left 1 _)
  obtain ⟨d1, hd1, d0, hd0, h10⟩ := Finset.one_lt_card.1 (by omega : 1 < Gp.card)
  obtain ⟨hG1, hrej1, ha1, ho1⟩ := hmem d1 hd1
  -- two distinct members force a common output
  have hcross : ∀ v ∈ Gp, ∀ d ∈ Gp, v ≠ d → ∃ y,
      Outputs prot.verifierM prot.verifierOut (vin d qs as) y ∧
      PredHolds (AdjoinRoot.root (field (pp d)).f) TΨ (bitsIn (field (pp d)).F (xv v)) y := by
    intro v hv d hd hvd
    have := hcomp v d (hmem d hd).1 hvd qs
    simp only [hAcc, (hmem v hv).2.2.1] at this
    exact this
  obtain ⟨y, hy1, -⟩ := hcross d0 hd0 d1 hd1 (Ne.symm h10)
  have hoy : o = some y := by rw [← ho1]; exact hout _ _ _ hy1
  have hOut : ∀ d ∈ Gp, Outputs prot.verifierM prot.verifierOut (vin d qs as) y := by
    intro d hd
    exact hout' _ _ _ ((hmem d hd).2.2.2.trans hoy)
  obtain ⟨-, Cy, hCy, -, hCd⟩ := (F d1 hG1).2.2.2.1 qs as y (hOut d1 hd1)
  have hdepth : circuitDepth (k * 12 + y.length) Cy ≤ Dp := by
    exact_mod_cast hCd.trans (hDepth d1)
  have htr : ∀ d : Fin k → Bool, ∃ g : (ZMod 2)[X], g.Monic ∧ Irreducible g ∧
      (d ∈ G → ∀ (C : Circuit) (bs : List Bool),
        (evalCircuit (AdjoinRoot.root (field (pp d)).f) C (bitsIn (field (pp d)).F bs) = [1] ↔
          (evalCircuit (X : (ZMod 2)[X]) C (bitsIn _ bs)).map (AdjoinRoot.mk g) = [1])) := by
    intro d
    by_cases hd : d ∈ G
    · obtain ⟨g, h1, h2, h3⟩ := transport (field (pp d)) (F d hd).1
      exact ⟨g, h1, h2, fun _ => h3⟩
    · exact ⟨X, monic_X, irreducible_X, fun h => absurd h hd⟩
  choose g hgm hgi hgt using htr
  let Q : (Fin k → Bool) → List (ZMod 2)[X] := fun v =>
    evalCircuit (X : (ZMod 2)[X]) Cy (bitsIn _ (xv v ++ y))
  have happ : ∀ (S : Type) [CommRing S] (l l' : List Bool),
      bitsIn S l ++ bitsIn S l' = bitsIn S (l ++ l') := by
    intro S _ l l'
    simp [bitsIn]
  have hE : ∀ v ∈ Gp, ∀ d ∈ Gp,
      (Acc v d qs ↔ (Q v).map (AdjoinRoot.mk (g d)) = [1]) := by
    intro v hv d hd
    have hdG := (hmem d hd).1
    have hlen : (bitsIn (field (pp d)).F (xv v)).length = k * 12 := by simp [bitsIn, hx]
    change _ ↔ (evalCircuit (X : (ZMod 2)[X]) Cy (bitsIn _ (xv v ++ y))).map
      (AdjoinRoot.mk (g d)) = [1]
    rw [← hgt d hdG Cy (xv v ++ y), ← happ]
    simp only [hAcc, (hmem v hv).2.2.1]
    constructor
    · rintro ⟨y', hy', C, hC, he⟩
      have := outputs_det _ _ _ _ _ hy' (hOut d hd)
      subst this
      rw [hlen] at hC
      have := isImpl_det _ _ _ _ hC hCy
      subst this
      exact he
    · intro he
      exact ⟨y, hOut d hd, Cy, by rw [hlen]; exact hCy, he⟩
  have hacc : ∀ v ∈ Gp, ∀ d ∈ Gp, v ≠ d → (Q v).map (AdjoinRoot.mk (g d)) = [1] := by
    intro v hv d hd hvd
    exact (hE v hv d hd).1 (hcomp v d (hmem d hd).1 hvd qs)
  have h01 := hacc d1 hd1 d0 hd0 h10
  obtain ⟨q, hq⟩ : ∃ q, Q d1 = [q] := by
    have := congrArg List.length h01
    rw [List.length_map] at this
    exact List.length_eq_one_iff.1 this
  have hdvd : ∀ d, (Q d1).map (AdjoinRoot.mk (g d)) = [1] ↔ g d ∣ q - 1 := by
    intro d
    rw [hq, List.map_singleton, List.cons.injEq, ← AdjoinRoot.mk_eq_zero, map_sub, map_one,
      sub_eq_zero]
    simp
  have hnd1 : ¬ g d1 ∣ q - 1 := fun h => hrej1 ((hE d1 hd1 d1 hd1).2 ((hdvd d1).2 h))
  have hR1 : q - 1 ≠ 0 := fun h => hnd1 (h ▸ dvd_zero _)
  have hinj : Set.InjOn g (Gp.erase d1) := by
    intro d2 h2 d3 h3 heq
    by_contra hne
    have m2 := Finset.mem_of_mem_erase (Finset.mem_coe.1 h2)
    have m3 := Finset.mem_of_mem_erase (Finset.mem_coe.1 h3)
    have := hacc d2 m2 d3 m3 hne
    rw [← heq] at this
    exact (hmem d2 m2).2.1 ((hE d2 m2 d2 m2).2 this)
  have hcount : ((Gp.erase d1).image g).card ≤ (q - 1).natDegree := by
    refine count_irr _ hR1 _ fun h hh => ?_
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨hne, hdp⟩ := Finset.mem_erase.1 hd
    exact ⟨hgm d, hgi d, (hdvd d).1 (hacc d1 hd1 d hdp (Ne.symm hne))⟩
  have hdeg : (q - 1).natDegree ≤ 2 ^ Dp := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine eval_deg Cy (xv d1 ++ y) (k * 12 + y.length) Dp (by simp [hx]) hdepth q ?_
    change q ∈ Q d1
    rw [hq]
    exact List.mem_singleton_self _
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hd1] at hcount
  omega

/-! ### The theorem -/
/-- The negation of `DoublyEffIP.Supplement.theorem_7`. -/
theorem not_theorem7 : ¬ (∀ (M : PrimitiveMachine),
    ∃ (Λ : ℕ → ℕ → ℕ) (CΛ : ℝ),
      (∀ T k : ℕ, (Λ T k : ℝ) ≤ (2 : ℝ) ^ (CΛ * Real.sqrt (Real.logb 2
        (((2 * Nat.clog 2 T + Nat.clog 2 k).choose (Nat.clog 2 T) : ℕ) : ℝ)))) ∧
      ∀ (TΦ : Transducer) (cΦ : ℕ), IsLogSpaceUniform TΦ cΦ →
      ∃ (prot : OProtocol) (field : List Bool → AvgCaseTI.FieldPres) (TΨ : Transducer)
        (cΨ c : ℕ),
        IsLogSpaceUniform TΨ cΨ ∧
        ∀ (n S T t k σ : ℕ) (descΦ : List Bool) (C : Circuit), n < T → t ≤ T →
          IsImpl TΦ (implShape (k * ((Λ T k + 1) * winWidth M S)) descΦ.length) C →
          let Λr : ℝ := Λ T k
          let S1 : ℝ := (S : ℝ) + 1
          let Pσ : ℝ := (c : ℝ) * ((σ : ℝ) + 1) ^ c
          let E : ℝ := (circuitDepth (k * ((Λ T k + 1) * winWidth M S) + descΦ.length) C : ℝ) *
            Real.logb 2 (C.gates.length : ℝ)
          IsSoundLDPIP prot field TΨ (ppBatch S T t k σ ++ Encoding.frame descΦ)
            (k * (2 * winWidth M S)) (bitAugLang M S t (Λ T k) TΦ descΦ k) σ
            ((Λr + E) * Pσ)
            (Λr * S1 * Pσ)
            ((c : ℝ) * ((S : ℝ) + (k : ℝ) + (T : ℝ) + (σ : ℝ) + (C.gates.length : ℝ) + 1) ^ c)
            ((Λr + E + (descΦ.length : ℝ)) * S1 ^ 2 * Pσ)
            (((k : ℝ) + Λr) * Pσ * S1)
            (Λr * ((c : ℝ) * ((σ : ℝ) + Real.logb 2 ((max S 2 : ℕ) : ℝ) +
              Real.logb 2 ((max k 2 : ℕ) : ℝ) + Real.logb 2 (E + 2) + 1) ^ c))
            (Λr * Pσ * S1)) := by
  classical
  intro hyp
  obtain ⟨Λ, CΛ, hΛ, hyp⟩ := hyp M0
  have hΛ1 : ∀ k, Λ 1 k ≤ 1 := by
    intro k
    have := hΛ 1 k
    rw [Nat.clog_one_right, Nat.choose_zero_right] at this
    simp only [Nat.cast_one, Real.logb_one, Real.sqrt_zero, mul_zero, Real.rpow_zero] at this
    exact_mod_cast this
  obtain ⟨lam, hlam, hfreq⟩ : ∃ lam ≤ 1, ∀ N : ℕ, ∃ m ≥ N, Λ 1 (2 ^ m) = lam := by
    by_cases h : ∀ N : ℕ, ∃ m ≥ N, Λ 1 (2 ^ m) = 0
    · exact ⟨0, by omega, h⟩
    · push Not at h
      obtain ⟨N0, h⟩ := h
      refine ⟨1, le_rfl, fun N => ⟨max N N0, le_max_left _ _, ?_⟩⟩
      have h1 := h (max N N0) (le_max_right _ _)
      have h2 := hΛ1 (2 ^ max N N0)
      omega
  set w := 6 * (lam + 1) with hw'
  have hw : 6 ≤ w := by omega
  obtain ⟨TΦ, c0, hTΦ⟩ := uniform_circ w hw
  have hunif : IsLogSpaceUniform TΦ c0 := fun n B => ⟨_, hTΦ n B⟩
  have himpl : ∀ n B : ℕ, IsImpl TΦ (implShape n B) (circ w n B) := fun n B => ⟨_, hTΦ n B⟩
  obtain ⟨prot, field, TΨ, cΨ, c, -, hmain⟩ := hyp TΦ c0 hunif
  obtain ⟨m0, hm0⟩ := final_poly c
  obtain ⟨m, hm, hlm⟩ := hfreq m0
  have hfin := hm0 m hm
  set k := 2 ^ m with hk'
  have hk : 1 ≤ k := Nat.one_le_two_pow
  set P := c * 2 ^ c with hP
  set PBn := c * (3 * k + 4) ^ c with hPBn
  set Z := PBn + P + 10 with hZ'
  set Lm := (1 + (m + 2) ^ 2) * P with hLm
  set Dp := c * ((m + 2) ^ 2 + m + 6) ^ c with hDp
  set B := Z + k * w with hB
  set C0 := circ w (k * w) B with hC0
  have hN : k * ((Λ 1 k + 1) * winWidth M0 0) = k * w := by
    rw [hlm, winWidth_M0, hw', Nat.mul_comm (lam + 1)]
  have hDlen : ∀ d : Fin k → Bool, (desc w k Z d).length = B := fun d => desc_length _ _ _ _
  have H := fun d : Fin k → Bool => hmain 0 0 1 1 k 1 (desc w k Z d) C0 Nat.zero_lt_one le_rfl
    (by rw [hN, hDlen]; exact himpl _ _)
  -- the circuit's depth and size
  have hdiv : k * w / w = k := Nat.mul_div_cancel _ (by omega)
  have hsize : C0.gates.length = 2 * k + 1 := by
    rw [hC0, circ_length _ _ _ (by omega), hdiv]
  have hdep : circuitDepth (k * w + B) C0 ≤ m + 2 := circ_depth w m B hw
  set E : ℝ := (circuitDepth (k * w + B) C0 : ℝ) * Real.logb 2 (C0.gates.length : ℝ) with hE
  have hlogsize : Real.logb 2 (C0.gates.length : ℝ) ≤ (m : ℝ) + 2 := by
    rw [hsize, Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have h1 : 2 * k + 1 ≤ 2 ^ (m + 2) := by
      rw [pow_succ, pow_succ, ← hk']; omega
    have h2 : ((m : ℝ) + 2) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [h2, Real.rpow_natCast]
    exact_mod_cast h1
  have hlog0 : 0 ≤ Real.logb 2 (C0.gates.length : ℝ) :=
    Real.logb_nonneg (by norm_num) (by rw [hsize]; exact_mod_cast (by omega : 1 ≤ 2 * k + 1))
  have hE0 : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) hlog0
  have hEle : E ≤ ((m : ℝ) + 2) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast hdep) hlogsize hlog0 (by positivity)
  have hlamR : (lam : ℝ) ≤ 1 := by exact_mod_cast hlam
  have hlamR0 : (0 : ℝ) ≤ (lam : ℝ) := Nat.cast_nonneg _
  have hPσ : (c : ℝ) * (((1 : ℕ) : ℝ) + 1) ^ c = (P : ℝ) := by
    rw [hP]; push_cast; norm_num
  have hS1 : (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
  -- restate soundness with uniform parameters
  set depthR : ℝ := (lam : ℝ) * ((c : ℝ) * (((1 : ℕ) : ℝ) + Real.logb 2 ((max 0 2 : ℕ) : ℝ) +
      Real.logb 2 ((max k 2 : ℕ) : ℝ) + Real.logb 2 (E + 2) + 1) ^ c) with hdepthR
  have H' : ∀ d : Fin k → Bool, IsSoundLDPIP prot field TΨ
      (ppBatch 0 1 1 k 1 ++ Encoding.frame (desc w k Z d)) (k * 12)
      (bitAugLang M0 0 1 lam TΦ (desc w k Z d) k) 1
      (((lam : ℝ) + E) * (P : ℝ)) ((lam : ℝ) * (P : ℝ)) (PBn : ℝ)
      (((lam : ℝ) + E + (B : ℝ)) * 1 ^ 2 * (P : ℝ))
      (((k : ℝ) + (lam : ℝ)) * (P : ℝ) * 1) depthR ((lam : ℝ) * (P : ℝ)) := by
    intro d
    have h := H d
    simp only [hlm, hDlen, winWidth_M0] at h
    have e1 : k * ((lam + 1) * 6) = k * w := by rw [hw', Nat.mul_comm (lam + 1)]
    have e2 : (c : ℝ) * (((0 : ℕ) : ℝ) + (k : ℝ) + ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)
        + (C0.gates.length : ℝ) + 1) ^ c = (PBn : ℝ) := by
      rw [hsize, hPBn]; push_cast; ring
    rw [e1, ← hE, e2, hPσ, hS1] at h
    simp only [mul_one] at h ⊢
    exact h
  have hℓB : ((lam : ℝ) + E) * (P : ℝ) ≤ (Lm : ℝ) := by
    have : (Lm : ℝ) = (1 + ((m : ℝ) + 2) ^ 2) * (P : ℝ) := by rw [hLm]; push_cast; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (add_le_add hlamR hEle) (Nat.cast_nonneg _)
  have haB : (lam : ℝ) * (P : ℝ) ≤ (P : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) hlamR
  have hdepth : depthR ≤ (Dp : ℝ) := by
    have h1 : Real.logb 2 ((max 0 2 : ℕ) : ℝ) = 1 := by
      norm_num
    have h2 : Real.logb 2 ((max k 2 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num)
        (by exact_mod_cast (by omega : 0 < max k 2))]
      have h3 : max k 2 ≤ 2 ^ (m + 1) := by
        rw [pow_succ, ← hk']; omega
      have h4 : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h4, Real.rpow_natCast]
      exact_mod_cast h3
    have h3 : Real.logb 2 (E + 2) ≤ E + 2 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
      have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := E + 2) (by linarith)
      norm_num at this
      linarith
    have h4 : 0 ≤ Real.logb 2 (E + 2) := Real.logb_nonneg (by norm_num) (by linarith)
    have h5 : 0 ≤ Real.logb 2 ((max k 2 : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ max k 2))
    have hbase : ((1 : ℕ) : ℝ) + Real.logb 2 ((max 0 2 : ℕ) : ℝ) +
        Real.logb 2 ((max k 2 : ℕ) : ℝ) + Real.logb 2 (E + 2) + 1
        ≤ ((m : ℝ) + 2) ^ 2 + (m : ℝ) + 6 := by
      rw [h1, Nat.cast_one]
      linarith
    have hbase0 : 0 ≤ ((1 : ℕ) : ℝ) + Real.logb 2 ((max 0 2 : ℕ) : ℝ) +
        Real.logb 2 ((max k 2 : ℕ) : ℝ) + Real.logb 2 (E + 2) + 1 := by
      rw [h1, Nat.cast_one]
      linarith
    have hDpR : (Dp : ℝ) = (c : ℝ) * (((m : ℝ) + 2) ^ 2 + (m : ℝ) + 6) ^ c := by
      rw [hDp]; push_cast; ring
    rw [hdepthR, hDpR]
    refine (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbase0 _))
      hlamR).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase0 hbase _) (Nat.cast_nonneg _)
  have hL : ∀ v d : Fin k → Bool,
      xv v ∈ bitAugLang M0 0 1 lam TΦ (desc w k Z d) k ↔ v ≠ d := fun v d =>
    lang_iff lam k Z hlam hk TΦ himpl v d
  -- classes of `d` with the same round count and message length
  let f : (Fin k → Bool) → ℕ × ℕ := fun d =>
    (prot.rounds (ppBatch 0 1 1 k 1 ++ Encoding.frame (desc w k Z d)),
      prot.msgLen (ppBatch 0 1 1 k 1 ++ Encoding.frame (desc w k Z d)))
  let tgt : Finset (ℕ × ℕ) := Finset.range (Lm + 1) ×ˢ Finset.range (P + 1)
  have hmaps : ∀ d ∈ (Finset.univ : Finset (Fin k → Bool)), f d ∈ tgt := by
    intro d _
    have h := extract (H' d) _ _ rfl rfl
    refine Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_),
      Finset.mem_range.2 (Nat.lt_succ_of_le ?_)⟩
    · exact_mod_cast h.2.1.trans hℓB
    · exact_mod_cast h.2.2.1.trans haB
  set bound := 2 * ((2 ^ Dp + 1) * (2 ^ (Lm * P) * (2 ^ (P + 1) + 1))) with hbound
  have hfib : ∀ p ∈ tgt, (Finset.univ.filter fun d => f d = p).card ≤ bound := by
    rintro ⟨ℓ, a⟩ hp
    obtain ⟨hℓ, ha⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_range] at hℓ ha
    have h := class_bound prot field TΨ k w Z ℓ a P Dp PBn (ppBatch 0 1 1 k 1)
      (fun d => bitAugLang M0 0 1 lam TΦ (desc w k Z d) k) _ _ _ _ _ _ _ H' hL
      (fun _ => le_rfl) (fun _ => haB) (fun _ => hdepth) (by omega) (by omega)
      (Finset.univ.filter fun d => f d = (ℓ, a))
      (fun d hd => by
        have := (Finset.mem_filter.1 hd).2
        simp only [f, Prod.mk.injEq] at this
        exact this)
    refine h.trans ?_
    rw [hbound]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
    refine Nat.pow_le_pow_right (by omega) ?_
    rw [Nat.mul_comm Lm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have htotal := Finset.card_le_mul_card_image_of_maps_to hmaps bound hfib
  have hcard : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
  have htgt : tgt.card = (Lm + 1) * (P + 1) := by simp [tgt]
  rw [hcard, htgt] at htotal
  have hup : bound * ((Lm + 1) * (P + 1))
      ≤ 2 ^ (Lm * P + Lm + 2 * P + Dp + 7) := by
    have h1 : 2 ^ Dp + 1 ≤ 2 ^ (Dp + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := Dp); omega
    have h2 : 2 ^ (P + 1) + 1 ≤ 2 ^ (P + 2) := by
      rw [pow_succ 2 (P + 1)]; have := Nat.one_le_two_pow (n := P + 1); omega
    have h3 : Lm + 1 ≤ 2 ^ (Lm + 1) := (Nat.lt_two_pow_self).le
    have h4 : P + 1 ≤ 2 ^ (P + 1) := (Nat.lt_two_pow_self).le
    calc bound * ((Lm + 1) * (P + 1))
        ≤ 2 * (2 ^ (Dp + 1) * (2 ^ (Lm * P) * 2 ^ (P + 2))) * (2 ^ (Lm + 1) * 2 ^ (P + 1)) := by
          rw [hbound]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _
            (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2))) (Nat.mul_le_mul h3 h4)
      _ = 2 ^ (1 + (Dp + 1) + Lm * P + (P + 2) + (Lm + 1) + (P + 1)) := by
          simp only [pow_add, pow_one]; ring
      _ ≤ 2 ^ (Lm * P + Lm + 2 * P + Dp + 7) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : Lm * P + Lm + 2 * P + Dp + 7 < k := hfin
  exact absurd (htotal.trans hup) (not_le.2 (Nat.pow_lt_pow_right (by omega) hlt))

end DoublyEffIP.D7.PartM
end

section
set_option autoImplicit false
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open TreeEdgeRankPC
namespace DoublyEffIP.D7
open DoublyEffIP DoublyEffIP.Supplement
alias not_theorem7 := DoublyEffIP.D7.PartM.not_theorem7

end DoublyEffIP.D7
end

theorem solution : type_of% @DoublyEffIP.D7.not_theorem7 := @DoublyEffIP.D7.not_theorem7
