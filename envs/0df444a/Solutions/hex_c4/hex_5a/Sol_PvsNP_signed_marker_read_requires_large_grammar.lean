-- Prove2me | solution 1 for PvsNP.signed_marker_read_requires_large_grammar
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T23:14:53.755285+00:00
-- url     : https://prove2.me/submissions/830024fd-d9c0-4ea7-a592-dc815805032e

import Mathlib

set_option autoImplicit false

namespace PvsNP.MarkedGrammarGaps

/-- The positions of the marked symbols in a finite word. -/
def markedPositions {α : Type} (marked : α → Bool) : List α → List ℕ
  | [] => []
  | a :: tail => (if marked a then [0] else []) ++ (markedPositions marked tail).map Nat.succ

/-- Separations between consecutive marked positions. -/
def gaps : List ℕ → List ℕ
  | a :: b :: rest => (b - a) :: gaps (b :: rest)
  | _ => []

private theorem markedPositions_append {α : Type} (marked : α → Bool) (left right : List α) :
    markedPositions marked (left ++ right) = markedPositions marked left ++
      (markedPositions marked right).map (fun i => i + left.length) := by
  induction left with
  | nil => simp [markedPositions]
  | cons a rest ih =>
    simp only [List.cons_append, markedPositions, ih, List.map_append, List.map_map,
      List.length_cons, List.append_assoc]
    congr 2

private theorem gaps_shift (start : ℕ) (positions : List ℕ) :
    gaps (positions.map (fun i => i + start)) = gaps positions := by
  induction positions with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have shifted : b + start - (a + start) = b - a := by omega
      change gaps ((b + start) :: tail.map (fun j => j + start)) = gaps (b :: tail) at ih
      simp only [List.map_cons, gaps, shifted]
      rw [ih]

private theorem gap_append_cases (left right : List ℕ) {k : ℕ} (hk : k ∈ gaps (left ++ right)) :
    k ∈ gaps left ∨ k ∈ gaps right ∨ k = right.headD 0 - left.getLastD 0 := by
  induction left with
  | nil => exact Or.inr (Or.inl hk)
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases right with
      | nil => simp [gaps] at hk
      | cons b tail =>
        rcases List.mem_cons.mp hk with same | inRight
        · exact Or.inr (Or.inr same)
        · exact Or.inr (Or.inl inRight)
    | cons b tail =>
      rcases List.mem_cons.mp hk with same | later
      · exact Or.inl (List.mem_cons.mpr (Or.inl same))
      · rcases ih later with inLeft | inRight | boundary
        · exact Or.inl (List.mem_cons.mpr (Or.inr inLeft))
        · exact Or.inr (Or.inl inRight)
        · exact Or.inr (Or.inr (by simpa using boundary))

private def boundaryGap {α : Type} (marked : α → Bool) (left right : List α) : ℕ :=
  ((markedPositions marked right).map (fun i => i + left.length)).headD 0 -
    (markedPositions marked left).getLastD 0

private theorem markedGap_append_cases {α : Type} (marked : α → Bool) (left right : List α)
    {k : ℕ} (hk : k ∈ gaps (markedPositions marked (left ++ right))) :
    k ∈ gaps (markedPositions marked left) ∨ k ∈ gaps (markedPositions marked right) ∨
      k = boundaryGap marked left right := by
  rw [markedPositions_append] at hk
  simpa [boundaryGap, gaps_shift] using gap_append_cases _ _ hk

/-- Each concatenation, regardless of how often its production is used,
can contribute at most one new separation between consecutive marks. -/
theorem distinct_marked_gaps_le_rule_count {α : Type} (marked : α → Bool) (g : ℕ)
    (expand : Fin g → List α) (leftChild rightChild : Fin g → Fin g)
    (rules : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i)) (root : Fin g)
    (separations : Finset ℕ) (occurs : ∀ k ∈ separations,
      k ∈ gaps (markedPositions marked (expand root))) : separations.card ≤ g := by
  let candidates : Finset ℕ := Finset.univ.image (fun i : Fin g =>
    boundaryGap marked (expand (leftChild i)) (expand (rightChild i)))
  have stored (k : ℕ) (i : Fin g) (has : k ∈ gaps (markedPositions marked (expand i))) :
      k ∈ candidates := by
    generalize num : i.val = n
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      rcases rules i with terminal | ⟨ll, rr, expanded⟩
      · cases eq : expand i with
        | nil => simp [eq, markedPositions, gaps] at has
        | cons a tail =>
          have small : tail.length + 1 ≤ 1 := by
            simpa only [eq, List.length_cons] using terminal
          have tailNil : tail = [] := List.length_eq_zero_iff.mp (by omega)
          subst tail
          by_cases mark : marked a <;> simp [eq, markedPositions, gaps, mark] at has
      · rw [expanded] at has
        rcases markedGap_append_cases marked _ _ has with inLeft | inRight | atJoin
        · exact ih (leftChild i).val (num ▸ ll) (leftChild i) inLeft rfl
        · exact ih (rightChild i).val (num ▸ rr) (rightChild i) inRight rfl
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, atJoin.symm⟩
  calc
    separations.card ≤ candidates.card := Finset.card_le_card (fun k hk => stored k root (occurs k hk))
    _ ≤ (Finset.univ : Finset (Fin g)).card := Finset.card_image_le
    _ = g := by simp

end PvsNP.MarkedGrammarGaps

namespace PvsNP.SignedMarkerBlowup

open PvsNP.MarkedGrammarGaps

/-- Each bit observes the head before the corresponding move. -/
def readZero (x : ℤ) : List ℤ → List Bool
  | [] => []
  | d :: ds => decide (x = 0) :: readZero (x + d) ds

theorem readZero_append (x : ℤ) (u v : List ℤ) :
    readZero x (u ++ v) = readZero x u ++ readZero (x + u.sum) v := by
  induction u generalizing x with
  | nil => simp [readZero]
  | cons a rest ih => simp [readZero, ih, add_assoc]

/-- The value at each step is its pre-step zero read. -/
theorem readZero_scan (x : ℤ) (moves : List ℤ) :
    readZero x moves = ((moves.scanl (· + ·) x).dropLast).map (fun p => decide (p = 0)) := by
  induction moves generalizing x with
  | nil => simp [readZero]
  | cons d ds ih =>
    rw [List.scanl_cons, List.dropLast_cons_of_ne_nil (by simp), List.map_cons, readZero,
      ih]

private theorem readZero_unmarked {x d : ℤ} {n : ℕ}
    (away : ∀ j < n, x + (j : ℤ) * d ≠ 0) :
    readZero x (List.replicate n d) = List.replicate n false := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have initial : x ≠ 0 := by simpa using away 0 (by omega)
    have tail : ∀ j < n, x + d + (j : ℤ) * d ≠ 0 := by
      intro j hj
      rw [show x + d + (j : ℤ) * d = x + ((j+1 : ℕ) : ℤ)*d by push_cast; ring]
      exact away (j+1) (by omega)
    simp [List.replicate_succ, readZero, initial, ih tail]

def movesBlock (C : ℕ) : List ℤ := List.replicate C 1 ++ List.replicate (C-1) (-1)

private theorem movesBlock_sum {C : ℕ} (positive : 0 < C) :
    (movesBlock C).sum = 1 := by
  simp only [movesBlock, List.sum_append, List.sum_replicate_int, mul_one, mul_neg]
  omega

def blocks (C count : ℕ) : List ℤ :=
  (List.replicate count (movesBlock C)).flatten

private theorem blocks_add (C m n : ℕ) :
    blocks C (m+n) = blocks C m ++ blocks C n := by
  simp only [blocks, List.replicate_add, List.flatten_append]

private theorem blocks_sum {C : ℕ} (positive : 0 < C) (n : ℕ) :
    (blocks C n).sum = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks_add, List.sum_append, ih, show blocks C 1 = movesBlock C by simp [blocks],
      movesBlock_sum positive]
    simp

def firstHeight (C i : ℕ) : ℤ := 1 - (C : ℤ) + (i : ℤ)

/-- A drifting block has exactly two zero observations. Its internal
gap grows with the block index. -/
theorem block_normal {C i : ℕ} (fits : i+2 < C) :
    readZero (firstHeight C i) (movesBlock C) =
      List.replicate (C-1-i) false ++ [true] ++
      List.replicate (2*i+1) false ++ [true] ++ List.replicate (C-i-3) false := by
  let a := C-1-i
  let b := C-i-3
  have upLength : C = a + (1+i) := by dsimp [a]; omega
  have downLength : C-1 = (i+1) + (1+b) := by dsimp [b]; omega
  have atZero : firstHeight C i + (a : ℤ) = 0 := by
    dsimp [firstHeight, a]
    omega
  have atTurn : firstHeight C i + (C : ℤ) = (i : ℤ) + 1 := by
    simp [firstHeight]
    omega
  have upFirst :
      readZero (firstHeight C i) (List.replicate a 1) = List.replicate a false := by
    apply readZero_unmarked
    intro j hj
    dsimp [firstHeight, a] at *
    omega
  have upRest : readZero 1 (List.replicate i 1) = List.replicate i false := by
    apply readZero_unmarked
    intro j _
    omega
  have downFirst :
      readZero ((i : ℤ)+1) (List.replicate (i+1) (-1)) = List.replicate (i+1) false := by
    apply readZero_unmarked
    intro j hj
    omega
  have downRest : readZero (-1) (List.replicate b (-1)) = List.replicate b false := by
    apply readZero_unmarked
    intro j _
    omega
  have upSplit :
      List.replicate C (1 : ℤ) = List.replicate a 1 ++ (1 :: List.replicate i 1) := by
    rw [upLength, List.replicate_add, Nat.add_comm 1 i, List.replicate_succ]
  have downSplit : List.replicate (C-1) (-1 : ℤ) =
      List.replicate (i+1) (-1) ++ (-1 :: List.replicate b (-1)) := by
    rw [downLength, List.replicate_add, Nat.add_comm 1 b]
    simp only [List.replicate_succ]
  have downZero : (i : ℤ)+1 + (List.replicate (i+1) (-1 : ℤ)).sum = 0 := by
    simp
  unfold movesBlock
  rw [readZero_append, List.sum_replicate_int, mul_one, atTurn,
    upSplit, downSplit, readZero_append, readZero_append,
    upFirst, downFirst, List.sum_replicate_int, mul_one, atZero, downZero]
  simp only [readZero, decide_true, zero_add, upRest, downRest]
  have glue : List.replicate i false ++ List.replicate (i+1) false =
      List.replicate (2*i+1) false := by
    rw [← List.replicate_add, show i+(i+1)=2*i+1 by omega]
  simp only [← List.append_assoc]
  simp [glue, List.append_assoc, a, b]

private theorem positions_join (u v : List Bool) :
    markedPositions id (u ++ v) = markedPositions id u ++
      (markedPositions id v).map (fun i => i + u.length) := by
  induction u with
  | nil => simp [markedPositions]
  | cons a rest ih =>
    simp only [List.cons_append, markedPositions, ih, List.map_append, List.map_map,
      List.length_cons, List.append_assoc]
    congr 2

private theorem false_positions (n : ℕ) :
    markedPositions id (List.replicate n false) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, markedPositions, ih]

private theorem block_positions {C i : ℕ} (fits : i+2 < C) :
    markedPositions id (readZero (firstHeight C i) (movesBlock C)) =
      [C-1-i, C+i+1] := by
  rw [block_normal fits]
  simp only [positions_join, false_positions, markedPositions, id_eq, if_true,
    List.map_nil, List.nil_append, List.append_nil, List.map_cons, List.length_replicate,
    List.length_append, List.length_singleton, List.cons_append, Nat.zero_add]
  congr 2; omega

private theorem gap_prepend {k : ℕ} {xs : List ℕ} (h : k ∈ gaps xs) (pre : List ℕ) :
    k ∈ gaps (pre ++ xs) := by
  induction pre with
  | nil => exact h
  | cons a l ih =>
    cases hlist : l ++ xs with
    | nil => simp [hlist, gaps] at ih
    | cons b rest =>
      simpa only [List.cons_append, hlist, gaps] using
        (List.mem_cons_of_mem (b - a) (by simpa only [hlist] using ih) :
          k ∈ (b - a) :: gaps (b :: rest))

private theorem factor_gap (pre factor post : List Bool) {a b : ℕ}
    (locations : markedPositions id factor = [a, b]) :
    b - a ∈ gaps (markedPositions id (pre ++ factor ++ post)) := by
  rw [List.append_assoc, positions_join, positions_join, locations]
  apply gap_prepend
  simp only [List.cons_append, List.nil_append, List.map_cons, gaps]
  have equal : b - a = b + pre.length - (a + pre.length) := by omega
  rw [equal]
  exact List.mem_cons_self

def movement (C : ℕ) : List ℤ :=
  List.replicate (C-1) (-1) ++ blocks C (C-2)

theorem movement_length (C : ℕ) :
    (movement C).length = (C - 1) + (C - 2) * (C + (C - 1)) := by
  simp [movement, blocks, movesBlock, List.length_flatten, List.sum_replicate]

/-- All gaps of lengths 2, 4, ... , 2(C−2) occur among consecutive
pre-step visits to the unique marker at zero. -/
theorem distinct_zero_gaps {C i : ℕ} (fits : i < C-2) :
    2*i+2 ∈ gaps (markedPositions id (readZero 0 (movement C))) := by
  have big : i+2 < C := by omega
  have positive : 0 < C := by omega
  have split : C-2 = i+1+(C-2-1-i) := by omega
  let pre := List.replicate (C-1) (-1 : ℤ) ++ blocks C i
  have decomp : movement C = pre ++ movesBlock C ++ blocks C (C-2-1-i) := by
    conv_lhs => rw [movement, split, blocks_add, blocks_add,
      show blocks C 1 = movesBlock C by simp [blocks]]
    simp [pre, List.append_assoc]
  have origin :
      (0 : ℤ) + pre.sum = firstHeight C i := by
    simp only [pre, List.sum_append, List.sum_replicate_int, mul_neg, mul_one,
      blocks_sum positive, zero_add, firstHeight]
    omega
  rw [decomp, List.append_assoc, readZero_append 0 pre, origin,
    readZero_append (firstHeight C i) (movesBlock C), ← List.append_assoc]
  have gap := factor_gap
    (readZero 0 pre)
    (readZero (firstHeight C i) (movesBlock C))
    (readZero (firstHeight C i + (movesBlock C).sum) (blocks C (C-2-1-i)))
    (block_positions big)
  rwa [show C+i+1-(C-1-i)=2*i+2 by omega] at gap

/-- Any ordinary binary SLP for the zero-read labels needs at least one
rule per distinct internal zero gap. -/
theorem signed_marker_slp_lower (C g : ℕ)
    (expand : Fin g → List Bool) (leftChild rightChild : Fin g → Fin g)
    (rules : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i)) (root : Fin g)
    (correct : expand root = readZero 0 (movement C)) : C-2 ≤ g := by
  let distances := (Finset.range (C-2)).image (fun i => 2*i+2)
  have count : distances.card = C-2 := by
    rw [Finset.card_image_of_injective _ (by
      intro x y h
      change 2*x+2 = 2*y+2 at h
      omega), Finset.card_range]
  rw [← count]
  apply distinct_marked_gaps_le_rule_count id g expand leftChild rightChild rules root distances
  intro d hd
  obtain ⟨i, member, rfl⟩ := Finset.mem_image.mp hd
  rw [correct]
  exact distinct_zero_gaps (Finset.mem_range.mp member)

end PvsNP.SignedMarkerBlowup

theorem solution
    (C g : ℕ) (expand : Fin g → List Bool) (leftChild rightChild : Fin g → Fin g)
    (rules : ∀ i, (expand i).length ≤ 1 ∨
      ((leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i)))
    (root : Fin g) :
    let block : List ℤ := List.replicate C 1 ++ List.replicate (C - 1) (-1)
    let moves : List ℤ := List.replicate (C - 1) (-1) ++ (List.replicate (C - 2) block).flatten
    let reads := ((moves.scanl (· + ·) 0).dropLast).map (fun p => decide (p = 0))
    moves.length = (C - 1) + (C - 2) * (C + (C - 1)) ∧
      (expand root = reads → C - 2 ≤ g) := by
  dsimp only
  change (PvsNP.SignedMarkerBlowup.movement C).length = _ ∧ _
  refine ⟨PvsNP.SignedMarkerBlowup.movement_length C, ?_⟩
  intro correct
  apply PvsNP.SignedMarkerBlowup.signed_marker_slp_lower C g expand leftChild rightChild
    rules root
  rw [PvsNP.SignedMarkerBlowup.readZero_scan]
  exact correct

#print axioms solution
