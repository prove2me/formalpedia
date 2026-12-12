-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P65.updownSquareSum
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:52:17.439685+00:00
-- url     : https://prove2.me/submissions/deadebcf-62d3-4d58-af76-e55991fca973

import Definitions.hex_35.hex_1d.Def_QAlgorithms_Papers_Independent_Intake100_P65

noncomputable section

open scoped BigOperators
open QAlgorithms.Papers.Independent.Intake100.P65
open QAlgorithms.Papers.Independent.Support21.P14 (oddPairingCount)

namespace UpdownSquareSumProof

open Finset
local notation "Shape" => MultipartitionShape

variable {r : ℕ}

private def addNodes (s : Shape r) : Finset (Node r) := by
  classical
  exact (univ ×ˢ ((range (s.val.sup (fun a => a.2.1) + 2)) ×ˢ
    (range (s.val.sup (fun a => a.2.2) + 2)))).filter (Addable s)

private def remNodes (s : Shape r) : Finset (Node r) := by
  classical
  exact s.val.filter (RemovableNode s)

@[simp] private theorem mem_addNodes {s : Shape r} {a : Node r} :
    a ∈ addNodes s ↔ Addable s a := by
  classical
  rcases a with ⟨c,i,j⟩
  simp only [addNodes, mem_filter, mem_product, mem_univ, true_and, mem_range]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · cases i with
    | zero => omega
    | succ i =>
      have hm := h.2 (c,i+1,j) (mem_insert_self _ _) i (by simp) j le_rfl
      have hs : (c,i,j) ∈ s.val := by simpa using hm
      have hb := le_sup (f := fun a : Node r => a.2.1) hs
      exact Nat.lt_succ_of_le (Nat.succ_le_succ hb)
  · cases j with
    | zero => omega
    | succ j =>
      have hm := h.2 (c,i,j+1) (mem_insert_self _ _) i le_rfl j (by simp)
      have hs : (c,i,j) ∈ s.val := by simpa using hm
      have hb := le_sup (f := fun a : Node r => a.2.2) hs
      exact Nat.lt_succ_of_le (Nat.succ_le_succ hb)

@[simp] private theorem mem_remNodes {s : Shape r} {a : Node r} :
    a ∈ remNodes s ↔ RemovableNode s a := by
  classical
  simp only [remNodes, mem_filter]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

private def insertNode (s : Shape r) (a : Node r) (h : Addable s a) : Shape r :=
  ⟨insert a s.val, h.2⟩

private def eraseNode (s : Shape r) (a : Node r) (h : RemovableNode s a) : Shape r :=
  ⟨s.val.erase a, h.2⟩

private theorem add_then_remove (s : Shape r) (a : Node r) (h : Addable s a) :
    RemovableNode (insertNode s a h) a := by
  exact ⟨mem_insert_self _ _, by simpa [insertNode, h.1] using s.property⟩

private theorem remove_then_add (s : Shape r) (a : Node r) (h : RemovableNode s a) :
    Addable (eraseNode s a h) a := by
  exact ⟨by simp [eraseNode], by simpa [eraseNode, h.1] using s.property⟩

private theorem erase_insertNode (s : Shape r) (a : Node r) (h : Addable s a) :
    eraseNode (insertNode s a h) a (add_then_remove s a h) = s := by
  apply Subtype.ext
  simp [eraseNode, insertNode, h.1]

private theorem insert_eraseNode (s : Shape r) (a : Node r) (h : RemovableNode s a) :
    insertNode (eraseNode s a h) a (remove_then_add s a h) = s := by
  apply Subtype.ext
  simp [eraseNode, insertNode, h.1]

private def component (s : Shape r) (c : Fin r) : YoungDiagram where
  cells := (s.val.filter fun a => a.1 = c).image Prod.snd
  isLowerSet := by
    intro a b hab ha
    rcases a with ⟨i,j⟩
    rcases b with ⟨k,l⟩
    change (i,j) ∈ (s.val.filter fun a => a.1 = c).image Prod.snd at ha
    change (k,l) ∈ (s.val.filter fun a => a.1 = c).image Prod.snd
    simp only [mem_image, mem_filter] at ha ⊢
    obtain ⟨⟨d,x,y⟩, ⟨hmem, hd⟩, hxy⟩ := ha
    change (x,y) = (i,j) at hxy
    cases hxy
    change d = c at hd
    subst d
    exact ⟨(c,k,l), ⟨s.property _ hmem _ hab.1 _ hab.2, rfl⟩, rfl⟩

private def rowLength (s : Shape r) (c : Fin r) (i : ℕ) : ℕ :=
  (component s c).rowLen i

private theorem mem_iff_column {s : Shape r} {c : Fin r} {i j : ℕ} :
    (c,i,j) ∈ s.val ↔ j < rowLength s c i := by
  rw [rowLength, ← YoungDiagram.mem_iff_lt_rowLen]
  change _ ↔ (i,j) ∈ ((s.val.filter fun a => a.1 = c).image Prod.snd)
  constructor
  · intro h
    exact mem_image.mpr ⟨(c,i,j), mem_filter.mpr ⟨h, rfl⟩, rfl⟩
  · intro h
    obtain ⟨⟨d,x,y⟩, hd, hxy⟩ := mem_image.mp h
    change (x,y) = (i,j) at hxy
    cases hxy
    obtain ⟨hm, he⟩ := mem_filter.mp hd
    change d = c at he
    subst d
    exact hm

private theorem rowLength_anti (s : Shape r) (c : Fin r) {i k : ℕ} (h : i ≤ k) :
    rowLength s c k ≤ rowLength s c i :=
  (component s c).rowLen_anti _ _ h

private theorem addable_iff {s : Shape r} {c : Fin r} {i j : ℕ} :
    Addable s (c,i,j) ↔ j = rowLength s c i ∧ (i = 0 ∨ j < rowLength s c (i-1)) := by
  constructor
  · intro h
    have hn := mt mem_iff_column.mpr h.1
    constructor
    · cases j with
      | zero => omega
      | succ j =>
        have hm := h.2 (c,i,j+1) (mem_insert_self _ _) i le_rfl j (by simp)
        have hm' : (c,i,j) ∈ s.val := by simpa using hm
        have := mem_iff_column.mp hm'
        omega
    · cases i with
      | zero => exact Or.inl rfl
      | succ i =>
        have hm := h.2 (c,i+1,j) (mem_insert_self _ _) i (by simp) j le_rfl
        have hm' : (c,i,j) ∈ s.val := by simpa using hm
        exact Or.inr (mem_iff_column.mp hm')
  · rintro ⟨hj, hi⟩
    refine ⟨fun hm => (Nat.ne_of_lt (mem_iff_column.mp hm)) hj, ?_⟩
    intro a ha k hk l hl
    rcases mem_insert.mp ha with rfl | hm
    · by_cases he : k = i ∧ l = j
      · obtain ⟨rfl,rfl⟩ := he
        exact mem_insert_self _ _
      · apply mem_insert_of_mem
        apply mem_iff_column.mpr
        change l < rowLength s c k
        change k ≤ i at hk
        change l ≤ j at hl
        by_cases hki : k = i
        · subst k
          have hlj : l < j := by omega
          omega
        · have hrow : rowLength s c (i-1) ≤ rowLength s c k :=
            rowLength_anti s c (by omega)
          omega
    · exact mem_insert_of_mem (s.property a hm k hk l hl)

private theorem removable_iff {s : Shape r} {c : Fin r} {i j : ℕ} :
    RemovableNode s (c,i,j) ↔ j+1 = rowLength s c i ∧ rowLength s c (i+1) ≤ j := by
  constructor
  · intro h
    have hm := mem_iff_column.mp h.1
    have hr : ¬ (c,i,j+1) ∈ s.val := by
      intro ha
      have ha' : (c,i,j+1) ∈ s.val.erase (c,i,j) := by simp [ha]
      have := h.2 (c,i,j+1) ha' i le_rfl j (by simp)
      simp at this
    have hd : ¬ (c,i+1,j) ∈ s.val := by
      intro ha
      have ha' : (c,i+1,j) ∈ s.val.erase (c,i,j) := by simp [ha]
      have := h.2 (c,i+1,j) ha' i (by simp) j le_rfl
      simp at this
    have hr' := mt mem_iff_column.mpr hr
    have hd' := mt mem_iff_column.mpr hd
    omega
  · rintro ⟨hj, hd⟩
    refine ⟨mem_iff_column.mpr (by omega), ?_⟩
    intro a ha k hk l hl
    obtain ⟨hne, hm⟩ := mem_erase.mp ha
    refine mem_erase.mpr ⟨?_, s.property a hm k hk l hl⟩
    rcases a with ⟨d,x,y⟩
    intro he
    have hcoords : d = c ∧ k = i ∧ l = j := by simpa using he
    obtain ⟨hc, hki, hlj⟩ := hcoords
    subst d
    subst k
    subst l
    have hcol := mem_iff_column.mp hm
    change i ≤ x at hk
    change j ≤ y at hl
    by_cases hxi : x = i
    · subst x
      have : y = j := by omega
      subst y
      exact hne rfl
    · have hrow : rowLength s c x ≤ rowLength s c (i+1) := rowLength_anti s c (by omega)
      omega

private def boundaryMap (s : Shape r) (x : Fin r ⊕ ↥(remNodes s)) : ↥(addNodes s) := by
  cases x with
  | inl c => exact ⟨(c,0,rowLength s c 0), mem_addNodes.mpr (addable_iff.mpr ⟨rfl, Or.inl rfl⟩)⟩
  | inr a =>
    obtain ⟨⟨c,i,j⟩, ha⟩ := a
    have h := removable_iff.mp (mem_remNodes.mp ha)
    exact ⟨(c,i+1,rowLength s c (i+1)), mem_addNodes.mpr
      (addable_iff.mpr ⟨rfl, Or.inr (by simp; omega)⟩)⟩

/-- In each component the first row contributes one extra addable node. -/
private theorem card_addNodes (s : Shape r) : (addNodes s).card = (remNodes s).card + r := by
  classical
  have hinj : Function.Injective (boundaryMap s) := by
    intro x y h
    have he := congrArg Subtype.val h
    cases x with
    | inl c =>
      cases y with
      | inl d => exact congrArg Sum.inl (congrArg Prod.fst he)
      | inr b =>
        obtain ⟨⟨d,k,l⟩,hb⟩ := b
        have hh := congrArg (fun a : Node r => a.2.1) he
        change 0 = k+1 at hh
        omega
    | inr a =>
      obtain ⟨⟨c,i,j⟩,ha⟩ := a
      cases y with
      | inl d =>
        have hh := congrArg (fun a : Node r => a.2.1) he
        change i+1 = 0 at hh
        omega
      | inr b =>
        obtain ⟨⟨d,k,l⟩,hb⟩ := b
        have hc : c = d := congrArg Prod.fst he
        have hi : i+1 = k+1 := congrArg (fun a : Node r => a.2.1) he
        have hik : i = k := by omega
        subst d
        subst k
        have haj := (removable_iff.mp (mem_remNodes.mp ha)).1
        have hb' := (removable_iff.mp (mem_remNodes.mp hb)).1
        have hjl : j = l := by omega
        subst l
        rfl
  have hsurj : Function.Surjective (boundaryMap s) := by
    rintro ⟨⟨c,i,j⟩, ha⟩
    have ⟨hj, hi⟩ := addable_iff.mp (mem_addNodes.mp ha)
    subst j
    cases i with
    | zero => exact ⟨Sum.inl c, rfl⟩
    | succ i =>
      have hlt : rowLength s c (i+1) < rowLength s c i := by simpa using hi
      refine ⟨Sum.inr ⟨(c,i,rowLength s c i - 1), mem_remNodes.mpr ?_⟩, ?_⟩
      · apply removable_iff.mpr
        omega
      · rfl
  have h := Fintype.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)
  simpa [add_comm] using h.symm

private abbrev AddIx (s : Shape r) := ↥(addNodes s)
private abbrev RemIx (s : Shape r) := ↥(remNodes s)

private def up (s : Shape r) (a : AddIx s) : Shape r :=
  insertNode s a.val (mem_addNodes.mp a.property)

private def down (s : Shape r) (a : RemIx s) : Shape r :=
  eraseNode s a.val (mem_remNodes.mp a.property)

private theorem lower_inter {s t : Finset (Node r)} (hs : LowerClosed s) (ht : LowerClosed t) :
    LowerClosed (s ∩ t) := by
  intro a ha i hi j hj
  exact mem_inter.mpr ⟨hs a (mem_inter.mp ha).1 i hi j hj, ht a (mem_inter.mp ha).2 i hi j hj⟩

private theorem lower_union {s t : Finset (Node r)} (hs : LowerClosed s) (ht : LowerClosed t) :
    LowerClosed (s ∪ t) := by
  intro a ha i hi j hj
  rcases mem_union.mp ha with h | h
  · exact mem_union.mpr (Or.inl (hs a h i hi j hj))
  · exact mem_union.mpr (Or.inr (ht a h i hi j hj))

private theorem commute_nodes (s : Finset (Node r)) {a b : Node r} (hab : a ≠ b) :
    insert a (s.erase b) = (insert a s).erase b := by
  ext x
  simp only [mem_insert, mem_erase]
  by_cases h : x = a
  · subst x
    simp [hab]
  · simp [h]

private theorem swap_rem (s : Shape r) (a : AddIx s) (b : RemIx (up s a))
    (hne : a.val ≠ b.val) : RemovableNode s b.val := by
  have hb := (mem_remNodes.mp b.property).1
  change b.val ∈ insert a.val s.val at hb
  refine ⟨(mem_insert.mp hb).resolve_left (Ne.symm hne), ?_⟩
  have h : s.val.erase b.val = s.val ∩ (down (up s a) b).val := by
    ext x
    change x ∈ s.val.erase b.val ↔ x ∈ s.val ∩ (insert a.val s.val).erase b.val
    simp only [mem_erase, mem_inter, mem_insert]
    tauto
  rw [h]
  exact lower_inter s.property (down (up s a) b).property

private theorem swap_add (s : Shape r) (b : RemIx s) (a : AddIx (down s b))
    (hne : a.val ≠ b.val) : Addable s a.val := by
  have ha := (mem_addNodes.mp a.property).1
  change a.val ∉ s.val.erase b.val at ha
  refine ⟨fun hm => ha (mem_erase.mpr ⟨hne, hm⟩), ?_⟩
  have h : insert a.val s.val = s.val ∪ (up (down s b) a).val := by
    ext x
    change x ∈ insert a.val s.val ↔ x ∈ s.val ∪ insert a.val (s.val.erase b.val)
    simp only [mem_erase, mem_union, mem_insert]
    tauto
  rw [h]
  exact lower_union s.property (up (down s b) a).property

private abbrev UpDownIx (s : Shape r) := Σ a : AddIx s, RemIx (up s a)
private abbrev DownUpIx (s : Shape r) := Σ b : RemIx s, AddIx (down s b)
private abbrev OffUD (s : Shape r) := {x : UpDownIx s // x.1.val ≠ x.2.val}
private abbrev OffDU (s : Shape r) := {x : DownUpIx s // x.2.val ≠ x.1.val}

private theorem swap_rem_addable (s : Shape r) (a : AddIx s) (b : RemIx (up s a))
    (hne : a.val ≠ b.val) : Addable (eraseNode s b.val (swap_rem s a b hne)) a.val := by
  refine ⟨fun h => (mem_addNodes.mp a.property).1 (mem_erase.mp h).2, ?_⟩
  change LowerClosed (insert a.val (s.val.erase b.val))
  rw [commute_nodes _ hne]
  exact (down (up s a) b).property

private theorem swap_add_removable (s : Shape r) (b : RemIx s) (a : AddIx (down s b))
    (hne : a.val ≠ b.val) : RemovableNode (insertNode s a.val (swap_add s b a hne)) b.val := by
  refine ⟨mem_insert_of_mem (mem_remNodes.mp b.property).1, ?_⟩
  change LowerClosed ((insert a.val s.val).erase b.val)
  rw [← commute_nodes _ hne]
  exact (up (down s b) a).property

/-- An addition and a removal of distinct nodes can be exchanged. -/
private def offDiagonalEquiv (s : Shape r) : OffUD s ≃ OffDU s where
  toFun x :=
    let b : RemIx s := ⟨x.val.2.val, mem_remNodes.mpr (swap_rem s x.val.1 x.val.2 x.property)⟩
    let a : AddIx (down s b) :=
      ⟨x.val.1.val, mem_addNodes.mpr (swap_rem_addable s x.val.1 x.val.2 x.property)⟩
    ⟨⟨b, a⟩, x.property⟩
  invFun x :=
    let a : AddIx s := ⟨x.val.2.val, mem_addNodes.mpr (swap_add s x.val.1 x.val.2 x.property)⟩
    let b : RemIx (up s a) :=
      ⟨x.val.1.val, mem_remNodes.mpr (swap_add_removable s x.val.1 x.val.2 x.property)⟩
    ⟨⟨a, b⟩, x.property⟩
  left_inv := by rintro ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,hne⟩; rfl
  right_inv := by rintro ⟨⟨⟨b,hb⟩,⟨a,ha⟩⟩,hne⟩; rfl

private def upDownDiagonal (s : Shape r) : {x : UpDownIx s // x.1.val = x.2.val} ≃ AddIx s where
  toFun x := x.val.1
  invFun a := ⟨⟨a, ⟨a.val, mem_remNodes.mpr (add_then_remove s a.val (mem_addNodes.mp a.property))⟩⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨a, ⟨b,hb⟩⟩, he⟩
    change a.val = b at he
    subst b
    rfl
  right_inv _ := rfl

private def downUpDiagonal (s : Shape r) : {x : DownUpIx s // x.2.val = x.1.val} ≃ RemIx s where
  toFun x := x.val.1
  invFun b := ⟨⟨b, ⟨b.val, mem_addNodes.mpr (remove_then_add s b.val (mem_remNodes.mp b.property))⟩⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨b, ⟨a,ha⟩⟩, he⟩
    change a = b.val at he
    subst a
    rfl
  right_inv _ := rfl

private def sumUp (f : Shape r → ℕ) (s : Shape r) : ℕ := ∑ a : AddIx s, f (up s a)
private def sumDown (f : Shape r → ℕ) (s : Shape r) : ℕ := ∑ b : RemIx s, f (down s b)

/-- The local commutation identity for additions and removals. -/
private theorem sumUp_sumDown (f : Shape r → ℕ) (s : Shape r) :
    sumUp (sumDown f) s = sumDown (sumUp f) s + r * f s := by
  classical
  let weightUD : UpDownIx s → ℕ := fun x => f (down (up s x.1) x.2)
  let weightDU : DownUpIx s → ℕ := fun x => f (up (down s x.1) x.2)
  have hUD : ∑ x : {x : UpDownIx s // x.1.val = x.2.val}, weightUD x = (addNodes s).card * f s := by
    calc
      _ = ∑ _a : AddIx s, f s := by
        apply Fintype.sum_equiv (upDownDiagonal s)
        rintro ⟨⟨a, ⟨b,hb⟩⟩, he⟩
        change a.val = b at he
        subst b
        exact congrArg f (erase_insertNode s a.val (mem_addNodes.mp a.property))
      _ = _ := by simp
  have hDU : ∑ x : {x : DownUpIx s // x.2.val = x.1.val}, weightDU x = (remNodes s).card * f s := by
    calc
      _ = ∑ _b : RemIx s, f s := by
        apply Fintype.sum_equiv (downUpDiagonal s)
        rintro ⟨⟨b, ⟨a,ha⟩⟩, he⟩
        change a = b.val at he
        subst a
        exact congrArg f (insert_eraseNode s b.val (mem_remNodes.mp b.property))
      _ = _ := by simp
  have hOff : ∑ x : OffUD s, weightUD x = ∑ x : OffDU s, weightDU x := by
    apply Fintype.sum_equiv (offDiagonalEquiv s)
    intro x
    apply congrArg f
    exact Subtype.ext (commute_nodes s.val x.property).symm
  have hu := Fintype.sum_subtype_add_sum_subtype (fun x : UpDownIx s => x.1.val = x.2.val) weightUD
  have hd := Fintype.sum_subtype_add_sum_subtype (fun x : DownUpIx s => x.2.val = x.1.val) weightDU
  simp only [hUD, hDU, hOff, card_addNodes, Nat.add_mul] at hu hd
  unfold sumUp sumDown
  rw [← Fintype.sum_sigma (f := weightUD), ← Fintype.sum_sigma (f := weightDU), ← hu, ← hd]
  ac_rfl

/-- Walks are held at the final shape from time `n` onward. -/
@[ext] private structure Walk (n : ℕ) (a b : Shape r) where
  atTime : ℕ → Shape r
  start : atTime 0 = a
  finish : ∀ k, n ≤ k → atTime k = b
  step : ∀ k < n, ShapeStep (atTime k) (atTime (k+1))

private abbrev NeighborIx (s : Shape r) := AddIx s ⊕ RemIx s

private def neighbor (s : Shape r) : NeighborIx s → Shape r := Sum.elim (up s) (down s)

private theorem up_card (s : Shape r) (a : AddIx s) : (up s a).val.card = s.val.card + 1 :=
  card_insert_of_notMem (mem_addNodes.mp a.property).1

private theorem down_card (s : Shape r) (a : RemIx s) : (down s a).val.card + 1 = s.val.card :=
  card_erase_add_one (mem_remNodes.mp a.property).1

private theorem neighbor_injective (s : Shape r) : Function.Injective (neighbor s) := by
  classical
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      congr 1
      apply Subtype.ext
      have e : insert a.val s.val = insert b.val s.val := congrArg Subtype.val h
      have hmem : a.val ∈ insert b.val s.val := e ▸ mem_insert_self _ _
      exact (mem_insert.mp hmem).resolve_right (mem_addNodes.mp a.property).1
    | inr b =>
      have e : (up s a).val.card = (down s b).val.card := congrArg (fun x : Shape r => x.val.card) h
      have := up_card s a
      have := down_card s b
      omega
  | inr a =>
    cases y with
    | inl b =>
      have e : (down s a).val.card = (up s b).val.card := congrArg (fun x : Shape r => x.val.card) h
      have := down_card s a
      have := up_card s b
      omega
    | inr b =>
      congr 1
      apply Subtype.ext
      by_contra hne
      have e : s.val.erase a.val = s.val.erase b.val := congrArg Subtype.val h
      have hmem : a.val ∈ s.val.erase b.val := mem_erase.mpr ⟨hne, (mem_remNodes.mp a.property).1⟩
      rw [← e] at hmem
      exact notMem_erase _ _ hmem

private theorem neighbor_step (s : Shape r) (i : NeighborIx s) : ShapeStep s (neighbor s i) := by
  cases i with
  | inl a => exact Or.inl ⟨a.val, mem_addNodes.mp a.property, rfl⟩
  | inr a => exact Or.inr ⟨a.val, mem_remNodes.mp a.property, rfl⟩

private theorem exists_neighbor {a b : Shape r} (h : ShapeStep a b) :
    ∃ i : NeighborIx a, neighbor a i = b := by
  rcases h with ⟨c,hc,he⟩ | ⟨c,hc,he⟩
  · exact ⟨Sum.inl ⟨c, mem_addNodes.mpr hc⟩, Subtype.ext he.symm⟩
  · exact ⟨Sum.inr ⟨c, mem_remNodes.mpr hc⟩, Subtype.ext he.symm⟩

private theorem step_symm {a b : Shape r} (h : ShapeStep a b) : ShapeStep b a := by
  rcases h with ⟨x,hx,he⟩ | ⟨x,hx,he⟩
  · have hb : b = insertNode a x hx := Subtype.ext he
    subst b
    exact Or.inr ⟨x, add_then_remove a x hx, congrArg Subtype.val (erase_insertNode a x hx).symm⟩
  · have hb : b = eraseNode a x hx := Subtype.ext he
    subst b
    exact Or.inl ⟨x, remove_then_add a x hx, congrArg Subtype.val (insert_eraseNode a x hx).symm⟩

private def zeroWalkEquiv (a b : Shape r) : Walk 0 a b ≃ PLift (a = b) where
  toFun w := ⟨w.start.symm.trans (w.finish 0 (Nat.zero_le _))⟩
  invFun h := ⟨fun _ => b, h.down.symm, fun _ _ => rfl, fun _ hlt => by omega⟩
  left_inv w := by ext k; exact (w.finish k (Nat.zero_le _)).symm
  right_inv _ := Subsingleton.elim _ _

private theorem firstStep {n : ℕ} {a b : Shape r} (w : Walk (n+1) a b) :
    ShapeStep a (w.atTime 1) := by
  exact Eq.mp (congrArg (fun s => ShapeStep s (w.atTime 1)) w.start)
    (w.step 0 (Nat.zero_lt_succ n))

private def firstNeighbor {n : ℕ} {a b : Shape r} (w : Walk (n+1) a b) : NeighborIx a :=
  (exists_neighbor (firstStep w)).choose

private theorem neighbor_first {n : ℕ} {a b : Shape r} (w : Walk (n+1) a b) :
    neighbor a (firstNeighbor w) = w.atTime 1 :=
  (exists_neighbor (firstStep w)).choose_spec

private def walkCons {n : ℕ} {a b : Shape r} (i : NeighborIx a)
    (w : Walk n (neighbor a i) b) : Walk (n+1) a b where
  atTime
    | 0 => a
    | k+1 => w.atTime k
  start := rfl
  finish k h := by
    cases k with
    | zero => omega
    | succ k => exact w.finish k (by omega)
  step k h := by
    cases k with
    | zero =>
      change ShapeStep a (w.atTime 0)
      rw [w.start]
      exact neighbor_step a i
    | succ k => exact w.step k (by omega)

private theorem walk_heq {n : ℕ} {a b c d : Shape r} {w : Walk n a b} {v : Walk n c d}
    (ha : a = c) (hb : b = d) (h : ∀ k, w.atTime k = v.atTime k) : HEq w v := by
  subst c
  subst d
  exact heq_of_eq (Walk.ext (funext h))

private def succWalkEquiv (n : ℕ) (a b : Shape r) :
    Walk (n+1) a b ≃ Σ i : NeighborIx a, Walk n (neighbor a i) b where
  toFun w := ⟨firstNeighbor w, ⟨fun k => w.atTime (k+1), (neighbor_first w).symm,
    fun k h => w.finish (k+1) (by omega), fun k h => w.step (k+1) (by omega)⟩⟩
  invFun x := walkCons x.1 x.2
  left_inv w := by
    ext k
    cases k with
    | zero => exact w.start.symm
    | succ k => rfl
  right_inv := by
    rintro ⟨i,w⟩
    have hi : firstNeighbor (walkCons i w) = i :=
      neighbor_injective a ((neighbor_first (walkCons i w)).trans w.start)
    apply Sigma.ext hi
    exact walk_heq (congrArg (neighbor a) hi) rfl (fun _ => rfl)

private instance finiteWalk (n : ℕ) (a b : Shape r) : Finite (Walk n a b) := by
  induction n generalizing a with
  | zero => exact Finite.of_equiv _ (zeroWalkEquiv a b).symm
  | succ n ih =>
    let (i : NeighborIx a) : Finite (Walk n (neighbor a i) b) := ih _
    exact Finite.of_equiv _ (succWalkEquiv n a b).symm

private def stepSum (f : Shape r → ℕ) (s : Shape r) : ℕ := sumUp f s + sumDown f s

private def emptyIndicator (s : Shape r) : ℕ := by
  classical
  exact if s = emptyShape r then 1 else 0

private def walkCount (r : ℕ) : ℕ → Shape r → ℕ
  | 0 => emptyIndicator
  | n+1 => stepSum (walkCount r n)

private theorem card_walk (n : ℕ) (a : Shape r) :
    Nat.card (Walk n a (emptyShape r)) = walkCount r n a := by
  classical
  induction n generalizing a with
  | zero =>
    rw [Nat.card_congr (zeroWalkEquiv a (emptyShape r))]
    by_cases h : a = emptyShape r
    · let : Unique (PLift (a = emptyShape r)) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
      simp [walkCount, emptyIndicator, h]
    · let : IsEmpty (PLift (a = emptyShape r)) := ⟨fun x => h x.down⟩
      simp [walkCount, emptyIndicator, h]
  | succ n ih =>
    rw [Nat.card_congr (succWalkEquiv n a (emptyShape r)), Nat.card_sigma]
    simp only [ih, Fintype.sum_sum_type, walkCount, stepSum, sumUp, sumDown, neighbor, Sum.elim_inl, Sum.elim_inr]

private theorem sumDown_empty (f : Shape r → ℕ) : sumDown f (emptyShape r) = 0 := by
  classical
  have : IsEmpty (RemIx (emptyShape r)) := ⟨fun b => by
    have hm := (mem_remNodes.mp b.property).1
    simp [emptyShape] at hm⟩
  simp [sumDown]

private theorem sumUp_indicator : sumUp (emptyIndicator (r := r)) = 0 := by
  classical
  funext s
  unfold sumUp emptyIndicator
  apply Finset.sum_eq_zero
  intro a _
  have h : up s a ≠ emptyShape r := by
    intro he
    have := up_card s a
    rw [he] at this
    simp [emptyShape] at this
  simp [h]

private theorem sumUp_stepSum (f : Shape r → ℕ) (s : Shape r) :
    sumUp (stepSum f) s = stepSum (sumUp f) s + r * f s := by
  have h : sumUp (stepSum f) s = sumUp (sumUp f) s + sumUp (sumDown f) s := by
    unfold stepSum sumUp
    exact Finset.sum_add_distrib
  rw [h, sumUp_sumDown, stepSum, Nat.add_assoc]

private theorem stepSum_scale (c : ℕ) (f : Shape r → ℕ) (s : Shape r) :
    stepSum (fun a => c * f a) s = c * stepSum f s := by
  simp [stepSum, sumUp, sumDown, Finset.mul_sum, Nat.mul_add]

private theorem sumUp_walkCount (n : ℕ) (s : Shape r) :
    sumUp (walkCount r (n+1)) s = ((n+1)*r) * walkCount r n s := by
  induction n generalizing s with
  | zero =>
    change sumUp (stepSum emptyIndicator) s = (1*r) * emptyIndicator s
    rw [sumUp_stepSum, sumUp_indicator]
    simp [stepSum, sumUp, sumDown]
  | succ n ih =>
    change sumUp (stepSum (walkCount r (n+1))) s = _
    rw [sumUp_stepSum, show sumUp (walkCount r (n+1)) = _ from funext ih, stepSum_scale]
    change ((n+1)*r) * walkCount r (n+1) s + r * walkCount r (n+1) s = _
    ring

private theorem even_walkCount (r n : ℕ) :
    walkCount r (2*n) (emptyShape r) = r^n * oddPairingCount n := by
  induction n with
  | zero => simp [walkCount, emptyIndicator, oddPairingCount]
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    change stepSum (walkCount r (2*n+1)) (emptyShape r) = _
    rw [stepSum, sumDown_empty, add_zero, sumUp_walkCount, ih, pow_succ]
    simp only [oddPairingCount, Finset.prod_range_succ]
    ring

private def updownWalk {n : ℕ} (b : Shape r) (p : Updown r n b) : Walk n (emptyShape r) b where
  atTime k := p.val ⟨min k n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  start := by simpa using p.property.1
  finish k hk := by
    simpa only [min_eq_right hk, Fin.last] using p.property.2.1
  step k hk := by
    let i : Fin n := ⟨k,hk⟩
    have h₀ : (⟨min k n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n+1)) = i.castSucc :=
      Fin.ext (min_eq_left (Nat.le_of_lt hk))
    have h₁ : (⟨min (k+1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n+1)) = i.succ :=
      Fin.ext (min_eq_left (Nat.succ_le_of_lt hk))
    rw [h₀, h₁]
    exact p.property.2.2 i

private def walkUpdown {n : ℕ} (b : Shape r) (w : Walk n (emptyShape r) b) : Updown r n b :=
  ⟨fun k => w.atTime k.val, w.start, w.finish n le_rfl, fun k => w.step k.val k.isLt⟩

private def updownEquiv (n : ℕ) (b : Shape r) : Updown r n b ≃ Walk n (emptyShape r) b where
  toFun := updownWalk b
  invFun := walkUpdown b
  left_inv p := by
    apply Subtype.ext
    funext k
    change p.val ⟨min k.val n, _⟩ = p.val k
    have h : (⟨min k.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n+1)) = k :=
      Fin.ext (min_eq_left (Nat.le_of_lt_succ k.isLt))
    exact congrArg p.val h
  right_inv w := by
    ext k
    change w.atTime (min k n) = w.atTime k
    rcases le_total k n with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, w.finish n le_rfl, w.finish k h]

private def reverseWalk {n : ℕ} {a b : Shape r} (w : Walk n a b) : Walk n b a where
  atTime k := w.atTime (n-k)
  start := by simpa using w.finish n le_rfl
  finish k hk := by simpa [Nat.sub_eq_zero_of_le hk] using w.start
  step k hk := by
    have hlt : n-(k+1) < n := by omega
    have he : n-(k+1)+1 = n-k := by omega
    simpa only [he] using step_symm (w.step (n-(k+1)) hlt)

private theorem reverse_reverse {n : ℕ} {a b : Shape r} (w : Walk n a b) :
    reverseWalk (reverseWalk w) = w := by
  ext k
  by_cases hk : k ≤ n
  · change w.atTime (n-(n-k)) = w.atTime k
    congr 1
    omega
  · exact ((reverseWalk (reverseWalk w)).finish k (by omega)).trans (w.finish k (by omega)).symm

private def reverseEquiv (n : ℕ) (a b : Shape r) : Walk n a b ≃ Walk n b a where
  toFun := reverseWalk
  invFun := reverseWalk
  left_inv := reverse_reverse
  right_inv := reverse_reverse

private def leftWalk {m n : ℕ} {a b : Shape r} (w : Walk (m+n) a b) : Walk m a (w.atTime m) where
  atTime k := w.atTime (min k m)
  start := by simpa using w.start
  finish k hk := by rw [min_eq_right hk]
  step k hk := by
    rw [min_eq_left (Nat.le_of_lt hk), min_eq_left (Nat.succ_le_of_lt hk)]
    exact w.step k (by omega)

private def rightWalk {m n : ℕ} {a b : Shape r} (w : Walk (m+n) a b) : Walk n (w.atTime m) b where
  atTime k := w.atTime (m+k)
  start := rfl
  finish k hk := w.finish (m+k) (by omega)
  step k hk := w.step (m+k) (by omega)

private def joinWalk {m n : ℕ} {a b c : Shape r} (u : Walk m a b) (v : Walk n b c) :
    Walk (m+n) a c where
  atTime k := if k ≤ m then u.atTime k else v.atTime (k-m)
  start := by simpa using u.start
  finish k hk := by
    by_cases hkm : k ≤ m
    · have hkn : n = 0 := by omega
      have hke : k = m := by omega
      subst n
      subst k
      rw [if_pos le_rfl, u.finish m le_rfl, ← v.start, v.finish 0 le_rfl]
    · rw [if_neg hkm, v.finish (k-m) (by omega)]
  step k hk := by
    by_cases hlt : k < m
    · rw [if_pos (Nat.le_of_lt hlt), if_pos (Nat.succ_le_of_lt hlt)]
      exact u.step k hlt
    · rcases eq_or_lt_of_le (Nat.le_of_not_gt hlt) with hEq | hgt
      · subst m
        have he : k+1-k = 1 := by omega
        rw [if_pos le_rfl, if_neg (by omega), u.finish k le_rfl, he]
        exact Eq.mp (congrArg (fun s => ShapeStep s (v.atTime 1)) v.start) (v.step 0 (by omega))
      · rw [if_neg (by omega), if_neg (by omega)]
        have he : k+1-m = k-m+1 := by omega
        rw [he]
        exact v.step (k-m) (by omega)

private theorem walk_pair_heq {m n : ℕ} {a b b' c : Shape r} {u : Walk m a b} {v : Walk n b c}
    {u' : Walk m a b'} {v' : Walk n b' c} (h : b = b')
    (hu : ∀ k, u.atTime k = u'.atTime k) (hv : ∀ k, v.atTime k = v'.atTime k) :
      HEq (u,v) (u',v') := by
  subst b'
  exact heq_of_eq (Prod.ext (Walk.ext (funext hu)) (Walk.ext (funext hv)))

private def splitEquiv (m n : ℕ) (a c : Shape r) :
    Walk (m+n) a c ≃ Σ b : Shape r, Walk m a b × Walk n b c where
  toFun w := ⟨w.atTime m, leftWalk w, rightWalk w⟩
  invFun w := joinWalk w.2.1 w.2.2
  left_inv w := by
    ext k
    change (if k ≤ m then w.atTime (min k m) else w.atTime (m+(k-m))) = w.atTime k
    by_cases hk : k ≤ m
    · rw [if_pos hk, min_eq_left hk]
    · rw [if_neg hk, show m+(k-m) = k by omega]
  right_inv := by
    rintro ⟨b,u,v⟩
    have hb : (joinWalk u v).atTime m = b := by
      change (if m ≤ m then u.atTime m else v.atTime (m-m)) = b
      rw [if_pos le_rfl, u.finish m le_rfl]
    apply Sigma.ext hb
    apply walk_pair_heq hb
    · intro k
      change (if min k m ≤ m then u.atTime (min k m) else v.atTime (min k m-m)) = u.atTime k
      rw [if_pos (min_le_right _ _)]
      rcases le_total k m with hk | hk
      · rw [min_eq_left hk]
      · rw [min_eq_right hk, u.finish m le_rfl, u.finish k hk]
    · intro k
      change (if m+k ≤ m then u.atTime (m+k) else v.atTime (m+k-m)) = v.atTime k
      cases k with
      | zero => rw [Nat.add_zero, if_pos le_rfl, u.finish m le_rfl, v.start]
      | succ k => rw [if_neg (by omega), show m+(k+1)-m = k+1 by omega]

private theorem walk_rank {n : ℕ} {b : Shape r} (w : Walk n (emptyShape r) b) :
    ∃ m : ℕ, b.val.card + 2*m = n := by
  have rankAt (k : ℕ) (hk : k ≤ n) : ∃ m : ℕ, (w.atTime k).val.card + 2*m = k := by
    induction k with
    | zero => exact ⟨0, by simp [w.start, emptyShape]⟩
    | succ k ih =>
      obtain ⟨m,hm⟩ := ih (by omega)
      obtain ⟨i,hi⟩ := exists_neighbor (w.step k (by omega))
      cases i with
      | inl a =>
        have hc := up_card (w.atTime k) a
        change up (w.atTime k) a = w.atTime (k+1) at hi
        rw [hi] at hc
        exact ⟨m, by omega⟩
      | inr a =>
        have hc := down_card (w.atTime k) a
        change down (w.atTime k) a = w.atTime (k+1) at hi
        rw [hi] at hc
        exact ⟨m+1, by omega⟩
  simpa only [w.finish n le_rfl] using rankAt n le_rfl

private def terminalPair {n : ℕ} (m : Fin (n/2+1)) (s : Shape r) (hs : s.val.card = n-2*m.val)
    (p : Updown r n s × Updown r n s) : TerminalPathPairs r n := ⟨m, ⟨s,hs⟩, p⟩

private theorem terminalPair_eq {n : ℕ} {m m' : Fin (n/2+1)} (hm : m = m') (s : Shape r)
    {hs : s.val.card = n-2*m.val} {hs' : s.val.card = n-2*m'.val}
    (p : Updown r n s × Updown r n s) : terminalPair m s hs p = terminalPair m' s hs' p := by
  subst m'
  rfl

/-- The endpoint determines the number of removals in either path. -/
private def midpointEquiv (r n : ℕ) :
    TerminalPathPairs r n ≃ Σ b : Shape r, Updown r n b × Updown r n b where
  toFun p := ⟨p.2.1.val, p.2.2⟩
  invFun p := by
    have he := walk_rank (updownWalk p.1 p.2.1)
    let m := (n-p.1.val.card)/2
    have hm : m < n/2+1 := by dsimp [m]; omega
    have hs : p.1.val.card = n-2*m := by
      obtain ⟨k,hk⟩ := he
      dsimp [m]
      omega
    exact terminalPair ⟨m,hm⟩ p.1 hs p.2
  left_inv := by
    rintro ⟨m,⟨s,hs⟩,p⟩
    change terminalPair ⟨(n-s.val.card)/2,_⟩ s _ p = terminalPair m s hs p
    apply terminalPair_eq
    apply Fin.ext
    change (n-s.val.card)/2 = m.val
    have hm := m.isLt
    omega
  right_inv := by rintro ⟨s,p⟩; rfl

private def closedWalkEquiv (r n : ℕ) :
    TerminalPathPairs r n ≃ Walk (n+n) (emptyShape r) (emptyShape r) :=
  (midpointEquiv r n).trans <|
    (Equiv.sigmaCongrRight fun b => (updownEquiv n b).prodCongr
      ((updownEquiv n b).trans (reverseEquiv n (emptyShape r) b))).trans <|
    (splitEquiv n n (emptyShape r) (emptyShape r)).symm

end UpdownSquareSumProof

open UpdownSquareSumProof in
theorem solution (r n : ℕ) (_hr : 1 ≤ r) (_hn : 1 ≤ n) :
    Finite (TerminalPathPairs r n) ∧
      Nat.card (TerminalPathPairs r n) = r^n * oddPairingCount n := by
  refine ⟨Finite.of_equiv _ (closedWalkEquiv r n).symm, ?_⟩
  rw [Nat.card_congr (closedWalkEquiv r n), card_walk, ← two_mul]
  exact even_walkCount r n
