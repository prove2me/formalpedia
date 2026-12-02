-- Prove2me | solution 1 for sudoku16_xor_grid_requires_81_clues
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T15:25:40.564163+00:00
-- url     : https://prove2.me/submissions/62aaf3c2-4ea9-4f2a-a41f-bb756b08ffcc

import Definitions.hex_71.hex_28.Def_sudoku16_xor_clause_model
import Theorems.hex_76.hex_2a.Thm_sudoku16_xor_deduction_9904_13403
import Theorems.hex_e5.hex_e1.Thm_sudoku16_xor_deduction_13404_16903
import Theorems.hex_ba.hex_ce.Thm_sudoku16_xor_deduction_16904_19376
import Theorems.hex_79.hex_1a.Thm_sudoku16_xor_deduction_19377_21775
import Theorems.hex_24.hex_71.Thm_sudoku16_xor_deduction_21776_24398
import Theorems.hex_9e.hex_a8.Thm_sudoku16_xor_deduction_24399_27250
import Theorems.hex_3e.hex_54.Thm_sudoku16_xor_deduction_27251_29751
import Theorems.hex_f1.hex_ac.Thm_sudoku16_xor_deduction_29752_31861
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.BitIndices


set_option autoImplicit false

namespace Sudoku81

abbrev Q := Fin 4
abbrev Cell := Q × Q × Q × Q
abbrev Symbol := Q × Q
abbrev Grid := Cell → Symbol

/-- The first and third coordinates identify the band and stack. -/
def Valid (g : Grid) : Prop :=
  (∀ a b c d c' d', g (a, b, c, d) = g (a, b, c', d') → c = c' ∧ d = d') ∧
  (∀ a b c d a' b', g (a, b, c, d) = g (a', b', c, d) → a = a' ∧ b = b') ∧
  (∀ a b c d b' d', g (a, b, c, d) = g (a, b', c, d') → b = b' ∧ d = d')

def Determines (g : Grid) (clues : Finset Cell) : Prop :=
  ∀ other : Grid, Valid other → (∀ p ∈ clues, other p = g p) → other = g

def xor4 (x y : Q) : Q := ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩

private theorem xor_left_cancel : ∀ a b c : Q, xor4 a b = xor4 a c → b = c := by decide
private theorem xor_right_cancel : ∀ a b c : Q, xor4 b a = xor4 c a → b = c := by decide
private theorem xor_comm : ∀ a b : Q, xor4 a b = xor4 b a := by decide

def grid : Grid := fun (a, b, c, d) => (xor4 a d, xor4 b c)

def Latin (f : Q → Q → Q) : Prop :=
  (∀ a, Function.Injective (f a)) ∧ (∀ b, Function.Injective (fun a => f a b))

theorem xor_latin : Latin xor4 :=
  ⟨fun a _ _ h => xor_left_cancel a _ _ h, fun b _ _ h => xor_right_cancel b _ _ h⟩

/-- Replace a panel indexed by the band and the column within a stack. -/
def replaceSecond (a₀ d₀ : Q) (f : Q → Q → Q) : Grid :=
  fun (a, b, c, d) => (xor4 a d, if a = a₀ ∧ d = d₀ then f b c else xor4 b c)

theorem replaceSecond_valid (a₀ d₀ : Q) (f : Q → Q → Q) (hf : Latin f) :
    Valid (replaceSecond a₀ d₀ f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d c' d' h
    have hd := xor_left_cancel a d d' (congrArg Prod.fst h)
    subst d'
    have h' := congrArg Prod.snd h
    by_cases test : a = a₀ ∧ d = d₀
    · exact ⟨hf.1 b (by simpa [replaceSecond, test] using h'), rfl⟩
    · exact ⟨xor_left_cancel b c c' (by simpa [replaceSecond, test] using h'), rfl⟩
  · intro a b c d a' b' h
    have ha := xor_right_cancel d a a' (congrArg Prod.fst h)
    subst a'
    have h' := congrArg Prod.snd h
    by_cases test : a = a₀ ∧ d = d₀
    · exact ⟨rfl, hf.2 c (by simpa [replaceSecond, test] using h')⟩
    · exact ⟨rfl, xor_right_cancel c b b' (by simpa [replaceSecond, test] using h')⟩
  · intro a b c d b' d' h
    have hd := xor_left_cancel a d d' (congrArg Prod.fst h)
    subst d'
    have h' := congrArg Prod.snd h
    by_cases test : a = a₀ ∧ d = d₀
    · exact ⟨hf.2 c (by simpa [replaceSecond, test] using h'), rfl⟩
    · exact ⟨xor_right_cancel c b b' (by simpa [replaceSecond, test] using h'), rfl⟩

theorem grid_valid : Valid grid := by
  have eq : replaceSecond 0 0 xor4 = grid := by
    funext p
    rcases p with ⟨a, b, c, d⟩
    simp [replaceSecond, grid]
  exact eq ▸ replaceSecond_valid 0 0 xor4 xor_latin

/-- Replacing the first symbol coordinate respects the same three house rules. -/
def replaceFirst (b₀ c₀ : Q) (f : Q → Q → Q) : Grid :=
  fun (a, b, c, d) => (if b = b₀ ∧ c = c₀ then f a d else xor4 a d, xor4 b c)

theorem replaceFirst_valid (b₀ c₀ : Q) (f : Q → Q → Q) (hf : Latin f) :
    Valid (replaceFirst b₀ c₀ f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d c' d' h
    have hc := xor_left_cancel b c c' (congrArg Prod.snd h)
    subst c'
    have h' := congrArg Prod.fst h
    by_cases test : b = b₀ ∧ c = c₀
    · exact ⟨rfl, hf.1 a (by simpa [replaceFirst, test] using h')⟩
    · exact ⟨rfl, xor_left_cancel a d d' (by simpa [replaceFirst, test] using h')⟩
  · intro a b c d a' b' h
    have hb := xor_right_cancel c b b' (congrArg Prod.snd h)
    subst b'
    have h' := congrArg Prod.fst h
    by_cases test : b = b₀ ∧ c = c₀
    · exact ⟨hf.2 d (by simpa [replaceFirst, test] using h'), rfl⟩
    · exact ⟨xor_right_cancel d a a' (by simpa [replaceFirst, test] using h'), rfl⟩
  · intro a b c d b' d' h
    have hb := xor_right_cancel c b b' (congrArg Prod.snd h)
    subst b'
    have h' := congrArg Prod.fst h
    by_cases test : b = b₀ ∧ c = c₀
    · exact ⟨rfl, hf.1 a (by simpa [replaceFirst, test] using h')⟩
    · exact ⟨rfl, xor_left_cancel a d d' (by simpa [replaceFirst, test] using h')⟩

theorem hits_changed {clues : Finset Cell} {other : Grid}
    (h : Determines grid clues) (hv : Valid other) (hne : other ≠ grid) :
    ∃ p ∈ clues, other p ≠ grid p := by
  classical
  by_contra hn
  apply hne (h other hv ?_)
  intro p hp
  by_contra hp'
  exact hn ⟨p, hp, hp'⟩


def rowOf (p : Cell) : Q × Q := (p.1, p.2.1)
def columnOf (p : Cell) : Q × Q := (p.2.2.1, p.2.2.2)
def boxOf (p : Cell) : Q × Q := (p.1, p.2.2.1)

def InjectiveIn (g : Grid) (house : Cell → Q × Q) : Prop :=
  ∀ p q, house p = house q → g p = g q → p = q

theorem valid_iff (g : Grid) :
    Valid g ↔ InjectiveIn g rowOf ∧ InjectiveIn g columnOf ∧ InjectiveIn g boxOf := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b, c, d⟩ ⟨u, v, w, z⟩ hr hg
      change (a,b) = (u,v) at hr
      have ⟨ha,hb⟩ := Prod.mk.inj hr
      subst u; subst v
      obtain ⟨hc,hd⟩ := h.1 a b c d w z hg
      subst w; subst z
      rfl
    · rintro ⟨a, b, c, d⟩ ⟨u, v, w, z⟩ hc hg
      change (c,d) = (w,z) at hc
      have ⟨hx,hy⟩ := Prod.mk.inj hc
      subst w; subst z
      obtain ⟨ha,hb⟩ := h.2.1 a b c d u v hg
      subst u; subst v
      rfl
    · rintro ⟨a, b, c, d⟩ ⟨u, v, w, z⟩ hh hg
      change (a,c) = (u,w) at hh
      have ⟨hx,hy⟩ := Prod.mk.inj hh
      subst u; subst w
      obtain ⟨hb,hd⟩ := h.2.2 a b c d v z hg
      subst v; subst z
      rfl
  · rintro ⟨hr, hc, hb⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d u v eq
      have h := hr (a,b,c,d) (a,b,u,v) rfl eq
      exact ⟨congrArg (fun p : Cell => p.2.2.1) h, congrArg (fun p : Cell => p.2.2.2) h⟩
    · intro a b c d u v eq
      have h := hc (a,b,c,d) (u,v,c,d) rfl eq
      exact ⟨congrArg (fun p : Cell => p.1) h, congrArg (fun p : Cell => p.2.1) h⟩
    · intro a b c d u v eq
      have h := hb (a,b,c,d) (a,u,c,v) rfl eq
      exact ⟨congrArg (fun p : Cell => p.2.1) h, congrArg (fun p : Cell => p.2.2.2) h⟩

private theorem xor_assoc' : ∀ a b c : Q, xor4 (xor4 a b) c = xor4 a (xor4 b c) := by decide
private theorem xor_swap : ∀ a b c : Q, xor4 (xor4 a b) c = xor4 (xor4 a c) b := by decide

def rowMate (x y : Q) : Cell → Cell :=
  fun (a,b,c,d) => (a,b,xor4 c y,xor4 d x)
def colMate (x y : Q) : Cell → Cell :=
  fun (a,b,c,d) => (xor4 a x,xor4 b y,c,d)
def boxMate (x y : Q) : Cell → Cell :=
  fun (a,b,c,d) => (a,xor4 b y,c,xor4 d x)

def toggle (x y : Q) (v : Symbol) : Symbol := (xor4 v.1 x, xor4 v.2 y)

def switch (x y : Q) (support : Finset Cell) (p : Cell) : Symbol :=
  if p ∈ support then toggle x y (grid p) else grid p

private theorem mate_preserves (house : Cell → Q × Q) (mate : Cell → Cell)
    (x y : Q) (support : Finset Cell)
    (hg : InjectiveIn grid house) (hi : Function.Injective mate)
    (hs : ∀ p ∈ support, mate p ∈ support)
    (hh : ∀ p, house (mate p) = house p)
    (hv : ∀ p, grid (mate p) = toggle x y (grid p)) :
    InjectiveIn (switch x y support) house := by
  intro p q hpq hval
  unfold switch at hval
  by_cases hp : p ∈ support <;> by_cases hq : q ∈ support
  · rw [if_pos hp, if_pos hq, ← hv p, ← hv q] at hval
    exact hi (hg _ _ (by rw [hh, hh, hpq]) hval)
  · rw [if_pos hp, if_neg hq, ← hv p] at hval
    have eq := hg (mate p) q (by rw [hh, hpq]) hval
    exact False.elim (hq (eq ▸ hs p hp))
  · rw [if_neg hp, if_pos hq, ← hv q] at hval
    have eq := hg p (mate q) (by rw [hh, hpq]) hval
    exact False.elim (hp (eq.symm ▸ hs q hq))
  · rw [if_neg hp, if_neg hq] at hval
    exact hg _ _ hpq hval

theorem switch_valid (x y : Q) (support : Finset Cell)
    (hr : ∀ p ∈ support, rowMate x y p ∈ support)
    (hc : ∀ p ∈ support, colMate x y p ∈ support)
    (hb : ∀ p ∈ support, boxMate x y p ∈ support) :
    Valid (switch x y support) := by
  obtain ⟨hrow,hcol,hbox⟩ := (valid_iff grid).mp grid_valid
  apply (valid_iff _).mpr
  refine ⟨mate_preserves rowOf (rowMate x y) x y support hrow ?_ hr ?_ ?_,
    mate_preserves columnOf (colMate x y) x y support hcol ?_ hc ?_ ?_,
    mate_preserves boxOf (boxMate x y) x y support hbox ?_ hb ?_ ?_⟩
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
    simp only [rowMate, Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,hc,hd⟩ := eq
    rw [xor_right_cancel y _ _ hc, xor_right_cancel x _ _ hd]
  · rintro ⟨a,b,c,d⟩; rfl
  · rintro ⟨a,b,c,d⟩
    simp [rowMate, grid, toggle, xor_assoc']
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
    simp only [colMate, Prod.mk.injEq] at eq
    obtain ⟨ha,hb,rfl,rfl⟩ := eq
    rw [xor_right_cancel x _ _ ha, xor_right_cancel y _ _ hb]
  · rintro ⟨a,b,c,d⟩; rfl
  · rintro ⟨a,b,c,d⟩
    simp [colMate, grid, toggle, xor_swap]
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
    simp only [boxMate, Prod.mk.injEq] at eq
    obtain ⟨rfl,hb,rfl,hd⟩ := eq
    rw [xor_right_cancel y _ _ hb, xor_right_cancel x _ _ hd]
  · rintro ⟨a,b,c,d⟩; rfl
  · rintro ⟨a,b,c,d⟩
    simp [boxMate, grid, toggle, xor_swap, xor_assoc']
    rw [xor_comm d x]

theorem must_hit_switch {clues support : Finset Cell} {x y : Q}
    (h : Determines grid clues) (hne : support.Nonempty) (hxy : (x,y) ≠ (0,0))
    (hr : ∀ p ∈ support, rowMate x y p ∈ support)
    (hc : ∀ p ∈ support, colMate x y p ∈ support)
    (hb : ∀ p ∈ support, boxMate x y p ∈ support) :
    ∃ p ∈ clues, p ∈ support := by
  have zero : ∀ a : Q, xor4 a 0 = a := by decide
  obtain ⟨p,hp⟩ := hne
  have diff : switch x y support ≠ grid := by
    intro eq
    have rel := congrFun eq p
    rw [switch, if_pos hp] at rel
    have h1 := congrArg Prod.fst rel
    have h2 := congrArg Prod.snd rel
    change xor4 (grid p).1 x = (grid p).1 at h1
    change xor4 (grid p).2 y = (grid p).2 at h2
    exact hxy (Prod.ext (xor_left_cancel _ _ 0 (h1.trans (zero _).symm))
      (xor_left_cancel _ _ 0 (h2.trans (zero _).symm)))
  obtain ⟨q,hq,hval⟩ := hits_changed h (switch_valid x y support hr hc hb) diff
  refine ⟨q,hq,?_⟩
  by_contra hn
  exact hval (if_neg hn)



theorem must_hit_second {clues : Finset Cell} (h : Determines grid clues)
    (a₀ d₀ : Q) (f : Q → Q → Q) (hf : Latin f) (hdiff : f ≠ xor4) :
    ∃ b c, (a₀,b,c,d₀) ∈ clues ∧ f b c ≠ xor4 b c := by
  have hd : replaceSecond a₀ d₀ f ≠ grid := by
    intro eq
    apply hdiff
    funext b c
    have e := congrArg Prod.snd (congrFun eq (a₀,b,c,d₀))
    simpa [replaceSecond, grid] using e
  obtain ⟨⟨a,b,c,d⟩,hp,hval⟩ := hits_changed h (replaceSecond_valid a₀ d₀ f hf) hd
  by_cases test : a = a₀ ∧ d = d₀
  · obtain ⟨rfl,rfl⟩ := test
    exact ⟨b,c,hp,by simpa [replaceSecond, grid] using hval⟩
  · exact False.elim (hval (by simp [replaceSecond, grid, test]))

theorem must_hit_first {clues : Finset Cell} (h : Determines grid clues)
    (b₀ c₀ : Q) (f : Q → Q → Q) (hf : Latin f) (hdiff : f ≠ xor4) :
    ∃ a d, (a,b₀,c₀,d) ∈ clues ∧ f a d ≠ xor4 a d := by
  have hd : replaceFirst b₀ c₀ f ≠ grid := by
    intro eq
    apply hdiff
    funext a d
    have e := congrArg Prod.fst (congrFun eq (a,b₀,c₀,d))
    simpa [replaceFirst, grid] using e
  obtain ⟨⟨a,b,c,d⟩,hp,hval⟩ := hits_changed h (replaceFirst_valid b₀ c₀ f hf) hd
  by_cases test : b = b₀ ∧ c = c₀
  · obtain ⟨rfl,rfl⟩ := test
    exact ⟨a,d,hp,by simpa [replaceFirst, grid] using hval⟩
  · exact False.elim (hval (by simp [replaceFirst, grid, test]))


end Sudoku81



namespace Sudoku81

abbrev Pair := Q × Q

def panelKey (second : Bool) (p : Cell) : Pair :=
  if second then (p.1, p.2.2.2) else (p.2.1, p.2.2.1)

def slot (second : Bool) (key t : Pair) : Cell :=
  if second then (key.1,t.1,t.2,key.2) else (t.1,key.1,key.2,t.2)

def selected (clues : Finset Cell) (second : Bool) (key : Pair) : Finset Pair :=
  Finset.univ.filter fun t => slot second key t ∈ clues

theorem selected_card (clues : Finset Cell) (second : Bool) (key : Pair) :
    (selected clues second key).card = (clues.filter (fun p => panelKey second p = key)).card := by
  apply Finset.card_bij (fun t _ => slot second key t)
  · intro t h
    rcases key with ⟨a,b⟩
    cases second <;> simpa [selected,slot,panelKey] using h
  · intro x hx y hy eq
    cases second <;> simpa [slot,Prod.ext_iff] using eq
  · rintro ⟨a,b,c,d⟩ h
    rcases key with ⟨u,v⟩
    cases second
    · obtain ⟨hp,rfl,rfl⟩ := (show (a,b,c,d) ∈ clues ∧ b = u ∧ c = v by simpa [panelKey] using h)
      exact ⟨(a,d),by simpa [selected,slot] using hp,rfl⟩
    · obtain ⟨hp,rfl,rfl⟩ := (show (a,b,c,d) ∈ clues ∧ a = u ∧ d = v by simpa [panelKey] using h)
      exact ⟨(b,c),by simpa [selected,slot] using hp,rfl⟩

theorem sum_selected (clues : Finset Cell) (second : Bool) :
    ∑ k : Pair, (selected clues second k).card = clues.card := by
  simp_rw [selected_card]
  exact (Finset.card_eq_sum_card_fiberwise (f := panelKey second)
    (t := Finset.univ) (s := clues) (fun _ _ => Finset.mem_univ _)).symm

theorem five_each {clues : Finset Cell} {second : Bool} (total : clues.card ≤ 80)
    (lower : ∀ k, 5 ≤ (selected clues second k).card) (k : Pair) :
    (selected clues second k).card = 5 := by
  by_contra hn
  have strict : (∑ _ : Pair, (5 : Nat)) < ∑ j : Pair, (selected clues second j).card :=
    Finset.sum_lt_sum (fun j _ => lower j) ⟨k,Finset.mem_univ _,by have := lower k; omega⟩
  rw [sum_selected] at strict
  have card : (∑ _ : Pair, (5 : Nat)) = 80 := by decide
  omega

def moveCell (u v : Q ≃ Q) : Cell ≃ Cell where
  toFun := fun (a,b,c,d) => (a,u b,v c,d)
  invFun := fun (a,b,c,d) => (a,u.symm b,v.symm c,d)
  left_inv := by rintro ⟨a,b,c,d⟩; simp
  right_inv := by rintro ⟨a,b,c,d⟩; simp

def moveSymbol (w : Q ≃ Q) : Symbol ≃ Symbol := Equiv.prodCongr (Equiv.refl _) w

theorem determines_move {clues : Finset Cell} (hd : Determines grid clues)
    (u v w : Q ≃ Q) (hx : ∀ b c, w (xor4 b c) = xor4 (u b) (v c)) :
    Determines grid (clues.map (moveCell u v).toEmbedding) := by
  intro other hv hclues
  let back : Grid := fun p => (moveSymbol w).symm (other (moveCell u v p))
  have hb : Valid back := by
    refine ⟨?_,?_,?_⟩
    · intro a b c d c' d' he
      obtain ⟨h1,h2⟩ := hv.1 a (u b) (v c) d (v c') d' ((moveSymbol w).symm.injective he)
      exact ⟨v.injective h1,h2⟩
    · intro a b c d a' b' he
      obtain ⟨h1,h2⟩ := hv.2.1 a (u b) (v c) d a' (u b') ((moveSymbol w).symm.injective he)
      exact ⟨h1,u.injective h2⟩
    · intro a b c d b' d' he
      obtain ⟨h1,h2⟩ := hv.2.2 a (u b) (v c) d (u b') d' ((moveSymbol w).symm.injective he)
      exact ⟨u.injective h1,h2⟩
  have commute (p : Cell) : (moveSymbol w) (grid p) = grid (moveCell u v p) := by
    rcases p with ⟨a,b,c,d⟩
    exact Prod.ext rfl (hx b c)
  have eq := hd back hb (by
    intro p hp
    change (moveSymbol w).symm (other (moveCell u v p)) = grid p
    have same : other (moveCell u v p) = grid (moveCell u v p) :=
      hclues (moveCell u v p) (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
    rw [same, ← commute, Equiv.symm_apply_apply])
  funext p
  obtain ⟨q,rfl⟩ := (moveCell u v).surjective p
  rw [← commute]
  exact ((moveSymbol w).symm_apply_eq).mp (congrFun eq q)

end Sudoku81


namespace Sudoku81

def pairIndex (p : Pair) : Nat := 4 * p.1.val + p.2.val

theorem pairIndex_inj : Function.Injective pairIndex := by
  intro p q eq
  have : ∀ x y : Pair, pairIndex x = pairIndex y → x = y := by decide
  exact this p q eq

private def pack : List Pair → Nat
  | [] => 0
  | p :: ps => 2^(pairIndex p) ||| pack ps

private theorem pack_bit (xs : List Pair) (i : Nat) :
    (pack xs).testBit i = true ↔ ∃ p ∈ xs, pairIndex p = i := by
  induction xs with
  | nil => simp [pack]
  | cons p ps ih =>
    simp only [pack, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (eq | ⟨q,hq,eq⟩)
      · exact ⟨p,Or.inl rfl,eq⟩
      · exact ⟨q,Or.inr hq,eq⟩
    · rintro ⟨q,rfl|hq,eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨q,hq,eq⟩

private theorem pack_lt (xs : List Pair) : pack xs < 2 ^ 16 := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
    apply Nat.or_lt_two_pow _ ih
    have small : ∀ q : Pair, 2 ^ pairIndex q < (2 : Nat)^16 := by decide
    exact small p

noncomputable def panelMask (s : Finset Pair) : Fin 65536 :=
  ⟨pack s.toList,pack_lt s.toList⟩

theorem panelMask_bit (s : Finset Pair) (p : Pair) :
    (panelMask s).val.testBit (pairIndex p) = true ↔ p ∈ s := by
  change (pack s.toList).testBit _ = true ↔ _
  rw [pack_bit]
  constructor
  · rintro ⟨q,hq,eq⟩
    simpa [← pairIndex_inj eq] using hq
  · exact fun h => ⟨p,Finset.mem_toList.mpr h,rfl⟩

theorem panelMask_pop (s : Finset Pair) : (panelMask s).val.bitIndices.length = s.card := by
  have e : (panelMask s).val.bitIndices.toFinset = s.image pairIndex := by
    ext i
    simp only [List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_image]
    change (pack s.toList).testBit i = true ↔ _
    simpa using pack_bit s.toList i
  rw [← List.toFinset_card_of_nodup (Nat.bitIndices_nodup), e,
    Finset.card_image_of_injective _ pairIndex_inj]

end Sudoku81


namespace Sudoku81

/-- Check all binary words whose number of set bits, plus the offset, is at most five. -/
def visitSmall : Nat → Nat → (Nat → Bool) → Bool
  | 0, w, f => if 5 < w then true else f 0
  | n+1, w, f => if 5 < w then true else
      visitSmall n w (fun x => f (2*x)) && visitSmall n (w+1) (fun x => f (2*x+1))

theorem visitSmall_sound (n w : Nat) (f : Nat → Bool)
    (checked : visitSmall n w f = true) (m : Nat) (bound : m < 2^n)
    (weight : w + m.bitIndices.length ≤ 5) : f m = true := by
  induction n generalizing w m f with
  | zero =>
    have eq : m = 0 := by simpa using bound
    subst m
    simpa [visitSmall,show ¬5 < w by omega] using checked
  | succ n ih =>
    have hw : ¬5 < w := by omega
    simp only [visitSmall,if_neg hw,Bool.and_eq_true] at checked
    have divBound : m/2 < 2^n := by rw [Nat.pow_succ] at bound; omega
    by_cases even : m%2 = 0
    · have eq : 2*(m/2) = m := by omega
      have count : (m/2).bitIndices.length = m.bitIndices.length := by
        conv_rhs => rw [← eq, Nat.bitIndices_two_mul, List.length_map]
      have h := ih w (fun x => f (2*x)) checked.1 (m/2) divBound (by omega)
      exact eq ▸ h
    · have eq : 2*(m/2)+1 = m := by omega
      have count : (m/2).bitIndices.length + 1 = m.bitIndices.length := by
        conv_rhs => rw [← eq,Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
      have h := ih (w+1) (fun x => f (2*x+1)) checked.2 (m/2) divBound (by omega)
      exact eq ▸ h

end Sudoku81


namespace Sudoku81

def witnesses : List (Nat × Nat) := [(51, 458142945), (204, 458154420), (1285, 460108230), (1632, 460492260), (2448, 462254820), (2570, 466006380), (13056, 508277220), (20560, 961450980), (24582, 659468760), (32235, 916244835), (32445, 768768135), (36873, 3629035815), (41120, 2471377380), (48510, 3526199160), (48855, 2620810185), (52224, 1260302820), (55230, 3378722460), (56295, 2022125010), (59355, 2272842285), (60285, 1674157110)]
def shapes : List Nat := [5251, 5254, 5258, 5266, 5282, 5314, 5506, 5762, 6181, 6182, 6188, 6196, 6244, 6308, 6436, 6692, 7204, 7298, 9241, 9242, 9244, 9272, 9304, 9368, 9496, 9752, 10307, 10309, 10313, 10321, 10337, 10433, 10561, 10817, 11288, 11329, 13336, 13442, 14372, 14401, 16681, 16682, 16684, 16696, 16744, 16808, 17027, 17029, 17033, 17041, 17057, 17089, 17192, 17281, 17704, 18049, 18728, 19073, 20776, 21121, 21634, 22564, 24872, 25217, 25624, 26689, 33091, 33094, 33098, 33106, 33122, 33218, 33301, 33302, 33308, 33332, 33364, 33428, 33556, 33602, 34114, 34324, 35138, 35348, 37186, 37396, 38018, 38948, 41282, 41492, 42008, 43073, 49448, 49474, 49684, 49793]
def hitsPanels (m : Nat) := witnesses.all fun e => m &&& e.1 != 0
def shapeTest (m : Nat) := !hitsPanels m || shapes.contains m

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked_shapes : visitSmall 16 0 shapeTest = true := by decide +kernel

def squareFrom (code : Nat) (b c : Q) : Q :=
  ⟨(code >>> (2 * pairIndex (b,c))) % 4, Nat.mod_lt _ (by decide)⟩

def WitnessFacts (e : Nat × Nat) : Prop :=
  (∀ a b c, squareFrom e.2 a b = squareFrom e.2 a c → b = c) ∧
  (∀ b a c, squareFrom e.2 a b = squareFrom e.2 c b → a = c) ∧
  (∃ b c, squareFrom e.2 b c ≠ xor4 b c) ∧
  (∀ b c, squareFrom e.2 b c ≠ xor4 b c → e.1.testBit (pairIndex (b,c)) = true)

instance (e : Nat × Nat) : Decidable (WitnessFacts e) := by unfold WitnessFacts; infer_instance

set_option maxHeartbeats 0 in
theorem witness_facts (e : Nat × Nat) (he : e ∈ witnesses) : WitnessFacts e := by
  have allFacts : witnesses.all (fun t => decide (WitnessFacts t)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allFacts e he)

theorem panel_hits {s : Finset Cell} (hd : Determines grid s) (second : Bool) (k : Pair) :
    hitsPanels (panelMask (selected s second k)).val = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨row,col,⟨b,c,hne⟩,bits⟩ := witness_facts e he
  have lat : Latin (squareFrom e.2) := ⟨fun i _ _ => row i _ _, fun i _ _ => col i _ _⟩
  have diff : squareFrom e.2 ≠ xor4 := fun eq => hne (congrFun (congrFun eq b) c)
  have hit : ∃ t ∈ selected s second k, e.1.testBit (pairIndex t) = true := by
    rcases k with ⟨u,v⟩
    cases second
    · obtain ⟨i,j,hc,hn⟩ := must_hit_first hd u v _ lat diff
      exact ⟨(i,j),by simpa [selected,slot] using hc,bits i j hn⟩
    · obtain ⟨i,j,hc,hn⟩ := must_hit_second hd u v _ lat diff
      exact ⟨(i,j),by simpa [selected,slot] using hc,bits i j hn⟩
  obtain ⟨t,ht,bt⟩ := hit
  apply bne_iff_ne.mpr
  intro hz
  have yes := (panelMask_bit _ t).mpr ht
  have hb : ((panelMask (selected s second k)).val &&& e.1).testBit (pairIndex t) = true := by
    rw [Nat.testBit_and,yes,bt]; rfl
  simp [hz] at hb

theorem shape_or_six {s : Finset Cell} (hd : Determines grid s) (second : Bool) (k : Pair) :
    (panelMask (selected s second k)).val ∈ shapes ∨ 6 ≤ (selected s second k).card := by
  by_cases h : 6 ≤ (selected s second k).card
  · exact Or.inr h
  left
  let m := panelMask (selected s second k)
  have weight : 0 + m.val.bitIndices.length ≤ 5 := by
    dsimp [m]; rw [panelMask_pop]; omega
  have checked := visitSmall_sound 16 0 shapeTest checked_shapes m.val m.isLt weight
  simpa [shapeTest,m,panel_hits hd] using checked

theorem shapes_five (m : Nat) (hm : m ∈ shapes) : m.bitIndices.length = 5 := by
  have check : shapes.all (fun t => t.bitIndices.length == 5) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp check _ hm)

theorem panel_lower {s : Finset Cell} (hd : Determines grid s) (second : Bool) (k : Pair) :
    5 ≤ (selected s second k).card := by
  rcases shape_or_six hd second k with h | h
  · have eq := shapes_five _ h
    rw [panelMask_pop] at eq
    omega
  · omega

theorem panel_shape {s : Finset Cell} (hd : Determines grid s) (hs : s.card ≤ 80)
    (second : Bool) (k : Pair) : (panelMask (selected s second k)).val ∈ shapes := by
  rcases shape_or_six hd second k with h | h
  · exact h
  · have eq := five_each hs (panel_lower hd second) k
    omega

end Sudoku81


namespace Sudoku81

def canonical : Nat := 33091
structure Move where
  mask : Nat
  rows : Nat
  cols : Nat
  digits : Nat

def moves : List Move := [⟨5251,180,180,180⟩, ⟨5254,108,198,198⟩, ⟨5258,216,39,39⟩, ⟨5266,147,108,147⟩, ⟨5282,114,114,216⟩, ⟨5314,225,75,30⟩, ⟨5506,141,216,141⟩, ⟨5762,198,147,57⟩, ⟨6181,156,156,156⟩, ⟨6182,120,210,210⟩, ⟨6188,228,27,27⟩, ⟨6196,177,228,177⟩, ⟨6244,210,135,45⟩, ⟨6308,99,54,201⟩, ⟨6436,135,120,135⟩, ⟨6692,201,99,54⟩, ⟨7204,78,78,228⟩, ⟨7298,75,30,225⟩, ⟨9241,120,120,120⟩, ⟨9242,156,99,99⟩, ⟨9244,228,78,78⟩, ⟨9272,177,177,228⟩, ⟨9304,99,201,54⟩, ⟨9368,210,45,135⟩, ⟨9496,201,156,201⟩, ⟨9752,135,210,45⟩, ⟨10307,180,225,225⟩, ⟨10309,216,141,141⟩, ⟨10313,108,57,57⟩, ⟨10321,114,216,114⟩, ⟨10337,147,147,108⟩, ⟨10433,225,30,75⟩, ⟨10561,198,108,198⟩, ⟨10817,141,114,39⟩, ⟨11288,78,27,177⟩, ⟨11329,75,75,180⟩, ⟨13336,27,228,27⟩, ⟨13442,30,225,75⟩, ⟨14372,27,177,78⟩, ⟨14401,30,180,30⟩, ⟨16681,108,108,108⟩, ⟨16682,216,114,114⟩, ⟨16684,180,75,75⟩, ⟨16696,225,180,225⟩, ⟨16744,147,198,57⟩, ⟨16808,114,39,141⟩, ⟨17027,228,177,177⟩, ⟨17029,156,201,201⟩, ⟨17033,120,45,45⟩, ⟨17041,210,120,210⟩, ⟨17057,99,99,156⟩, ⟨17089,177,78,27⟩, ⟨17192,75,225,30⟩, ⟨17281,78,228,78⟩, ⟨17704,141,141,216⟩, ⟨18049,135,135,120⟩, ⟨18728,198,57,147⟩, ⟨19073,201,54,99⟩, ⟨20776,39,216,39⟩, ⟨21121,54,156,54⟩, ⟨21634,39,141,114⟩, ⟨22564,54,201,99⟩, ⟨24872,57,147,198⟩, ⟨25217,45,210,135⟩, ⟨25624,45,135,210⟩, ⟨26689,57,198,147⟩, ⟨33091,228,228,228⟩, ⟨33094,120,135,135⟩, ⟨33098,156,54,54⟩, ⟨33106,99,156,99⟩, ⟨33122,210,210,120⟩, ⟨33218,177,27,78⟩, ⟨33301,216,216,216⟩, ⟨33302,108,147,147⟩, ⟨33308,180,30,30⟩, ⟨33332,225,225,180⟩, ⟨33364,114,141,39⟩, ⟨33428,147,57,198⟩, ⟨33556,75,180,75⟩, ⟨33602,78,177,27⟩, ⟨34114,201,201,156⟩, ⟨34324,198,198,108⟩, ⟨35138,135,45,210⟩, ⟨35348,141,39,114⟩, ⟨37186,45,120,45⟩, ⟨37396,57,108,57⟩, ⟨38018,57,57,108⟩, ⟨38948,45,45,120⟩, ⟨41282,54,99,201⟩, ⟨41492,39,114,141⟩, ⟨42008,54,54,156⟩, ⟨43073,39,39,216⟩, ⟨49448,30,30,180⟩, ⟨49474,27,78,177⟩, ⟨49684,30,75,225⟩, ⟨49793,27,27,228⟩]
def fromCode (n : Nat) (i : Q) : Q := ⟨(n >>> (2*i.val))%4, Nat.mod_lt _ (by decide)⟩

def Move.Valid (t : Move) : Prop :=
  Function.Bijective (fromCode t.rows) ∧ Function.Bijective (fromCode t.cols) ∧
  Function.Bijective (fromCode t.digits) ∧
  (∀ b c, fromCode t.digits (xor4 b c) = xor4 (fromCode t.rows b) (fromCode t.cols c)) ∧
  (∀ b c, t.mask.testBit (pairIndex (b,c)) =
    canonical.testBit (pairIndex (fromCode t.rows b,fromCode t.cols c)))

instance (t : Move) : Decidable t.Valid := by
  unfold Move.Valid Function.Bijective Function.Injective Function.Surjective; infer_instance

set_option maxHeartbeats 0 in
theorem moves_valid (t : Move) (ht : t ∈ moves) : t.Valid := by
  have ok : moves.all (fun u => decide u.Valid) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok t ht)

theorem moves_cover (m : Nat) (hm : m ∈ shapes) : ∃ t ∈ moves, t.mask = m := by
  have ok : shapes.all (fun k => moves.any (fun t => t.mask == k)) = true := by decide +kernel
  simpa using List.any_eq_true.mp (List.all_eq_true.mp ok m hm)

def Normal (s : Finset Cell) : Prop :=
  ∀ b c : Q, (0,b,c,0) ∈ s ↔ canonical.testBit (pairIndex (b,c)) = true

theorem normalize {s : Finset Cell} (hd : Determines grid s) (hs : s.card ≤ 80) :
    ∃ t : Finset Cell, Determines grid t ∧ t.card ≤ 80 ∧ Normal t := by
  let localSet := selected s true (0,0)
  obtain ⟨t,ht,he⟩ := moves_cover _ (panel_shape hd hs true (0,0))
  obtain ⟨hr,hc,hw,hcomm,hbits⟩ := moves_valid t ht
  let u := Equiv.ofBijective (fromCode t.rows) hr
  let v := Equiv.ofBijective (fromCode t.cols) hc
  let w := Equiv.ofBijective (fromCode t.digits) hw
  refine ⟨s.map (moveCell u v).toEmbedding, determines_move hd u v w hcomm, by simpa using hs, ?_⟩
  intro b c
  obtain ⟨i,rfl⟩ := u.surjective b
  obtain ⟨j,rfl⟩ := v.surjective c
  have eq := hbits i j
  rw [he] at eq
  rw [Finset.mem_map_equiv]
  change (0,u.symm (u i),v.symm (v j),0) ∈ s ↔ _
  rw [u.symm_apply_apply,v.symm_apply_apply]
  change (0,i,j,0) ∈ s ↔ canonical.testBit (pairIndex (fromCode t.rows i,fromCode t.cols j)) = true
  rw [← eq]
  have h := (panelMask_bit localSet (i,j)).symm
  simpa [localSet,selected,slot] using h

end Sudoku81


namespace Sudoku81

def smallDigit (n : Nat) : Q := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
def pairAt (n : Nat) : Pair := (smallDigit (n/4),smallDigit n)
def cellAt (n : Nat) : Cell :=
  (smallDigit (n/64),smallDigit (n/16),smallDigit (n/4),smallDigit n)
def clueModel (s : Finset Cell) (n : Nat) : Prop := cellAt n ∈ s

abbrev Lit := Bool × Nat
def clause (p : Nat → Prop) : List Lit → Prop
  | [] => False
  | (b,i)::xs => (if b then ¬p i else p i) → clause p xs

theorem clause_of_witness (p : Nat → Prop) (xs : List Lit)
    (h : ∃ t ∈ xs, if t.1 then p t.2 else ¬p t.2) : clause p xs := by
  induction xs with
  | nil => simpa using h
  | cons t xs ih =>
    rcases t with ⟨b,i⟩
    intro contrary
    obtain ⟨u,hu,good⟩ := h
    rcases List.mem_cons.mp hu with eq | tail
    · subst u
      cases b
      · exact False.elim (good contrary)
      · exact False.elim (contrary good)
    · exact ih ⟨u,tail,good⟩

def localTest (xs : List Lit) (m : Nat) : Bool :=
  xs.any fun t => m.testBit (pairIndex (pairAt t.2)) == t.1

theorem local_clause (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (second : Bool) (k : Pair) (xs : List Lit)
    (checked : shapes.all (localTest xs) = true) :
    clause (fun i => slot second k (pairAt i) ∈ s) xs := by
  let a := selected s second k
  have hit := List.all_eq_true.mp checked _ (panel_shape hd hs second k)
  obtain ⟨⟨b,i⟩,hi,hb⟩ := List.any_eq_true.mp hit
  apply clause_of_witness
  refine ⟨(b,i),hi,?_⟩
  have same := (panelMask_bit a (pairAt i))
  have inSet : pairAt i ∈ a ↔ slot second k (pairAt i) ∈ s := by simp [a,selected]
  have bit : (panelMask a).val.testBit (pairIndex (pairAt i)) = b := by
    simpa [a] using hb
  cases b
  · intro hm
    have := same.mpr (inSet.mpr hm)
    simp_all
  · exact inSet.mp (same.mp bit)

def switchedCells (ns : List Nat) := (ns.map cellAt).toFinset

def soundSwitch (ns : List Nat) (x y : Q) : Bool :=
  !ns.isEmpty && decide ((x,y) ≠ (0,0)) &&
  ns.all fun n =>
    let cells := switchedCells ns
    decide (rowMate x y (cellAt n) ∈ cells ∧ colMate x y (cellAt n) ∈ cells ∧
      boxMate x y (cellAt n) ∈ cells)

theorem switch_clause (s : Finset Cell) (hd : Determines grid s)
    (ns : List Nat) (x y : Q) (checked : soundSwitch ns x y = true) :
    clause (clueModel s) (ns.map fun n => (true,n)) := by
  simp only [soundSwitch,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at checked
  obtain ⟨⟨hne,hxy⟩,hc⟩ := checked
  have nonempty : (switchedCells ns).Nonempty := by
    cases ns with
    | nil => simp at hne
    | cons n rest => exact ⟨cellAt n,by simp [switchedCells]⟩
  have closed (p) (hp : p ∈ switchedCells ns) :
      rowMate x y p ∈ switchedCells ns ∧ colMate x y p ∈ switchedCells ns ∧
      boxMate x y p ∈ switchedCells ns := by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact of_decide_eq_true (List.all_eq_true.mp hc n hn)
  obtain ⟨p,hp,hc⟩ := must_hit_switch hd nonempty hxy
    (fun p h => (closed p h).1) (fun p h => (closed p h).2.1) (fun p h => (closed p h).2.2)
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  exact clause_of_witness _ _ ⟨(true,n),List.mem_map.mpr ⟨n,hn,rfl⟩,hp⟩

theorem normal_yes (s : Finset Cell) (hn : Normal s) (b c : Q)
    (h : canonical.testBit (pairIndex (b,c)) = true) : ¬ (0,b,c,0) ∈ s → False :=
  fun nh => nh ((hn b c).mpr h)

theorem normal_no (s : Finset Cell) (hn : Normal s) (b c : Q)
    (h : canonical.testBit (pairIndex (b,c)) = false) : (0,b,c,0) ∈ s → False := by
  intro hp
  have eq := (hn b c).mp hp
  simp_all

end Sudoku81


namespace Sudoku81.Ordinary

open Sudoku81.Plain

def cellNum (p : Cell) : Nat := 64*p.1.val + 16*p.2.1.val + 4*p.2.2.1.val + p.2.2.2.val
theorem cell_round : ∀ p : Cell, cellAt (cellNum p) = p := by
  rintro ⟨a,b,c,d⟩
  simp only [cellNum,cellAt,smallDigit,Prod.mk.injEq,Fin.ext_iff]
  obtain ⟨_,_⟩ := And.intro a.isLt b.isLt
  have := c.isLt
  have := d.isLt
  omega
theorem cell_bound : ∀ p : Cell, cellNum p < 256 := by
  rintro ⟨a,b,c,d⟩
  simp only [cellNum]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  omega

def signedAt (b : Bool) (n : Nat) := if b then n else n+256
def listMask (f : Nat → Nat) : List Lit → Nat
  | [] => 0
  | t::ts => 2^(signedAt t.1 (f t.2)) ||| listMask f ts

theorem bit_mem (f : Nat → Nat) (xs : List Lit) (t : Lit) (ht : t ∈ xs) :
    (listMask f xs).testBit (signedAt t.1 (f t.2)) = true := by
  induction xs with
  | nil => simp at ht
  | cons a xs ih =>
    rw [listMask,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp ht with rfl | h
    · exact Or.inl Nat.testBit_two_pow_self
    · exact Or.inr (ih h)

theorem witness {p : Nat → Prop} (xs : List Lit) (h : clause p xs) :
    ∃ t ∈ xs, if t.1 then p t.2 else ¬p t.2 := by
  classical
  induction xs with
  | nil => exact False.elim h
  | cons t xs ih =>
    rcases t with ⟨b,i⟩
    by_cases already : if b then p i else ¬p i
    · exact ⟨(b,i),List.mem_cons_self,already⟩
    · have opposite : if b then ¬p i else p i := by cases b <;> simpa using already
      obtain ⟨u,hu,good⟩ := ih (h opposite)
      exact ⟨u,List.mem_cons_of_mem _ hu,good⟩

theorem to_mask (p : Nat → Prop) (f : Nat → Nat) (xs : List Lit)
    (bounded : ∀ t ∈ xs, f t.2 < 256) (h : clause (fun i => p (f i)) xs) :
    Holds p (listMask f xs) := by
  obtain ⟨⟨b,i⟩,hin,good⟩ := witness xs h
  have small := bounded (b,i) hin
  change f i < 256 at small
  refine ⟨signedAt b (f i),by cases b <;> simp [signedAt] <;> omega,bit_mem _ _ _ hin,?_⟩
  cases b
  · simpa [literal,signedAt,show ¬f i+256<256 by omega] using good
  · simpa [literal,signedAt,small] using good

theorem localH (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) (xs : List Lit) (ok : shapes.all (localTest xs) = true) :
    Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) xs) := by
  apply to_mask _ _ _ (fun t _ => cell_bound _)
  simpa only [clueModel,cell_round] using local_clause s hd hs dir k xs ok

theorem globalH (s : Finset Cell) (hd : Determines grid s) (ns : List Nat) (x y : Q)
    (ok : soundSwitch ns x y = true) (bound : ns.all (· < 256) = true) :
    Holds (clueModel s) (listMask id (ns.map fun n => (true,n))) := by
  apply to_mask
  · rintro t ht
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ht
    exact of_decide_eq_true (List.all_eq_true.mp bound n hn)
  · exact switch_clause s hd ns x y ok

theorem unitH (s : Finset Cell) (hn : Normal s) (b c : Q) (sign : Bool)
    (ok : canonical.testBit (pairIndex (b,c)) = sign) :
    Holds (clueModel s) (2^(signedAt sign (cellNum (0,b,c,0)))) := by
  let j := cellNum (0,b,c,0)
  have hj : j < 256 := cell_bound _
  refine ⟨signedAt sign j,by cases sign <;> simp [signedAt] <;> omega,Nat.testBit_two_pow_self,?_⟩
  cases sign
  · have no : (0,b,c,0) ∉ s := fun h => Bool.noConfusion (ok.symm.trans ((hn b c).mp h))
    simpa [literal,signedAt,show ¬j+256<256 by omega,j,clueModel,cell_round] using no
  · have yes := (hn b c).mpr ok
    simpa [literal,signedAt,hj,j,clueModel,cell_round,cell_bound] using yes

def span (P : Nat → Prop) (s : Nat) : Nat → Prop
  | 0 => P s
  | n+1 => span P s n ∧ span P (s+2^n) n

theorem of_span (P : Nat → Prop) (n s i : Nat) (h : span P s n)
    (lo : s ≤ i) (hi : i < s+2^n) : P i := by
  induction n generalizing s with
  | zero =>
    have eq : s=i := by simp at hi; omega
    exact eq ▸ h
  | succ n ih =>
    rw [Nat.pow_succ] at hi
    by_cases left : i < s+2^n
    · exact ih s h.1 lo left
    · exact ih _ h.2 (by omega) (by omega)

end Sudoku81.Ordinary

namespace Sudoku81.Ordinary
open Sudoku81.Plain
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private abbrev k0 : Pair := pairAt 0
private abbrev k1 : Pair := pairAt 1
private abbrev k2 : Pair := pairAt 2
private abbrev k3 : Pair := pairAt 3
private abbrev k4 : Pair := pairAt 4
private abbrev k5 : Pair := pairAt 5
private abbrev k6 : Pair := pairAt 6
private abbrev k7 : Pair := pairAt 7
private abbrev k8 : Pair := pairAt 8
private abbrev k9 : Pair := pairAt 9
private abbrev k10 : Pair := pairAt 10
private abbrev k11 : Pair := pairAt 11
private abbrev k12 : Pair := pairAt 12
private abbrev k13 : Pair := pairAt 13
private abbrev k14 : Pair := pairAt 14
private abbrev k15 : Pair := pairAt 15
private theorem l0 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,1),(true,2),(true,13),(true,14)]) :=
  localH s hd hs dir k [(true,1),(true,2),(true,13),(true,14)] (by decide +kernel)
private theorem l1 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,1),(true,3),(true,9),(true,11)]) :=
  localH s hd hs dir k [(true,1),(true,3),(true,9),(true,11)] (by decide +kernel)
private theorem l2 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,0),(true,1),(true,4),(true,5)]) :=
  localH s hd hs dir k [(true,0),(true,1),(true,4),(true,5)] (by decide +kernel)
private theorem g3 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([1,6,18,21,194,197,209,214] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [1,6,18,21,194,197,209,214] 3 1 (by decide +kernel) (by decide)
private theorem g4 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([1,7,19,21,131,133,145,151] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [1,7,19,21,131,133,145,151] 2 1 (by decide +kernel) (by decide)
private theorem l3 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,0),(true,2),(true,8),(true,10)]) :=
  localH s hd hs dir k [(true,0),(true,2),(true,8),(true,10)] (by decide +kernel)
private theorem g6 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([1,10,34,41,194,201,225,234] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [1,10,34,41,194,201,225,234] 3 2 (by decide +kernel) (by decide)
private theorem g7 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([1,11,35,41,131,137,161,171] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [1,11,35,41,131,137,161,171] 2 2 (by decide +kernel) (by decide)
private theorem g8 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([1,12,48,61,64,77,113,124] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [1,12,48,61,64,77,113,124] 1 3 (by decide +kernel) (by decide)
private theorem l4 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,0),(true,3),(true,12),(true,15)]) :=
  localH s hd hs dir k [(true,0),(true,3),(true,12),(true,15)] (by decide +kernel)
private theorem g10 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([1,14,50,61,194,205,241,254] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [1,14,50,61,194,205,241,254] 3 3 (by decide +kernel) (by decide)
private theorem g11 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([1,15,51,61,131,141,177,191] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [1,15,51,61,131,141,177,191] 2 3 (by decide +kernel) (by decide)
private theorem l5 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,2),(true,3),(true,6),(true,7)]) :=
  localH s hd hs dir k [(true,2),(true,3),(true,6),(true,7)] (by decide +kernel)
private theorem g13 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([2,5,17,22,193,198,210,213] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [2,5,17,22,193,198,210,213] 3 1 (by decide +kernel) (by decide)
private theorem g15 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([2,7,19,22,67,70,82,87] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [2,7,19,22,67,70,82,87] 1 1 (by decide +kernel) (by decide)
private theorem g16 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([2,9,33,42,193,202,226,233] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [2,9,33,42,193,202,226,233] 3 2 (by decide +kernel) (by decide)
private theorem g18 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([2,11,35,42,67,74,98,107] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [2,11,35,42,67,74,98,107] 1 2 (by decide +kernel) (by decide)
private theorem g19 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([2,12,48,62,128,142,178,188] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [2,12,48,62,128,142,178,188] 2 3 (by decide +kernel) (by decide)
private theorem g20 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([2,13,49,62,193,206,242,253] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [2,13,49,62,193,206,242,253] 3 3 (by decide +kernel) (by decide)
private theorem g22 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([2,15,51,62,67,78,114,127] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [2,15,51,62,67,78,114,127] 1 3 (by decide +kernel) (by decide)
private theorem g23 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([3,5,17,23,129,135,147,149] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [3,5,17,23,129,135,147,149] 2 1 (by decide +kernel) (by decide)
private theorem g24 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([3,6,18,23,66,71,83,86] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [3,6,18,23,66,71,83,86] 1 1 (by decide +kernel) (by decide)
private theorem g26 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([3,9,33,43,129,139,163,169] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [3,9,33,43,129,139,163,169] 2 2 (by decide +kernel) (by decide)
private theorem g27 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([3,10,34,43,66,75,99,106] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [3,10,34,43,66,75,99,106] 1 2 (by decide +kernel) (by decide)
private theorem g29 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([3,12,48,63,192,207,243,252] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [3,12,48,63,192,207,243,252] 3 3 (by decide +kernel) (by decide)
private theorem g30 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([3,13,49,63,129,143,179,189] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [3,13,49,63,129,143,179,189] 2 3 (by decide +kernel) (by decide)
private theorem g31 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([3,14,50,63,66,79,115,126] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [3,14,50,63,66,79,115,126] 1 3 (by decide +kernel) (by decide)
private theorem g35 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([5,8,52,57,68,73,117,120] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [5,8,52,57,68,73,117,120] 1 3 (by decide +kernel) (by decide)
private theorem g36 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([5,11,55,57,135,137,181,187] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [5,11,55,57,135,137,181,187] 2 3 (by decide +kernel) (by decide)
private theorem g37 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([5,12,36,45,68,77,101,108] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [5,12,36,45,68,77,101,108] 1 2 (by decide +kernel) (by decide)
private theorem g39 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([5,14,38,45,198,205,229,238] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [5,14,38,45,198,205,229,238] 3 2 (by decide +kernel) (by decide)
private theorem g40 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([5,15,39,45,135,141,165,175] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [5,15,39,45,135,141,165,175] 2 2 (by decide +kernel) (by decide)
private theorem g42 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([6,8,52,58,132,138,182,184] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [6,8,52,58,132,138,182,184] 2 3 (by decide +kernel) (by decide)
private theorem g43 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([6,9,53,58,197,202,246,249] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [6,9,53,58,197,202,246,249] 3 3 (by decide +kernel) (by decide)
private theorem g45 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([6,11,55,58,71,74,118,123] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [6,11,55,58,71,74,118,123] 1 3 (by decide +kernel) (by decide)
private theorem g46 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([6,12,36,46,132,142,166,172] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [6,12,36,46,132,142,166,172] 2 2 (by decide +kernel) (by decide)
private theorem g47 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([6,13,37,46,197,206,230,237] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [6,13,37,46,197,206,230,237] 3 2 (by decide +kernel) (by decide)
private theorem g49 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([6,15,39,46,71,78,102,111] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [6,15,39,46,71,78,102,111] 1 2 (by decide +kernel) (by decide)
private theorem g50 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([7,8,52,59,196,203,247,248] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [7,8,52,59,196,203,247,248] 3 3 (by decide +kernel) (by decide)
private theorem g51 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([7,9,53,59,133,139,183,185] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [7,9,53,59,133,139,183,185] 2 3 (by decide +kernel) (by decide)
private theorem g52 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([7,10,54,59,70,75,119,122] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [7,10,54,59,70,75,119,122] 1 3 (by decide +kernel) (by decide)
private theorem g54 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([7,12,36,47,196,207,231,236] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [7,12,36,47,196,207,231,236] 3 2 (by decide +kernel) (by decide)
private theorem g55 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([7,13,37,47,133,143,167,173] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [7,13,37,47,133,143,167,173] 2 2 (by decide +kernel) (by decide)
private theorem g56 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([7,14,38,47,70,79,103,110] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [7,14,38,47,70,79,103,110] 1 2 (by decide +kernel) (by decide)
private theorem g61 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([8,13,25,28,73,76,88,93] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [8,13,25,28,73,76,88,93] 1 1 (by decide +kernel) (by decide)
private theorem g62 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([8,14,26,28,138,140,152,158] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [8,14,26,28,138,140,152,158] 2 1 (by decide +kernel) (by decide)
private theorem g63 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([8,15,27,28,203,204,216,223] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [8,15,27,28,203,204,216,223] 3 1 (by decide +kernel) (by decide)
private theorem g67 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([9,14,26,29,202,205,217,222] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [9,14,26,29,202,205,217,222] 3 1 (by decide +kernel) (by decide)
private theorem g68 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([9,15,27,29,139,141,153,159] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [9,15,27,29,139,141,153,159] 2 1 (by decide +kernel) (by decide)
private theorem g70 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([10,13,25,30,201,206,218,221] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [10,13,25,30,201,206,218,221] 3 1 (by decide +kernel) (by decide)
private theorem g72 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([10,15,27,30,75,78,90,95] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [10,15,27,30,75,78,90,95] 1 1 (by decide +kernel) (by decide)
private theorem g73 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([11,13,25,31,137,143,155,157] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [11,13,25,31,137,143,155,157] 2 1 (by decide +kernel) (by decide)
private theorem g74 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([11,14,26,31,74,79,91,94] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [11,14,26,31,74,79,91,94] 1 1 (by decide +kernel) (by decide)
private theorem l6 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,0),(true,1),(true,3),(true,5),(true,6),(true,7),(true,8),(true,10),(true,11),(true,12),(true,13),(true,14)]) :=
  localH s hd hs dir k [(true,0),(true,1),(true,3),(true,5),(true,6),(true,7),(true,8),(true,10),(true,11),(true,12),(true,13),(true,14)] (by decide +kernel)
private theorem g86 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([16,25,49,56,81,88,112,121] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [16,25,49,56,81,88,112,121] 1 2 (by decide +kernel) (by decide)
private theorem g87 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([16,26,50,56,146,152,176,186] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [16,26,50,56,146,152,176,186] 2 2 (by decide +kernel) (by decide)
private theorem g88 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([16,27,51,56,211,216,240,251] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [16,27,51,56,211,216,240,251] 3 2 (by decide +kernel) (by decide)
private theorem g89 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([16,29,33,44,81,92,96,109] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [16,29,33,44,81,92,96,109] 1 3 (by decide +kernel) (by decide)
private theorem g90 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([16,30,34,44,146,156,160,174] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [16,30,34,44,146,156,160,174] 2 3 (by decide +kernel) (by decide)
private theorem g91 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([16,31,35,44,211,220,224,239] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [16,31,35,44,211,220,224,239] 3 3 (by decide +kernel) (by decide)
private theorem l7 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,4),(true,6),(true,12),(true,14)]) :=
  localH s hd hs dir k [(true,4),(true,6),(true,12),(true,14)] (by decide +kernel)
private theorem g95 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([17,26,50,57,210,217,241,250] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [17,26,50,57,210,217,241,250] 3 2 (by decide +kernel) (by decide)
private theorem g96 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([17,27,51,57,147,153,177,187] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [17,27,51,57,147,153,177,187] 2 2 (by decide +kernel) (by decide)
private theorem l8 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,4),(true,7),(true,8),(true,11)]) :=
  localH s hd hs dir k [(true,4),(true,7),(true,8),(true,11)] (by decide +kernel)
private theorem g98 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([17,30,34,45,210,221,225,238] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [17,30,34,45,210,221,225,238] 3 3 (by decide +kernel) (by decide)
private theorem g100 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([18,25,49,58,209,218,242,249] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [18,25,49,58,209,218,242,249] 3 2 (by decide +kernel) (by decide)
private theorem g102 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([18,27,51,58,83,90,114,123] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [18,27,51,58,83,90,114,123] 1 2 (by decide +kernel) (by decide)
private theorem g103 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([18,29,33,46,209,222,226,237] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [18,29,33,46,209,222,226,237] 3 3 (by decide +kernel) (by decide)
private theorem g105 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([18,31,35,46,83,94,98,111] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [18,31,35,46,83,94,98,111] 1 3 (by decide +kernel) (by decide)
private theorem g106 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([19,25,49,59,145,155,179,185] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [19,25,49,59,145,155,179,185] 2 2 (by decide +kernel) (by decide)
private theorem g107 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([19,26,50,59,82,91,115,122] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [19,26,50,59,82,91,115,122] 1 2 (by decide +kernel) (by decide)
private theorem g109 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([19,30,34,47,82,95,99,110] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [19,30,34,47,82,95,99,110] 1 3 (by decide +kernel) (by decide)
private theorem g114 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([20,25,37,40,85,88,100,105] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [20,25,37,40,85,88,100,105] 1 3 (by decide +kernel) (by decide)
private theorem g115 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([20,26,38,40,150,152,164,170] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [20,26,38,40,150,152,164,170] 2 3 (by decide +kernel) (by decide)
private theorem g116 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([20,27,39,40,215,216,228,235] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [20,27,39,40,215,216,228,235] 3 3 (by decide +kernel) (by decide)
private theorem l9 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,5),(true,6),(true,9),(true,10)]) :=
  localH s hd hs dir k [(true,5),(true,6),(true,9),(true,10)] (by decide +kernel)
private theorem g120 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([21,26,38,41,214,217,229,234] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [21,26,38,41,214,217,229,234] 3 3 (by decide +kernel) (by decide)
private theorem g121 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([21,27,39,41,151,153,165,171] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [21,27,39,41,151,153,165,171] 2 3 (by decide +kernel) (by decide)
private theorem g122 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([21,28,52,61,84,93,117,124] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [21,28,52,61,84,93,117,124] 1 2 (by decide +kernel) (by decide)
private theorem l10 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,5),(true,7),(true,13),(true,15)]) :=
  localH s hd hs dir k [(true,5),(true,7),(true,13),(true,15)] (by decide +kernel)
private theorem g124 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([21,30,54,61,214,221,245,254] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [21,30,54,61,214,221,245,254] 3 2 (by decide +kernel) (by decide)
private theorem g125 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([21,31,55,61,151,157,181,191] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [21,31,55,61,151,157,181,191] 2 2 (by decide +kernel) (by decide)
private theorem g127 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([22,25,37,42,213,218,230,233] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [22,25,37,42,213,218,230,233] 3 3 (by decide +kernel) (by decide)
private theorem g129 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([22,27,39,42,87,90,102,107] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [22,27,39,42,87,90,102,107] 1 3 (by decide +kernel) (by decide)
private theorem g130 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([22,28,52,62,148,158,182,188] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [22,28,52,62,148,158,182,188] 2 2 (by decide +kernel) (by decide)
private theorem g131 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([22,29,53,62,213,222,246,253] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [22,29,53,62,213,222,246,253] 3 2 (by decide +kernel) (by decide)
private theorem g133 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([22,31,55,62,87,94,118,127] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [22,31,55,62,87,94,118,127] 1 2 (by decide +kernel) (by decide)
private theorem g134 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([23,25,37,43,149,155,167,169] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [23,25,37,43,149,155,167,169] 2 3 (by decide +kernel) (by decide)
private theorem g135 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([23,26,38,43,86,91,103,106] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [23,26,38,43,86,91,103,106] 1 3 (by decide +kernel) (by decide)
private theorem g137 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([23,28,52,63,212,223,247,252] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [23,28,52,63,212,223,247,252] 3 2 (by decide +kernel) (by decide)
private theorem g138 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([23,29,53,63,149,159,183,189] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [23,29,53,63,149,159,183,189] 2 2 (by decide +kernel) (by decide)
private theorem g139 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([23,30,54,63,86,95,119,126] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [23,30,54,63,86,95,119,126] 1 2 (by decide +kernel) (by decide)
private theorem g152 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([33,36,48,53,96,101,113,116] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [33,36,48,53,96,101,113,116] 1 1 (by decide +kernel) (by decide)
private theorem l11 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,8),(true,9),(true,12),(true,13)]) :=
  localH s hd hs dir k [(true,8),(true,9),(true,12),(true,13)] (by decide +kernel)
private theorem g154 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([33,38,50,53,226,229,241,246] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [33,38,50,53,226,229,241,246] 3 1 (by decide +kernel) (by decide)
private theorem g155 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([33,39,51,53,163,165,177,183] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [33,39,51,53,163,165,177,183] 2 1 (by decide +kernel) (by decide)
private theorem g157 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([34,36,48,54,160,166,178,180] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [34,36,48,54,160,166,178,180] 2 1 (by decide +kernel) (by decide)
private theorem g158 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([34,37,49,54,225,230,242,245] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [34,37,49,54,225,230,242,245] 3 1 (by decide +kernel) (by decide)
private theorem g160 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([34,39,51,54,99,102,114,119] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [34,39,51,54,99,102,114,119] 1 1 (by decide +kernel) (by decide)
private theorem g161 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([35,36,48,55,224,231,243,244] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [35,36,48,55,224,231,243,244] 3 1 (by decide +kernel) (by decide)
private theorem g162 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([35,37,49,55,161,167,179,181] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [35,37,49,55,161,167,179,181] 2 1 (by decide +kernel) (by decide)
private theorem g163 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([35,38,50,55,98,103,115,118] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [35,38,50,55,98,103,115,118] 1 1 (by decide +kernel) (by decide)
private theorem g176 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([41,44,56,61,104,109,121,124] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [41,44,56,61,104,109,121,124] 1 1 (by decide +kernel) (by decide)
private theorem l12 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,10),(true,11),(true,14),(true,15)]) :=
  localH s hd hs dir k [(true,10),(true,11),(true,14),(true,15)] (by decide +kernel)
private theorem g178 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([41,46,58,61,234,237,249,254] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [41,46,58,61,234,237,249,254] 3 1 (by decide +kernel) (by decide)
private theorem g179 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([41,47,59,61,171,173,185,191] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [41,47,59,61,171,173,185,191] 2 1 (by decide +kernel) (by decide)
private theorem g181 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([42,44,56,62,168,174,186,188] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [42,44,56,62,168,174,186,188] 2 1 (by decide +kernel) (by decide)
private theorem g182 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([42,45,57,62,233,238,250,253] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [42,45,57,62,233,238,250,253] 3 1 (by decide +kernel) (by decide)
private theorem g184 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([42,47,59,62,107,110,122,127] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [42,47,59,62,107,110,122,127] 1 1 (by decide +kernel) (by decide)
private theorem g185 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([43,44,56,63,232,239,251,252] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [43,44,56,63,232,239,251,252] 3 1 (by decide +kernel) (by decide)
private theorem g186 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([43,45,57,63,169,175,187,189] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [43,45,57,63,169,175,187,189] 2 1 (by decide +kernel) (by decide)
private theorem g187 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([43,46,58,63,106,111,123,126] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [43,46,58,63,106,111,123,126] 1 1 (by decide +kernel) (by decide)
private theorem l13 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,0),(true,1),(true,2),(true,4),(true,6),(true,7),(true,9),(true,10),(true,11),(true,12),(true,13),(true,15)]) :=
  localH s hd hs dir k [(true,0),(true,1),(true,2),(true,4),(true,6),(true,7),(true,9),(true,10),(true,11),(true,12),(true,13),(true,15)] (by decide +kernel)
private theorem l14 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,0),(true,1),(true,2),(true,5),(true,6),(true,7),(true,8),(true,9),(true,11),(true,12),(true,14),(true,15)]) :=
  localH s hd hs dir k [(true,0),(true,1),(true,2),(true,5),(true,6),(true,7),(true,8),(true,9),(true,11),(true,12),(true,14),(true,15)] (by decide +kernel)
private theorem l15 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,0),(true,2),(true,3),(true,4),(true,5),(true,7),(true,9),(true,10),(true,11),(true,12),(true,13),(true,14)]) :=
  localH s hd hs dir k [(true,0),(true,2),(true,3),(true,4),(true,5),(true,7),(true,9),(true,10),(true,11),(true,12),(true,13),(true,14)] (by decide +kernel)
private theorem g222 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([64,70,82,84,194,196,208,214] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [64,70,82,84,194,196,208,214] 2 1 (by decide +kernel) (by decide)
private theorem g223 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([64,71,83,84,131,132,144,151] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [64,71,83,84,131,132,144,151] 3 1 (by decide +kernel) (by decide)
private theorem g225 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([64,74,98,104,194,200,224,234] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [64,74,98,104,194,200,224,234] 2 2 (by decide +kernel) (by decide)
private theorem g226 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([64,75,99,104,131,136,160,171] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [64,75,99,104,131,136,160,171] 3 2 (by decide +kernel) (by decide)
private theorem g228 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([64,78,114,124,194,204,240,254] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [64,78,114,124,194,204,240,254] 2 3 (by decide +kernel) (by decide)
private theorem g229 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([64,79,115,124,131,140,176,191] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [64,79,115,124,131,140,176,191] 3 3 (by decide +kernel) (by decide)
private theorem g234 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([65,70,82,85,130,133,145,150] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [65,70,82,85,130,133,145,150] 3 1 (by decide +kernel) (by decide)
private theorem g235 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([65,71,83,85,195,197,209,215] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [65,71,83,85,195,197,209,215] 2 1 (by decide +kernel) (by decide)
private theorem g237 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([65,74,98,105,130,137,161,170] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [65,74,98,105,130,137,161,170] 3 2 (by decide +kernel) (by decide)
private theorem g238 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([65,75,99,105,195,201,225,235] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [65,75,99,105,195,201,225,235] 2 2 (by decide +kernel) (by decide)
private theorem g240 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([65,78,114,125,130,141,177,190] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [65,78,114,125,130,141,177,190] 3 3 (by decide +kernel) (by decide)
private theorem g241 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([65,79,115,125,195,205,241,255] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [65,79,115,125,195,205,241,255] 2 3 (by decide +kernel) (by decide)
private theorem g242 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([66,68,80,86,192,198,210,212] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [66,68,80,86,192,198,210,212] 2 1 (by decide +kernel) (by decide)
private theorem g244 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([66,72,96,106,192,202,226,232] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [66,72,96,106,192,202,226,232] 2 2 (by decide +kernel) (by decide)
private theorem g245 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([66,73,97,106,129,138,162,169] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [66,73,97,106,129,138,162,169] 3 2 (by decide +kernel) (by decide)
private theorem g247 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([66,76,112,126,192,206,242,252] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [66,76,112,126,192,206,242,252] 2 3 (by decide +kernel) (by decide)
private theorem g248 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([66,77,113,126,129,142,178,189] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [66,77,113,126,129,142,178,189] 3 3 (by decide +kernel) (by decide)
private theorem g250 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([67,68,80,87,128,135,147,148] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [67,68,80,87,128,135,147,148] 3 1 (by decide +kernel) (by decide)
private theorem g251 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([67,69,81,87,193,199,211,213] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [67,69,81,87,193,199,211,213] 2 1 (by decide +kernel) (by decide)
private theorem g253 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([67,72,96,107,128,139,163,168] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [67,72,96,107,128,139,163,168] 3 2 (by decide +kernel) (by decide)
private theorem g254 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([67,73,97,107,193,203,227,233] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [67,73,97,107,193,203,227,233] 2 2 (by decide +kernel) (by decide)
private theorem g256 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([67,76,112,127,128,143,179,188] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [67,76,112,127,128,143,179,188] 3 3 (by decide +kernel) (by decide)
private theorem g257 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([67,77,113,127,193,207,243,253] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [67,77,113,127,193,207,243,253] 2 3 (by decide +kernel) (by decide)
private theorem g262 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([68,75,119,120,135,136,180,187] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [68,75,119,120,135,136,180,187] 3 3 (by decide +kernel) (by decide)
private theorem g264 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([68,78,102,108,198,204,228,238] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [68,78,102,108,198,204,228,238] 2 2 (by decide +kernel) (by decide)
private theorem g265 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([68,79,103,108,135,140,164,175] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [68,79,103,108,135,140,164,175] 3 2 (by decide +kernel) (by decide)
private theorem g269 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([69,74,118,121,134,137,181,186] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [69,74,118,121,134,137,181,186] 3 3 (by decide +kernel) (by decide)
private theorem g270 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([69,75,119,121,199,201,245,251] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [69,75,119,121,199,201,245,251] 2 3 (by decide +kernel) (by decide)
private theorem g272 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([69,78,102,109,134,141,165,174] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [69,78,102,109,134,141,165,174] 3 2 (by decide +kernel) (by decide)
private theorem g273 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([69,79,103,109,199,205,229,239] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [69,79,103,109,199,205,229,239] 2 2 (by decide +kernel) (by decide)
private theorem g274 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([70,73,117,122,133,138,182,185] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [70,73,117,122,133,138,182,185] 3 3 (by decide +kernel) (by decide)
private theorem g276 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([70,76,100,110,196,206,230,236] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [70,76,100,110,196,206,230,236] 2 2 (by decide +kernel) (by decide)
private theorem g277 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([70,77,101,110,133,142,166,173] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [70,77,101,110,133,142,166,173] 3 2 (by decide +kernel) (by decide)
private theorem g279 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([71,72,116,123,132,139,183,184] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [71,72,116,123,132,139,183,184] 3 3 (by decide +kernel) (by decide)
private theorem g281 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([71,76,100,111,132,143,167,172] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [71,76,100,111,132,143,167,172] 3 2 (by decide +kernel) (by decide)
private theorem g282 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([71,77,101,111,197,207,231,237] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [71,77,101,111,197,207,231,237] 2 2 (by decide +kernel) (by decide)
private theorem g287 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([72,78,90,92,202,204,216,222] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [72,78,90,92,202,204,216,222] 2 1 (by decide +kernel) (by decide)
private theorem g288 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([72,79,91,92,139,140,152,159] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [72,79,91,92,139,140,152,159] 3 1 (by decide +kernel) (by decide)
private theorem g292 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([73,78,90,93,138,141,153,158] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [73,78,90,93,138,141,153,158] 3 1 (by decide +kernel) (by decide)
private theorem g293 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([73,79,91,93,203,205,217,223] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [73,79,91,93,203,205,217,223] 2 1 (by decide +kernel) (by decide)
private theorem g294 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([74,76,88,94,200,206,218,220] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [74,76,88,94,200,206,218,220] 2 1 (by decide +kernel) (by decide)
private theorem g295 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([74,77,89,94,137,142,154,157] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [74,77,89,94,137,142,154,157] 3 1 (by decide +kernel) (by decide)
private theorem g297 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([75,76,88,95,136,143,155,156] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [75,76,88,95,136,143,155,156] 3 1 (by decide +kernel) (by decide)
private theorem g298 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([75,77,89,95,201,207,219,221] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [75,77,89,95,201,207,219,221] 2 1 (by decide +kernel) (by decide)
private theorem g307 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([80,90,114,120,210,216,240,250] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [80,90,114,120,210,216,240,250] 2 2 (by decide +kernel) (by decide)
private theorem g308 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([80,91,115,120,147,152,176,187] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [80,91,115,120,147,152,176,187] 3 2 (by decide +kernel) (by decide)
private theorem g310 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([80,95,99,108,147,156,160,175] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [80,95,99,108,147,156,160,175] 3 3 (by decide +kernel) (by decide)
private theorem g314 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([81,90,114,121,146,153,177,186] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [81,90,114,121,146,153,177,186] 3 2 (by decide +kernel) (by decide)
private theorem g315 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([81,91,115,121,211,217,241,251] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [81,91,115,121,211,217,241,251] 2 2 (by decide +kernel) (by decide)
private theorem g317 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([81,94,98,109,146,157,161,174] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [81,94,98,109,146,157,161,174] 3 3 (by decide +kernel) (by decide)
private theorem g318 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([82,88,112,122,208,218,242,248] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [82,88,112,122,208,218,242,248] 2 2 (by decide +kernel) (by decide)
private theorem g319 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([82,89,113,122,145,154,178,185] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [82,89,113,122,145,154,178,185] 3 2 (by decide +kernel) (by decide)
private theorem g321 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([82,93,97,110,145,158,162,173] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [82,93,97,110,145,158,162,173] 3 3 (by decide +kernel) (by decide)
private theorem g323 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([83,88,112,123,144,155,179,184] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [83,88,112,123,144,155,179,184] 3 2 (by decide +kernel) (by decide)
private theorem g324 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([83,89,113,123,209,219,243,249] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [83,89,113,123,209,219,243,249] 2 2 (by decide +kernel) (by decide)
private theorem g326 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([83,92,96,111,144,159,163,172] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [83,92,96,111,144,159,163,172] 3 3 (by decide +kernel) (by decide)
private theorem g327 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([83,93,97,111,209,223,227,237] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [83,93,97,111,209,223,227,237] 2 3 (by decide +kernel) (by decide)
private theorem g332 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([84,90,102,104,214,216,228,234] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [84,90,102,104,214,216,228,234] 2 3 (by decide +kernel) (by decide)
private theorem g333 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([84,91,103,104,151,152,164,171] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [84,91,103,104,151,152,164,171] 3 3 (by decide +kernel) (by decide)
private theorem g335 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([84,95,119,124,151,156,180,191] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [84,95,119,124,151,156,180,191] 3 2 (by decide +kernel) (by decide)
private theorem g340 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([85,94,118,125,150,157,181,190] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [85,94,118,125,150,157,181,190] 3 2 (by decide +kernel) (by decide)
private theorem g341 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([85,95,119,125,215,221,245,255] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [85,95,119,125,215,221,245,255] 2 2 (by decide +kernel) (by decide)
private theorem g342 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([86,89,101,106,149,154,166,169] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [86,89,101,106,149,154,166,169] 3 3 (by decide +kernel) (by decide)
private theorem g344 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([86,92,116,126,212,222,246,252] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [86,92,116,126,212,222,246,252] 2 2 (by decide +kernel) (by decide)
private theorem g345 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([86,93,117,126,149,158,182,189] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [86,93,117,126,149,158,182,189] 3 2 (by decide +kernel) (by decide)
private theorem g347 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([87,88,100,107,148,155,167,168] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [87,88,100,107,148,155,167,168] 3 3 (by decide +kernel) (by decide)
private theorem g348 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([87,89,101,107,213,219,231,233] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [87,89,101,107,213,219,231,233] 2 3 (by decide +kernel) (by decide)
private theorem g350 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([87,92,116,127,148,159,183,188] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [87,92,116,127,148,159,183,188] 3 2 (by decide +kernel) (by decide)
private theorem g351 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([87,93,117,127,213,223,247,253] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [87,93,117,127,213,223,247,253] 2 2 (by decide +kernel) (by decide)
private theorem g364 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([96,102,114,116,226,228,240,246] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [96,102,114,116,226,228,240,246] 2 1 (by decide +kernel) (by decide)
private theorem g365 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([96,103,115,116,163,164,176,183] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [96,103,115,116,163,164,176,183] 3 1 (by decide +kernel) (by decide)
private theorem g369 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([97,102,114,117,162,165,177,182] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [97,102,114,117,162,165,177,182] 3 1 (by decide +kernel) (by decide)
private theorem g370 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([97,103,115,117,227,229,241,247] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [97,103,115,117,227,229,241,247] 2 1 (by decide +kernel) (by decide)
private theorem g371 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([98,100,112,118,224,230,242,244] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [98,100,112,118,224,230,242,244] 2 1 (by decide +kernel) (by decide)
private theorem g372 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([98,101,113,118,161,166,178,181] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [98,101,113,118,161,166,178,181] 3 1 (by decide +kernel) (by decide)
private theorem g374 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([99,100,112,119,160,167,179,180] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [99,100,112,119,160,167,179,180] 3 1 (by decide +kernel) (by decide)
private theorem g375 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([99,101,113,119,225,231,243,245] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [99,101,113,119,225,231,243,245] 2 1 (by decide +kernel) (by decide)
private theorem g384 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([104,111,123,124,171,172,184,191] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [104,111,123,124,171,172,184,191] 3 1 (by decide +kernel) (by decide)
private theorem g388 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([105,110,122,125,170,173,185,190] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [105,110,122,125,170,173,185,190] 3 1 (by decide +kernel) (by decide)
private theorem g389 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([105,111,123,125,235,237,249,255] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [105,111,123,125,235,237,249,255] 2 1 (by decide +kernel) (by decide)
private theorem g390 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([106,108,120,126,232,238,250,252] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [106,108,120,126,232,238,250,252] 2 1 (by decide +kernel) (by decide)
private theorem g391 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([106,109,121,126,169,174,186,189] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [106,109,121,126,169,174,186,189] 3 1 (by decide +kernel) (by decide)
private theorem g393 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([107,108,120,127,168,175,187,188] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [107,108,120,127,168,175,187,188] 3 1 (by decide +kernel) (by decide)
private theorem g394 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([107,109,121,127,233,239,251,253] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [107,109,121,127,233,239,251,253] 2 1 (by decide +kernel) (by decide)
private theorem g418 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([128,133,145,148,193,196,208,213] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [128,133,145,148,193,196,208,213] 1 1 (by decide +kernel) (by decide)
private theorem g420 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([128,137,161,168,193,200,224,233] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [128,137,161,168,193,200,224,233] 1 2 (by decide +kernel) (by decide)
private theorem g422 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([128,141,177,188,193,204,240,253] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [128,141,177,188,193,204,240,253] 1 3 (by decide +kernel) (by decide)
private theorem g423 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([129,132,144,149,192,197,209,212] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [129,132,144,149,192,197,209,212] 1 1 (by decide +kernel) (by decide)
private theorem g425 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([129,136,160,169,192,201,225,232] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [129,136,160,169,192,201,225,232] 1 2 (by decide +kernel) (by decide)
private theorem g427 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([129,140,176,189,192,205,241,252] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [129,140,176,189,192,205,241,252] 1 3 (by decide +kernel) (by decide)
private theorem g431 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([130,135,147,150,195,198,210,215] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [130,135,147,150,195,198,210,215] 1 1 (by decide +kernel) (by decide)
private theorem g433 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([130,139,163,170,195,202,226,235] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [130,139,163,170,195,202,226,235] 1 2 (by decide +kernel) (by decide)
private theorem g435 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([130,143,179,190,195,206,242,255] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [130,143,179,190,195,206,242,255] 1 3 (by decide +kernel) (by decide)
private theorem g438 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([131,142,178,191,194,207,243,254] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [131,142,178,191,194,207,243,254] 1 3 (by decide +kernel) (by decide)
private theorem g442 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([132,137,181,184,197,200,244,249] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [132,137,181,184,197,200,244,249] 1 3 (by decide +kernel) (by decide)
private theorem g444 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([132,141,165,172,197,204,228,237] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [132,141,165,172,197,204,228,237] 1 2 (by decide +kernel) (by decide)
private theorem g446 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([133,140,164,173,196,205,229,236] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [133,140,164,173,196,205,229,236] 1 2 (by decide +kernel) (by decide)
private theorem g450 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([134,139,183,186,199,202,246,251] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [134,139,183,186,199,202,246,251] 1 3 (by decide +kernel) (by decide)
private theorem g452 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([134,143,167,174,199,206,230,239] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [134,143,167,174,199,206,230,239] 1 2 (by decide +kernel) (by decide)
private theorem g454 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([135,142,166,175,198,207,231,238] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [135,142,166,175,198,207,231,238] 1 2 (by decide +kernel) (by decide)
private theorem g458 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([136,141,153,156,201,204,216,221] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [136,141,153,156,201,204,216,221] 1 1 (by decide +kernel) (by decide)
private theorem g459 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([137,140,152,157,200,205,217,220] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [137,140,152,157,200,205,217,220] 1 1 (by decide +kernel) (by decide)
private theorem g463 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([138,143,155,158,203,206,218,223] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [138,143,155,158,203,206,218,223] 1 1 (by decide +kernel) (by decide)
private theorem g464 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([139,142,154,159,202,207,219,222] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [139,142,154,159,202,207,219,222] 1 1 (by decide +kernel) (by decide)
private theorem g470 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([144,153,177,184,209,216,240,249] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [144,153,177,184,209,216,240,249] 1 2 (by decide +kernel) (by decide)
private theorem g472 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([144,157,161,172,209,220,224,237] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [144,157,161,172,209,220,224,237] 1 3 (by decide +kernel) (by decide)
private theorem g473 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([145,152,176,185,208,217,241,248] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [145,152,176,185,208,217,241,248] 1 2 (by decide +kernel) (by decide)
private theorem g475 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([145,156,160,173,208,221,225,236] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [145,156,160,173,208,221,225,236] 1 3 (by decide +kernel) (by decide)
private theorem g479 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([146,155,179,186,211,218,242,251] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [146,155,179,186,211,218,242,251] 1 2 (by decide +kernel) (by decide)
private theorem g481 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([146,159,163,174,211,222,226,239] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [146,159,163,174,211,222,226,239] 1 3 (by decide +kernel) (by decide)
private theorem g482 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([147,154,178,187,210,219,243,250] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [147,154,178,187,210,219,243,250] 1 2 (by decide +kernel) (by decide)
private theorem g484 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([147,158,162,175,210,223,227,238] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [147,158,162,175,210,223,227,238] 1 3 (by decide +kernel) (by decide)
private theorem g488 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([148,153,165,168,213,216,228,233] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [148,153,165,168,213,216,228,233] 1 3 (by decide +kernel) (by decide)
private theorem g490 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([148,157,181,188,213,220,244,253] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [148,157,181,188,213,220,244,253] 1 2 (by decide +kernel) (by decide)
private theorem g491 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([149,152,164,169,212,217,229,232] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [149,152,164,169,212,217,229,232] 1 3 (by decide +kernel) (by decide)
private theorem g493 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([149,156,180,189,212,221,245,252] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [149,156,180,189,212,221,245,252] 1 2 (by decide +kernel) (by decide)
private theorem g498 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([150,159,183,190,215,222,246,255] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [150,159,183,190,215,222,246,255] 1 2 (by decide +kernel) (by decide)
private theorem g499 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([151,154,166,171,214,219,231,234] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [151,154,166,171,214,219,231,234] 1 3 (by decide +kernel) (by decide)
private theorem g501 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([151,158,182,191,214,223,247,254] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [151,158,182,191,214,223,247,254] 1 2 (by decide +kernel) (by decide)
private theorem g509 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([160,165,177,180,225,228,240,245] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [160,165,177,180,225,228,240,245] 1 1 (by decide +kernel) (by decide)
private theorem g510 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([161,164,176,181,224,229,241,244] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [161,164,176,181,224,229,241,244] 1 1 (by decide +kernel) (by decide)
private theorem g514 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([162,167,179,182,227,230,242,247] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [162,167,179,182,227,230,242,247] 1 1 (by decide +kernel) (by decide)
private theorem g515 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([163,166,178,183,226,231,243,246] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [163,166,178,183,226,231,243,246] 1 1 (by decide +kernel) (by decide)
private theorem g521 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([168,173,185,188,233,236,248,253] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [168,173,185,188,233,236,248,253] 1 1 (by decide +kernel) (by decide)
private theorem g522 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([169,172,184,189,232,237,249,252] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [169,172,184,189,232,237,249,252] 1 1 (by decide +kernel) (by decide)
private theorem g526 (s : Finset Cell) (hd : Determines grid s) :
    Holds (clueModel s) (listMask id (([170,175,187,190,235,238,250,255] : List Nat).map (fun n => (true,n)))) :=
  globalH s hd [170,175,187,190,235,238,250,255] 1 1 (by decide +kernel) (by decide)
private theorem l16 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,0),(true,1),(true,3),(true,4),(true,6),(true,7),(true,8),(true,9),(true,10),(true,13),(true,14),(true,15)]) :=
  localH s hd hs dir k [(true,0),(true,1),(true,3),(true,4),(true,6),(true,7),(true,8),(true,9),(true,10),(true,13),(true,14),(true,15)] (by decide +kernel)
private theorem l17 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,2)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,2)] (by decide +kernel)
private theorem l18 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,3)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,3)] (by decide +kernel)
private theorem l19 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,12),(true,13),(true,14),(true,15)]) :=
  localH s hd hs dir k [(true,12),(true,13),(true,14),(true,15)] (by decide +kernel)
private theorem l20 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,6),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,6),(false,7)] (by decide +kernel)
private theorem l21 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,8),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,8),(false,11)] (by decide +kernel)
private theorem l22 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,12)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,12)] (by decide +kernel)
private theorem l23 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,1),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,1),(false,9)] (by decide +kernel)
private theorem l24 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,1),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,1),(false,13)] (by decide +kernel)
private theorem l25 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,6),(false,10)] (by decide +kernel)
private theorem l26 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,6),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,6),(false,14)] (by decide +kernel)
private theorem l27 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,0),(true,1),(true,2),(true,3)]) :=
  localH s hd hs dir k [(true,0),(true,1),(true,2),(true,3)] (by decide +kernel)
private theorem l28 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,3)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,3)] (by decide +kernel)
private theorem l29 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,4),(true,5),(true,6),(true,7)]) :=
  localH s hd hs dir k [(true,4),(true,5),(true,6),(true,7)] (by decide +kernel)
private theorem l30 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,6)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,6)] (by decide +kernel)
private theorem l31 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,7)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,7)] (by decide +kernel)
private theorem l32 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,6),(false,7)]) :=
  localH s hd hs dir k [(false,4),(false,6),(false,7)] (by decide +kernel)
private theorem l33 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,6),(false,7)]) :=
  localH s hd hs dir k [(false,5),(false,6),(false,7)] (by decide +kernel)
private theorem l34 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,8),(true,9),(true,10),(true,11)]) :=
  localH s hd hs dir k [(true,8),(true,9),(true,10),(true,11)] (by decide +kernel)
private theorem l35 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,9),(false,10)]) :=
  localH s hd hs dir k [(false,8),(false,9),(false,10)] (by decide +kernel)
private theorem l36 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,9),(false,11)]) :=
  localH s hd hs dir k [(false,8),(false,9),(false,11)] (by decide +kernel)
private theorem l37 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,8),(false,10),(false,11)] (by decide +kernel)
private theorem l38 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,9),(false,10),(false,11)] (by decide +kernel)
private theorem l39 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,12),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,12),(false,13),(false,14)] (by decide +kernel)
private theorem l40 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,12),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,12),(false,13),(false,15)] (by decide +kernel)
private theorem l41 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,12),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,12),(false,14),(false,15)] (by decide +kernel)
private theorem l42 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,13),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,13),(false,14),(false,15)] (by decide +kernel)
private theorem l43 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,5),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,5),(false,7)] (by decide +kernel)
private theorem l44 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,4),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,4),(false,7)] (by decide +kernel)
private theorem l45 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,4),(false,5)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,4),(false,5)] (by decide +kernel)
private theorem l46 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,5),(false,7)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,5),(false,7)] (by decide +kernel)
private theorem l47 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,4),(false,5)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,4),(false,5)] (by decide +kernel)
private theorem l48 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,4),(false,7)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,4),(false,7)] (by decide +kernel)
private theorem l49 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,4),(false,5)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,4),(false,5)] (by decide +kernel)
private theorem l50 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,4),(false,6)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,4),(false,6)] (by decide +kernel)
private theorem l51 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,4),(false,7)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,4),(false,7)] (by decide +kernel)
private theorem l52 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,5),(false,6)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,5),(false,6)] (by decide +kernel)
private theorem l53 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,5),(false,7)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,5),(false,7)] (by decide +kernel)
private theorem l54 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,8),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,8),(false,9)] (by decide +kernel)
private theorem l55 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,9),(false,10)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,9),(false,10)] (by decide +kernel)
private theorem l56 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,9),(false,10)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,9),(false,10)] (by decide +kernel)
private theorem l57 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,9),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,9),(false,11)] (by decide +kernel)
private theorem l58 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,8),(false,11)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,8),(false,11)] (by decide +kernel)
private theorem l59 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,8),(false,10)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,8),(false,10)] (by decide +kernel)
private theorem l60 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,8),(false,9)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,8),(false,9)] (by decide +kernel)
private theorem l61 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,8),(false,10)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,8),(false,10)] (by decide +kernel)
private theorem l62 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,8),(false,11)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,8),(false,11)] (by decide +kernel)
private theorem l63 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,9),(false,10)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,9),(false,10)] (by decide +kernel)
private theorem l64 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,9),(false,11)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,9),(false,11)] (by decide +kernel)
private theorem l65 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,10),(false,11)] (by decide +kernel)
private theorem l66 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,13),(false,14)] (by decide +kernel)
private theorem l67 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,12),(false,14)] (by decide +kernel)
private theorem l68 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,12),(false,15)] (by decide +kernel)
private theorem l69 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,13),(false,15)] (by decide +kernel)
private theorem l70 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,12),(false,15)] (by decide +kernel)
private theorem l71 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,14),(false,15)] (by decide +kernel)
private theorem l72 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,8),(false,10)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,8),(false,10)] (by decide +kernel)
private theorem l73 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,8),(false,11)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,8),(false,11)] (by decide +kernel)
private theorem l74 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,9),(false,10)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,9),(false,10)] (by decide +kernel)
private theorem l75 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,9),(false,11)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,9),(false,11)] (by decide +kernel)
private theorem l76 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,10),(false,11)] (by decide +kernel)
private theorem l77 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,6),(false,8),(false,9)]) :=
  localH s hd hs dir k [(false,4),(false,6),(false,8),(false,9)] (by decide +kernel)
private theorem l78 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,6),(false,8),(false,10)]) :=
  localH s hd hs dir k [(false,4),(false,6),(false,8),(false,10)] (by decide +kernel)
private theorem l79 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,6),(false,9),(false,11)]) :=
  localH s hd hs dir k [(false,4),(false,6),(false,9),(false,11)] (by decide +kernel)
private theorem l80 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,6),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,4),(false,6),(false,10),(false,11)] (by decide +kernel)
private theorem l81 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,7),(false,8),(false,9)]) :=
  localH s hd hs dir k [(false,4),(false,7),(false,8),(false,9)] (by decide +kernel)
private theorem l82 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,7),(false,8),(false,10)]) :=
  localH s hd hs dir k [(false,4),(false,7),(false,8),(false,10)] (by decide +kernel)
private theorem l83 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,7),(false,9),(false,10)]) :=
  localH s hd hs dir k [(false,4),(false,7),(false,9),(false,10)] (by decide +kernel)
private theorem l84 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,6),(false,8),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,6),(false,8),(false,11)] (by decide +kernel)
private theorem l85 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,7),(false,8),(false,9)]) :=
  localH s hd hs dir k [(false,5),(false,7),(false,8),(false,9)] (by decide +kernel)
private theorem l86 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,7),(false,8),(false,10)]) :=
  localH s hd hs dir k [(false,5),(false,7),(false,8),(false,10)] (by decide +kernel)
private theorem l87 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,7),(false,8),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,7),(false,8),(false,11)] (by decide +kernel)
private theorem l88 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,7),(false,9),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,7),(false,9),(false,11)] (by decide +kernel)
private theorem l89 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,7),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,7),(false,10),(false,11)] (by decide +kernel)
private theorem l90 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,7),(false,8),(false,9)]) :=
  localH s hd hs dir k [(false,6),(false,7),(false,8),(false,9)] (by decide +kernel)
private theorem l91 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,12),(false,14)] (by decide +kernel)
private theorem l92 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,13),(false,14)] (by decide +kernel)
private theorem l93 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,13),(false,15)] (by decide +kernel)
private theorem l94 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,6),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,6),(false,13),(false,15)] (by decide +kernel)
private theorem l95 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,6),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,6),(false,14),(false,15)] (by decide +kernel)
private theorem l96 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,7),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,7),(false,12),(false,13)] (by decide +kernel)
private theorem l97 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,7),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,7),(false,12),(false,15)] (by decide +kernel)
private theorem l98 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,7),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,4),(false,7),(false,13),(false,14)] (by decide +kernel)
private theorem l99 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,7),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,7),(false,13),(false,15)] (by decide +kernel)
private theorem l100 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,7),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,7),(false,14),(false,15)] (by decide +kernel)
private theorem l101 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,6),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,5),(false,6),(false,12),(false,15)] (by decide +kernel)
private theorem l102 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,6),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,6),(false,13),(false,14)] (by decide +kernel)
private theorem l103 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,6),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,5),(false,6),(false,13),(false,15)] (by decide +kernel)
private theorem l104 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,7),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,7),(false,12),(false,14)] (by decide +kernel)
private theorem l105 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,7),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,5),(false,7),(false,12),(false,15)] (by decide +kernel)
private theorem l106 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,7),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,6),(false,7),(false,12),(false,15)] (by decide +kernel)
private theorem l107 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,7),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,6),(false,7),(false,13),(false,14)] (by decide +kernel)
private theorem l108 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,7),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,6),(false,7),(false,14),(false,15)] (by decide +kernel)
private theorem l109 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,9),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,8),(false,9),(false,13),(false,14)] (by decide +kernel)
private theorem l110 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,9),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,8),(false,9),(false,13),(false,15)] (by decide +kernel)
private theorem l111 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,9),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,8),(false,9),(false,14),(false,15)] (by decide +kernel)
private theorem l112 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,11),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,8),(false,11),(false,12),(false,13)] (by decide +kernel)
private theorem l113 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,11),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,8),(false,11),(false,13),(false,15)] (by decide +kernel)
private theorem l114 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,11),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,8),(false,11),(false,14),(false,15)] (by decide +kernel)
private theorem l115 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,10),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,9),(false,10),(false,12),(false,14)] (by decide +kernel)
private theorem l116 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,10),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,9),(false,10),(false,13),(false,14)] (by decide +kernel)
private theorem l117 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,10),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,9),(false,10),(false,13),(false,15)] (by decide +kernel)
private theorem l118 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,11),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,9),(false,11),(false,12),(false,13)] (by decide +kernel)
private theorem l119 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,11),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,9),(false,11),(false,13),(false,14)] (by decide +kernel)
private theorem l120 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,11),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,9),(false,11),(false,14),(false,15)] (by decide +kernel)
private theorem l121 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,11),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,10),(false,11),(false,12),(false,13)] (by decide +kernel)
private theorem l122 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,11),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,10),(false,11),(false,12),(false,14)] (by decide +kernel)
private theorem l123 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,11),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,10),(false,11),(false,13),(false,14)] (by decide +kernel)
private theorem l124 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,0),(true,4),(true,8),(true,12)]) :=
  localH s hd hs dir k [(true,0),(true,4),(true,8),(true,12)] (by decide +kernel)
private theorem l125 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,8)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,8)] (by decide +kernel)
private theorem l126 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,12)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,12)] (by decide +kernel)
private theorem l127 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,12)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,12)] (by decide +kernel)
private theorem l128 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,1),(true,5),(true,9),(true,13)]) :=
  localH s hd hs dir k [(true,1),(true,5),(true,9),(true,13)] (by decide +kernel)
private theorem l129 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,9)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,9)] (by decide +kernel)
private theorem l130 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,13)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,13)] (by decide +kernel)
private theorem l131 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,9),(false,13)]) :=
  localH s hd hs dir k [(false,1),(false,9),(false,13)] (by decide +kernel)
private theorem l132 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,13)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,13)] (by decide +kernel)
private theorem l133 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,2),(true,6),(true,10),(true,14)]) :=
  localH s hd hs dir k [(true,2),(true,6),(true,10),(true,14)] (by decide +kernel)
private theorem l134 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,2),(false,6),(false,10)] (by decide +kernel)
private theorem l135 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,6),(false,14)]) :=
  localH s hd hs dir k [(false,2),(false,6),(false,14)] (by decide +kernel)
private theorem l136 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,2),(false,10),(false,14)] (by decide +kernel)
private theorem l137 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,6),(false,10),(false,14)] (by decide +kernel)
private theorem l138 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,3),(true,7),(true,11),(true,15)]) :=
  localH s hd hs dir k [(true,3),(true,7),(true,11),(true,15)] (by decide +kernel)
private theorem l139 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,3),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,3),(false,7),(false,11)] (by decide +kernel)
private theorem l140 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,3),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,3),(false,7),(false,15)] (by decide +kernel)
private theorem l141 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,3),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,3),(false,11),(false,15)] (by decide +kernel)
private theorem l142 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,7),(false,11),(false,15)] (by decide +kernel)
private theorem l143 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,1),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,1),(false,9)] (by decide +kernel)
private theorem l144 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,5),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,5),(false,9)] (by decide +kernel)
private theorem l145 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,9),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,9),(false,13)] (by decide +kernel)
private theorem l146 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,5),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,5),(false,9)] (by decide +kernel)
private theorem l147 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,1),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,1),(false,13)] (by decide +kernel)
private theorem l148 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,5),(false,9)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,5),(false,9)] (by decide +kernel)
private theorem l149 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,5),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,5),(false,13)] (by decide +kernel)
private theorem l150 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,9),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,9),(false,13)] (by decide +kernel)
private theorem l151 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,1),(false,5)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,1),(false,5)] (by decide +kernel)
private theorem l152 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,1),(false,9)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,1),(false,9)] (by decide +kernel)
private theorem l153 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,1),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,1),(false,13)] (by decide +kernel)
private theorem l154 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,5),(false,9)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,5),(false,9)] (by decide +kernel)
private theorem l155 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,5),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,5),(false,13)] (by decide +kernel)
private theorem l156 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,1),(false,5)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,1),(false,5)] (by decide +kernel)
private theorem l157 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,2),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,2),(false,14)] (by decide +kernel)
private theorem l158 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,10),(false,14)] (by decide +kernel)
private theorem l159 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,2),(false,6)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,2),(false,6)] (by decide +kernel)
private theorem l160 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,2),(false,10)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,2),(false,10)] (by decide +kernel)
private theorem l161 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,2),(false,14)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,2),(false,14)] (by decide +kernel)
private theorem l162 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,6),(false,10)] (by decide +kernel)
private theorem l163 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,2),(false,10)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,2),(false,10)] (by decide +kernel)
private theorem l164 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,6),(false,10)] (by decide +kernel)
private theorem l165 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,6),(false,14)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,6),(false,14)] (by decide +kernel)
private theorem l166 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,7),(false,11)] (by decide +kernel)
private theorem l167 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,7),(false,11)] (by decide +kernel)
private theorem l168 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,3),(false,7)] (by decide +kernel)
private theorem l169 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,7),(false,11)] (by decide +kernel)
private theorem l170 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,3),(false,7)] (by decide +kernel)
private theorem l171 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,3),(false,11)] (by decide +kernel)
private theorem l172 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,3),(false,15)] (by decide +kernel)
private theorem l173 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,7),(false,15)] (by decide +kernel)
private theorem l174 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,11),(false,15)] (by decide +kernel)
private theorem l175 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,7),(false,11)] (by decide +kernel)
private theorem l176 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,3),(false,15)] (by decide +kernel)
private theorem l177 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,7),(false,11)] (by decide +kernel)
private theorem l178 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,2),(false,6)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,2),(false,6)] (by decide +kernel)
private theorem l179 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,10),(false,14)] (by decide +kernel)
private theorem l180 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,13),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,1),(false,13),(false,6),(false,10)] (by decide +kernel)
private theorem l181 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,2),(false,6)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,2),(false,6)] (by decide +kernel)
private theorem l182 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,2),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,2),(false,14)] (by decide +kernel)
private theorem l183 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,10),(false,14)] (by decide +kernel)
private theorem l184 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,13),(false,2),(false,6)]) :=
  localH s hd hs dir k [(false,5),(false,13),(false,2),(false,6)] (by decide +kernel)
private theorem l185 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,13),(false,2),(false,10)]) :=
  localH s hd hs dir k [(false,5),(false,13),(false,2),(false,10)] (by decide +kernel)
private theorem l186 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,13),(false,2),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,13),(false,2),(false,14)] (by decide +kernel)
private theorem l187 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,13),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,13),(false,10),(false,14)] (by decide +kernel)
private theorem l188 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,13),(false,2),(false,10)]) :=
  localH s hd hs dir k [(false,9),(false,13),(false,2),(false,10)] (by decide +kernel)
private theorem l189 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,13),(false,2),(false,14)]) :=
  localH s hd hs dir k [(false,9),(false,13),(false,2),(false,14)] (by decide +kernel)
private theorem l190 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,13),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,9),(false,13),(false,10),(false,14)] (by decide +kernel)
private theorem l191 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,11),(false,15)] (by decide +kernel)
private theorem l192 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,9),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,9),(false,7),(false,15)] (by decide +kernel)
private theorem l193 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,13),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,1),(false,13),(false,7),(false,11)] (by decide +kernel)
private theorem l194 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,3),(false,7)] (by decide +kernel)
private theorem l195 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,3),(false,11)] (by decide +kernel)
private theorem l196 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,7),(false,15)] (by decide +kernel)
private theorem l197 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,11),(false,15)] (by decide +kernel)
private theorem l198 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,13),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,5),(false,13),(false,3),(false,7)] (by decide +kernel)
private theorem l199 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,13),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,13),(false,3),(false,11)] (by decide +kernel)
private theorem l200 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,13),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,5),(false,13),(false,3),(false,15)] (by decide +kernel)
private theorem l201 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,13),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,13),(false,7),(false,11)] (by decide +kernel)
private theorem l202 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,13),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,5),(false,13),(false,11),(false,15)] (by decide +kernel)
private theorem l203 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,13),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,9),(false,13),(false,3),(false,11)] (by decide +kernel)
private theorem l204 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,13),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,9),(false,13),(false,3),(false,15)] (by decide +kernel)
private theorem l205 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,13),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,9),(false,13),(false,7),(false,11)] (by decide +kernel)
private theorem l206 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,13),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,9),(false,13),(false,11),(false,15)] (by decide +kernel)
private theorem l207 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,6),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,2),(false,6),(false,7),(false,15)] (by decide +kernel)
private theorem l208 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,6),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,2),(false,6),(false,11),(false,15)] (by decide +kernel)
private theorem l209 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,10),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,2),(false,10),(false,7),(false,11)] (by decide +kernel)
private theorem l210 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,10),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,2),(false,10),(false,7),(false,15)] (by decide +kernel)
private theorem l211 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,10),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,2),(false,10),(false,11),(false,15)] (by decide +kernel)
private theorem l212 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,14),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,2),(false,14),(false,3),(false,7)] (by decide +kernel)
private theorem l213 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,14),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,2),(false,14),(false,7),(false,11)] (by decide +kernel)
private theorem l214 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,14),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,2),(false,14),(false,7),(false,15)] (by decide +kernel)
private theorem l215 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,14),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,2),(false,14),(false,11),(false,15)] (by decide +kernel)
private theorem l216 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,10),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,6),(false,10),(false,3),(false,11)] (by decide +kernel)
private theorem l217 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,10),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,6),(false,10),(false,3),(false,15)] (by decide +kernel)
private theorem l218 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,14),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,10),(false,14),(false,3),(false,7)] (by decide +kernel)
private theorem l219 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,14),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,10),(false,14),(false,3),(false,11)] (by decide +kernel)
private theorem l220 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,14),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,10),(false,14),(false,7),(false,11)] (by decide +kernel)
private theorem l221 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,14),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,10),(false,14),(false,7),(false,15)] (by decide +kernel)
private theorem l222 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,0),(true,5),(true,10),(true,15)]) :=
  localH s hd hs dir k [(true,0),(true,5),(true,10),(true,15)] (by decide +kernel)
private theorem l223 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,10)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,10)] (by decide +kernel)
private theorem l224 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,15)] (by decide +kernel)
private theorem l225 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,15)] (by decide +kernel)
private theorem l226 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,15)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,15)] (by decide +kernel)
private theorem l227 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,1),(true,4),(true,11),(true,14)]) :=
  localH s hd hs dir k [(true,1),(true,4),(true,11),(true,14)] (by decide +kernel)
private theorem l228 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,11)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,11)] (by decide +kernel)
private theorem l229 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,14)] (by decide +kernel)
private theorem l230 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,14)] (by decide +kernel)
private theorem l231 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,11),(false,14)]) :=
  localH s hd hs dir k [(false,4),(false,11),(false,14)] (by decide +kernel)
private theorem l232 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,2),(true,7),(true,8),(true,13)]) :=
  localH s hd hs dir k [(true,2),(true,7),(true,8),(true,13)] (by decide +kernel)
private theorem l233 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,7),(false,8)]) :=
  localH s hd hs dir k [(false,2),(false,7),(false,8)] (by decide +kernel)
private theorem l234 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,2),(false,7),(false,13)] (by decide +kernel)
private theorem l235 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,2),(false,8),(false,13)] (by decide +kernel)
private theorem l236 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,7),(false,8),(false,13)] (by decide +kernel)
private theorem l237 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(true,3),(true,6),(true,9),(true,12)]) :=
  localH s hd hs dir k [(true,3),(true,6),(true,9),(true,12)] (by decide +kernel)
private theorem l238 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,3),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,3),(false,6),(false,9)] (by decide +kernel)
private theorem l239 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,3),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,3),(false,6),(false,12)] (by decide +kernel)
private theorem l240 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,3),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,3),(false,9),(false,12)] (by decide +kernel)
private theorem l241 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,6),(false,9),(false,12)] (by decide +kernel)
private theorem l242 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,4),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,4),(false,11)] (by decide +kernel)
private theorem l243 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,11),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,11),(false,14)] (by decide +kernel)
private theorem l244 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,4),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,4),(false,11)] (by decide +kernel)
private theorem l245 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,4),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,4),(false,14)] (by decide +kernel)
private theorem l246 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,11),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,11),(false,14)] (by decide +kernel)
private theorem l247 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,4),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,4),(false,11)] (by decide +kernel)
private theorem l248 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,11),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,11),(false,14)] (by decide +kernel)
private theorem l249 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,1),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,1),(false,11)] (by decide +kernel)
private theorem l250 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,4),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,4),(false,14)] (by decide +kernel)
private theorem l251 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,11),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,11),(false,14)] (by decide +kernel)
private theorem l252 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,1),(false,4)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,1),(false,4)] (by decide +kernel)
private theorem l253 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,4),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,4),(false,11)] (by decide +kernel)
private theorem l254 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,4),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,4),(false,14)] (by decide +kernel)
private theorem l255 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,11),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,11),(false,14)] (by decide +kernel)
private theorem l256 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,1),(false,4)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,1),(false,4)] (by decide +kernel)
private theorem l257 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,7),(false,13)] (by decide +kernel)
private theorem l258 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,7),(false,13)] (by decide +kernel)
private theorem l259 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,2),(false,7)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,2),(false,7)] (by decide +kernel)
private theorem l260 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,7),(false,13)] (by decide +kernel)
private theorem l261 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,8),(false,13)] (by decide +kernel)
private theorem l262 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,2),(false,8)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,2),(false,8)] (by decide +kernel)
private theorem l263 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,2),(false,13)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,2),(false,13)] (by decide +kernel)
private theorem l264 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,2),(false,8)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,2),(false,8)] (by decide +kernel)
private theorem l265 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,2),(false,13)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,2),(false,13)] (by decide +kernel)
private theorem l266 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,7),(false,13)] (by decide +kernel)
private theorem l267 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,3),(false,12)] (by decide +kernel)
private theorem l268 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,9),(false,12)] (by decide +kernel)
private theorem l269 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,6),(false,9)] (by decide +kernel)
private theorem l270 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,6),(false,9)] (by decide +kernel)
private theorem l271 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,6),(false,12)] (by decide +kernel)
private theorem l272 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,9),(false,12)] (by decide +kernel)
private theorem l273 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,3),(false,6)] (by decide +kernel)
private theorem l274 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,3),(false,9)] (by decide +kernel)
private theorem l275 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,3),(false,12)] (by decide +kernel)
private theorem l276 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,6),(false,12)] (by decide +kernel)
private theorem l277 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,9),(false,12)] (by decide +kernel)
private theorem l278 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,3),(false,6)] (by decide +kernel)
private theorem l279 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,3),(false,9)] (by decide +kernel)
private theorem l280 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,3),(false,12)] (by decide +kernel)
private theorem l281 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,9),(false,12)] (by decide +kernel)
private theorem l282 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,3),(false,12)] (by decide +kernel)
private theorem l283 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,2),(false,7)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,2),(false,7)] (by decide +kernel)
private theorem l284 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,2),(false,8)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,2),(false,8)] (by decide +kernel)
private theorem l285 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,2),(false,7)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,2),(false,7)] (by decide +kernel)
private theorem l286 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,14),(false,2),(false,7)]) :=
  localH s hd hs dir k [(false,1),(false,14),(false,2),(false,7)] (by decide +kernel)
private theorem l287 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,14),(false,7),(false,8)]) :=
  localH s hd hs dir k [(false,1),(false,14),(false,7),(false,8)] (by decide +kernel)
private theorem l288 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,11),(false,2),(false,7)]) :=
  localH s hd hs dir k [(false,4),(false,11),(false,2),(false,7)] (by decide +kernel)
private theorem l289 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,11),(false,2),(false,8)]) :=
  localH s hd hs dir k [(false,4),(false,11),(false,2),(false,8)] (by decide +kernel)
private theorem l290 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,11),(false,2),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,11),(false,2),(false,13)] (by decide +kernel)
private theorem l291 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,11),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,11),(false,7),(false,13)] (by decide +kernel)
private theorem l292 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,11),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,11),(false,8),(false,13)] (by decide +kernel)
private theorem l293 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,14),(false,2),(false,8)]) :=
  localH s hd hs dir k [(false,4),(false,14),(false,2),(false,8)] (by decide +kernel)
private theorem l294 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,11),(false,14),(false,2),(false,8)]) :=
  localH s hd hs dir k [(false,11),(false,14),(false,2),(false,8)] (by decide +kernel)
private theorem l295 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,11),(false,14),(false,7),(false,8)]) :=
  localH s hd hs dir k [(false,11),(false,14),(false,7),(false,8)] (by decide +kernel)
private theorem l296 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,11),(false,14),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,11),(false,14),(false,7),(false,13)] (by decide +kernel)
private theorem l297 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,6),(false,12)] (by decide +kernel)
private theorem l298 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,6),(false,12)] (by decide +kernel)
private theorem l299 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,11),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,4),(false,11),(false,3),(false,6)] (by decide +kernel)
private theorem l300 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,11),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,4),(false,11),(false,3),(false,9)] (by decide +kernel)
private theorem l301 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,11),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,4),(false,11),(false,9),(false,12)] (by decide +kernel)
private theorem l302 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,14),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,4),(false,14),(false,3),(false,6)] (by decide +kernel)
private theorem l303 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,14),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,4),(false,14),(false,3),(false,9)] (by decide +kernel)
private theorem l304 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,14),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,4),(false,14),(false,3),(false,12)] (by decide +kernel)
private theorem l305 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,11),(false,14),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,11),(false,14),(false,6),(false,9)] (by decide +kernel)
private theorem l306 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,11),(false,14),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,11),(false,14),(false,9),(false,12)] (by decide +kernel)
private theorem l307 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,7),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,2),(false,7),(false,3),(false,12)] (by decide +kernel)
private theorem l308 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,7),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,2),(false,7),(false,6),(false,12)] (by decide +kernel)
private theorem l309 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,7),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,2),(false,7),(false,9),(false,12)] (by decide +kernel)
private theorem l310 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,8),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,2),(false,8),(false,6),(false,9)] (by decide +kernel)
private theorem l311 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,8),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,2),(false,8),(false,6),(false,12)] (by decide +kernel)
private theorem l312 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,8),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,2),(false,8),(false,9),(false,12)] (by decide +kernel)
private theorem l313 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,13),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,2),(false,13),(false,3),(false,9)] (by decide +kernel)
private theorem l314 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,13),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,2),(false,13),(false,6),(false,12)] (by decide +kernel)
private theorem l315 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,8),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,7),(false,8),(false,9),(false,12)] (by decide +kernel)
private theorem l316 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,13),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,7),(false,13),(false,3),(false,9)] (by decide +kernel)
private theorem l317 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,13),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,7),(false,13),(false,3),(false,12)] (by decide +kernel)
private theorem l318 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,13),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,7),(false,13),(false,6),(false,9)] (by decide +kernel)
private theorem l319 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,13),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,7),(false,13),(false,9),(false,12)] (by decide +kernel)
private theorem l320 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,13),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,8),(false,13),(false,3),(false,6)] (by decide +kernel)
private theorem l321 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,3)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,3)] (by decide +kernel)
private theorem l322 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,4),(false,6)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,4),(false,6)] (by decide +kernel)
private theorem l323 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,5),(false,6)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,5),(false,6)] (by decide +kernel)
private theorem l324 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,4),(false,6)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,4),(false,6)] (by decide +kernel)
private theorem l325 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,5),(false,6)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,5),(false,6)] (by decide +kernel)
private theorem l326 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,6),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,6),(false,7)] (by decide +kernel)
private theorem l327 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,4),(false,7)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,4),(false,7)] (by decide +kernel)
private theorem l328 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,5),(false,6)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,5),(false,6)] (by decide +kernel)
private theorem l329 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,4),(false,6)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,4),(false,6)] (by decide +kernel)
private theorem l330 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,5),(false,7)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,5),(false,7)] (by decide +kernel)
private theorem l331 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,9),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,9),(false,11)] (by decide +kernel)
private theorem l332 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,10),(false,11)] (by decide +kernel)
private theorem l333 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,8),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,8),(false,9)] (by decide +kernel)
private theorem l334 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,10),(false,11)] (by decide +kernel)
private theorem l335 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,9),(false,10)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,9),(false,10)] (by decide +kernel)
private theorem l336 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,9),(false,11)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,9),(false,11)] (by decide +kernel)
private theorem l337 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,10),(false,11)] (by decide +kernel)
private theorem l338 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,9),(false,10)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,9),(false,10)] (by decide +kernel)
private theorem l339 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,10),(false,11)] (by decide +kernel)
private theorem l340 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,12),(false,14)] (by decide +kernel)
private theorem l341 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,12),(false,14)] (by decide +kernel)
private theorem l342 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,12),(false,13)] (by decide +kernel)
private theorem l343 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,13),(false,15)] (by decide +kernel)
private theorem l344 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,14),(false,15)] (by decide +kernel)
private theorem l345 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,12),(false,13)] (by decide +kernel)
private theorem l346 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,12),(false,14)] (by decide +kernel)
private theorem l347 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,13),(false,14)] (by decide +kernel)
private theorem l348 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,14),(false,15)] (by decide +kernel)
private theorem l349 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,12),(false,13)] (by decide +kernel)
private theorem l350 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,12),(false,14)] (by decide +kernel)
private theorem l351 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,13),(false,14)] (by decide +kernel)
private theorem l352 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,3),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,2),(false,3),(false,13),(false,15)] (by decide +kernel)
private theorem l353 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,7),(false,9),(false,11)]) :=
  localH s hd hs dir k [(false,4),(false,7),(false,9),(false,11)] (by decide +kernel)
private theorem l354 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,7),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,4),(false,7),(false,10),(false,11)] (by decide +kernel)
private theorem l355 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,7),(false,8),(false,11)]) :=
  localH s hd hs dir k [(false,6),(false,7),(false,8),(false,11)] (by decide +kernel)
private theorem l356 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,7),(false,9),(false,11)]) :=
  localH s hd hs dir k [(false,6),(false,7),(false,9),(false,11)] (by decide +kernel)
private theorem l357 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,7),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,6),(false,7),(false,10),(false,11)] (by decide +kernel)
private theorem l358 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,12),(false,13)] (by decide +kernel)
private theorem l359 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,12),(false,15)] (by decide +kernel)
private theorem l360 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,6),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,6),(false,12),(false,13)] (by decide +kernel)
private theorem l361 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,6),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,4),(false,6),(false,13),(false,14)] (by decide +kernel)
private theorem l362 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,7),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,4),(false,7),(false,12),(false,14)] (by decide +kernel)
private theorem l363 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,6),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,5),(false,6),(false,12),(false,13)] (by decide +kernel)
private theorem l364 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,6),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,6),(false,12),(false,14)] (by decide +kernel)
private theorem l365 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,6),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,5),(false,6),(false,14),(false,15)] (by decide +kernel)
private theorem l366 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,7),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,5),(false,7),(false,12),(false,13)] (by decide +kernel)
private theorem l367 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,7),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,7),(false,13),(false,14)] (by decide +kernel)
private theorem l368 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,7),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,6),(false,7),(false,12),(false,14)] (by decide +kernel)
private theorem l369 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,7),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,6),(false,7),(false,13),(false,15)] (by decide +kernel)
private theorem l370 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,9),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,8),(false,9),(false,12),(false,14)] (by decide +kernel)
private theorem l371 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,9),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,8),(false,9),(false,12),(false,15)] (by decide +kernel)
private theorem l372 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,10),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,8),(false,10),(false,12),(false,14)] (by decide +kernel)
private theorem l373 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,10),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,8),(false,10),(false,13),(false,14)] (by decide +kernel)
private theorem l374 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,11),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,8),(false,11),(false,12),(false,14)] (by decide +kernel)
private theorem l375 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,11),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,8),(false,11),(false,12),(false,15)] (by decide +kernel)
private theorem l376 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,11),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,8),(false,11),(false,13),(false,14)] (by decide +kernel)
private theorem l377 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,10),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,9),(false,10),(false,12),(false,13)] (by decide +kernel)
private theorem l378 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,10),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,9),(false,10),(false,14),(false,15)] (by decide +kernel)
private theorem l379 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,11),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,9),(false,11),(false,12),(false,14)] (by decide +kernel)
private theorem l380 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,11),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,9),(false,11),(false,12),(false,15)] (by decide +kernel)
private theorem l381 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,11),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,9),(false,11),(false,13),(false,15)] (by decide +kernel)
private theorem l382 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,11),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,10),(false,11),(false,12),(false,15)] (by decide +kernel)
private theorem l383 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,1),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,1),(false,13)] (by decide +kernel)
private theorem l384 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,5),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,5),(false,13)] (by decide +kernel)
private theorem l385 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,1),(false,5)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,1),(false,5)] (by decide +kernel)
private theorem l386 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,9),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,9),(false,13)] (by decide +kernel)
private theorem l387 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,9),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,9),(false,13)] (by decide +kernel)
private theorem l388 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,1),(false,5)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,1),(false,5)] (by decide +kernel)
private theorem l389 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,1),(false,9)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,1),(false,9)] (by decide +kernel)
private theorem l390 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,9),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,9),(false,13)] (by decide +kernel)
private theorem l391 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,5),(false,9)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,5),(false,9)] (by decide +kernel)
private theorem l392 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,6),(false,10)] (by decide +kernel)
private theorem l393 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,6),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,6),(false,14)] (by decide +kernel)
private theorem l394 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,10),(false,14)] (by decide +kernel)
private theorem l395 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,2),(false,10)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,2),(false,10)] (by decide +kernel)
private theorem l396 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,6),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,6),(false,14)] (by decide +kernel)
private theorem l397 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,2),(false,6)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,2),(false,6)] (by decide +kernel)
private theorem l398 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,6),(false,10)] (by decide +kernel)
private theorem l399 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,10),(false,14)] (by decide +kernel)
private theorem l400 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,2),(false,6)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,2),(false,6)] (by decide +kernel)
private theorem l401 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,2),(false,14)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,2),(false,14)] (by decide +kernel)
private theorem l402 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,3),(false,15)] (by decide +kernel)
private theorem l403 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,3),(false,7)] (by decide +kernel)
private theorem l404 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,11),(false,15)] (by decide +kernel)
private theorem l405 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,3),(false,7)] (by decide +kernel)
private theorem l406 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,3),(false,11)] (by decide +kernel)
private theorem l407 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,2),(false,10)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,2),(false,10)] (by decide +kernel)
private theorem l408 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,9),(false,2),(false,6)]) :=
  localH s hd hs dir k [(false,1),(false,9),(false,2),(false,6)] (by decide +kernel)
private theorem l409 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,9),(false,2),(false,10)]) :=
  localH s hd hs dir k [(false,1),(false,9),(false,2),(false,10)] (by decide +kernel)
private theorem l410 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,9),(false,2),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,9),(false,2),(false,14)] (by decide +kernel)
private theorem l411 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,9),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,9),(false,10),(false,14)] (by decide +kernel)
private theorem l412 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,2),(false,10)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,2),(false,10)] (by decide +kernel)
private theorem l413 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,13),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,5),(false,13),(false,6),(false,10)] (by decide +kernel)
private theorem l414 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,13),(false,2),(false,6)]) :=
  localH s hd hs dir k [(false,9),(false,13),(false,2),(false,6)] (by decide +kernel)
private theorem l415 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,13),(false,6),(false,14)]) :=
  localH s hd hs dir k [(false,9),(false,13),(false,6),(false,14)] (by decide +kernel)
private theorem l416 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,3),(false,11)] (by decide +kernel)
private theorem l417 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,7),(false,11)] (by decide +kernel)
private theorem l418 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,7),(false,15)] (by decide +kernel)
private theorem l419 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,9),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,9),(false,3),(false,15)] (by decide +kernel)
private theorem l420 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,9),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,9),(false,11),(false,15)] (by decide +kernel)
private theorem l421 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,13),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,1),(false,13),(false,3),(false,7)] (by decide +kernel)
private theorem l422 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,13),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,1),(false,13),(false,3),(false,11)] (by decide +kernel)
private theorem l423 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,13),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,13),(false,3),(false,15)] (by decide +kernel)
private theorem l424 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,3),(false,15)] (by decide +kernel)
private theorem l425 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,7),(false,11)] (by decide +kernel)
private theorem l426 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,13),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,9),(false,13),(false,3),(false,7)] (by decide +kernel)
private theorem l427 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,13),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,9),(false,13),(false,7),(false,15)] (by decide +kernel)
private theorem l428 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,6),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,2),(false,6),(false,3),(false,11)] (by decide +kernel)
private theorem l429 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,6),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,2),(false,6),(false,3),(false,15)] (by decide +kernel)
private theorem l430 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,10),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,2),(false,10),(false,3),(false,7)] (by decide +kernel)
private theorem l431 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,10),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,2),(false,10),(false,3),(false,11)] (by decide +kernel)
private theorem l432 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,14),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,2),(false,14),(false,3),(false,11)] (by decide +kernel)
private theorem l433 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,10),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,6),(false,10),(false,3),(false,7)] (by decide +kernel)
private theorem l434 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,10),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,6),(false,10),(false,7),(false,15)] (by decide +kernel)
private theorem l435 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,10),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,6),(false,10),(false,11),(false,15)] (by decide +kernel)
private theorem l436 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,14),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,6),(false,14),(false,3),(false,7)] (by decide +kernel)
private theorem l437 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,14),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,6),(false,14),(false,3),(false,11)] (by decide +kernel)
private theorem l438 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,14),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,6),(false,14),(false,3),(false,15)] (by decide +kernel)
private theorem l439 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,14),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,6),(false,14),(false,7),(false,11)] (by decide +kernel)
private theorem l440 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,14),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,6),(false,14),(false,7),(false,15)] (by decide +kernel)
private theorem l441 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,14),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,6),(false,14),(false,11),(false,15)] (by decide +kernel)
private theorem l442 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,14),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,10),(false,14),(false,3),(false,15)] (by decide +kernel)
private theorem l443 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,1),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,1),(false,14)] (by decide +kernel)
private theorem l444 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,1),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,1),(false,14)] (by decide +kernel)
private theorem l445 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,1),(false,14)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,1),(false,14)] (by decide +kernel)
private theorem l446 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,4),(false,11)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,4),(false,11)] (by decide +kernel)
private theorem l447 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,4),(false,14)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,4),(false,14)] (by decide +kernel)
private theorem l448 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,2),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,2),(false,7)] (by decide +kernel)
private theorem l449 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,7),(false,8)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,7),(false,8)] (by decide +kernel)
private theorem l450 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,2),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,2),(false,7)] (by decide +kernel)
private theorem l451 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,7),(false,8)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,7),(false,8)] (by decide +kernel)
private theorem l452 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,2),(false,8)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,2),(false,8)] (by decide +kernel)
private theorem l453 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,2),(false,13)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,2),(false,13)] (by decide +kernel)
private theorem l454 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,7),(false,8)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,7),(false,8)] (by decide +kernel)
private theorem l455 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,2),(false,7)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,2),(false,7)] (by decide +kernel)
private theorem l456 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,8),(false,13)] (by decide +kernel)
private theorem l457 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,2),(false,7)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,2),(false,7)] (by decide +kernel)
private theorem l458 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,8),(false,13)] (by decide +kernel)
private theorem l459 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,6),(false,9)] (by decide +kernel)
private theorem l460 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,3),(false,12)] (by decide +kernel)
private theorem l461 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,9),(false,12)] (by decide +kernel)
private theorem l462 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,3),(false,6)] (by decide +kernel)
private theorem l463 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,6),(false,9)] (by decide +kernel)
private theorem l464 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,3),(false,6)] (by decide +kernel)
private theorem l465 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,3),(false,9)] (by decide +kernel)
private theorem l466 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,6),(false,9)] (by decide +kernel)
private theorem l467 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,6),(false,12)] (by decide +kernel)
private theorem l468 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,9),(false,12)] (by decide +kernel)
private theorem l469 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,7),(false,13)] (by decide +kernel)
private theorem l470 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,2),(false,8)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,2),(false,8)] (by decide +kernel)
private theorem l471 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,2),(false,13)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,2),(false,13)] (by decide +kernel)
private theorem l472 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,14),(false,2),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,14),(false,2),(false,13)] (by decide +kernel)
private theorem l473 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,14),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,14),(false,8),(false,13)] (by decide +kernel)
private theorem l474 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,3),(false,9)] (by decide +kernel)
private theorem l475 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,3),(false,12)] (by decide +kernel)
private theorem l476 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,6),(false,9)] (by decide +kernel)
private theorem l477 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,3),(false,12)] (by decide +kernel)
private theorem l478 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,6),(false,9)] (by decide +kernel)
private theorem l479 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,9),(false,12)] (by decide +kernel)
private theorem l480 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,14),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,1),(false,14),(false,3),(false,6)] (by decide +kernel)
private theorem l481 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,14),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,1),(false,14),(false,3),(false,9)] (by decide +kernel)
private theorem l482 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,14),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,1),(false,14),(false,6),(false,9)] (by decide +kernel)
private theorem l483 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,14),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,1),(false,14),(false,6),(false,12)] (by decide +kernel)
private theorem l484 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,14),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,1),(false,14),(false,9),(false,12)] (by decide +kernel)
private theorem l485 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,11),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,4),(false,11),(false,3),(false,12)] (by decide +kernel)
private theorem l486 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,11),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,4),(false,11),(false,6),(false,9)] (by decide +kernel)
private theorem l487 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,11),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,4),(false,11),(false,6),(false,12)] (by decide +kernel)
private theorem l488 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,14),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,4),(false,14),(false,6),(false,9)] (by decide +kernel)
private theorem l489 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,11),(false,14),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,11),(false,14),(false,3),(false,6)] (by decide +kernel)
private theorem l490 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,11),(false,14),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,11),(false,14),(false,3),(false,9)] (by decide +kernel)
private theorem l491 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,11),(false,14),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,11),(false,14),(false,3),(false,12)] (by decide +kernel)
private theorem l492 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,11),(false,14),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,11),(false,14),(false,6),(false,12)] (by decide +kernel)
private theorem l493 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,7),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,2),(false,7),(false,3),(false,9)] (by decide +kernel)
private theorem l494 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,7),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,2),(false,7),(false,6),(false,9)] (by decide +kernel)
private theorem l495 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,8),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,2),(false,8),(false,3),(false,6)] (by decide +kernel)
private theorem l496 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,8),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,2),(false,8),(false,3),(false,9)] (by decide +kernel)
private theorem l497 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,13),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,2),(false,13),(false,3),(false,6)] (by decide +kernel)
private theorem l498 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,13),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,2),(false,13),(false,3),(false,12)] (by decide +kernel)
private theorem l499 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,13),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,2),(false,13),(false,9),(false,12)] (by decide +kernel)
private theorem l500 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,8),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,7),(false,8),(false,3),(false,6)] (by decide +kernel)
private theorem l501 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,8),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,7),(false,8),(false,3),(false,9)] (by decide +kernel)
private theorem l502 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,8),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,7),(false,8),(false,6),(false,9)] (by decide +kernel)
private theorem l503 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,13),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,7),(false,13),(false,3),(false,6)] (by decide +kernel)
private theorem l504 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,13),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,7),(false,13),(false,6),(false,12)] (by decide +kernel)
private theorem l505 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,13),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,8),(false,13),(false,3),(false,9)] (by decide +kernel)
private theorem l506 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,13),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,8),(false,13),(false,3),(false,12)] (by decide +kernel)
private theorem l507 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,13),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,8),(false,13),(false,6),(false,12)] (by decide +kernel)
private theorem l508 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,4),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,4),(false,7)] (by decide +kernel)
private theorem l509 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,5),(false,6)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,5),(false,6)] (by decide +kernel)
private theorem l510 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,4),(false,6)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,4),(false,6)] (by decide +kernel)
private theorem l511 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,5),(false,6)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,5),(false,6)] (by decide +kernel)
private theorem l512 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,9),(false,10)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,9),(false,10)] (by decide +kernel)
private theorem l513 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,9),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,9),(false,11)] (by decide +kernel)
private theorem l514 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,10),(false,11)] (by decide +kernel)
private theorem l515 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,8),(false,11)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,8),(false,11)] (by decide +kernel)
private theorem l516 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,13),(false,14)] (by decide +kernel)
private theorem l517 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,12),(false,13)] (by decide +kernel)
private theorem l518 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,12),(false,13)] (by decide +kernel)
private theorem l519 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,13),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,13),(false,14)] (by decide +kernel)
private theorem l520 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,14),(false,15)] (by decide +kernel)
private theorem l521 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,8),(false,9)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,8),(false,9)] (by decide +kernel)
private theorem l522 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,6),(false,9),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,6),(false,9),(false,11)] (by decide +kernel)
private theorem l523 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,6),(false,10),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,6),(false,10),(false,11)] (by decide +kernel)
private theorem l524 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,7),(false,9),(false,10)]) :=
  localH s hd hs dir k [(false,5),(false,7),(false,9),(false,10)] (by decide +kernel)
private theorem l525 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,7),(false,9),(false,10)]) :=
  localH s hd hs dir k [(false,6),(false,7),(false,9),(false,10)] (by decide +kernel)
private theorem l526 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,6),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,6),(false,12),(false,15)] (by decide +kernel)
private theorem l527 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,7),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,6),(false,7),(false,12),(false,13)] (by decide +kernel)
private theorem l528 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,10),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,8),(false,10),(false,12),(false,13)] (by decide +kernel)
private theorem l529 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,5),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,5),(false,13)] (by decide +kernel)
private theorem l530 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,1),(false,5)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,1),(false,5)] (by decide +kernel)
private theorem l531 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,5),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,5),(false,9)] (by decide +kernel)
private theorem l532 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,5),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,5),(false,13)] (by decide +kernel)
private theorem l533 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,5),(false,13)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,5),(false,13)] (by decide +kernel)
private theorem l534 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,2),(false,6)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,2),(false,6)] (by decide +kernel)
private theorem l535 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,10),(false,14)] (by decide +kernel)
private theorem l536 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,2),(false,6)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,2),(false,6)] (by decide +kernel)
private theorem l537 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,10),(false,14)] (by decide +kernel)
private theorem l538 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,2),(false,10)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,2),(false,10)] (by decide +kernel)
private theorem l539 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,2),(false,14)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,2),(false,14)] (by decide +kernel)
private theorem l540 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,7),(false,15)] (by decide +kernel)
private theorem l541 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,3),(false,11)] (by decide +kernel)
private theorem l542 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,3),(false,11)] (by decide +kernel)
private theorem l543 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,7),(false,15)] (by decide +kernel)
private theorem l544 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,13),(false,6),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,13),(false,6),(false,14)] (by decide +kernel)
private theorem l545 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,6),(false,10)] (by decide +kernel)
private theorem l546 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,9),(false,6),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,9),(false,6),(false,14)] (by decide +kernel)
private theorem l547 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,13),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,9),(false,13),(false,6),(false,10)] (by decide +kernel)
private theorem l548 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,3),(false,7)] (by decide +kernel)
private theorem l549 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,3),(false,15)] (by decide +kernel)
private theorem l550 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,9),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,1),(false,9),(false,3),(false,7)] (by decide +kernel)
private theorem l551 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,13),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,13),(false,7),(false,15)] (by decide +kernel)
private theorem l552 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,6),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,2),(false,6),(false,7),(false,11)] (by decide +kernel)
private theorem l553 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,10),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,6),(false,10),(false,7),(false,11)] (by decide +kernel)
private theorem l554 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,1),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,1),(false,14)] (by decide +kernel)
private theorem l555 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,4),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,4),(false,14)] (by decide +kernel)
private theorem l556 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,4),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,4),(false,14)] (by decide +kernel)
private theorem l557 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,1),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,1),(false,11)] (by decide +kernel)
private theorem l558 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,1),(false,11)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,1),(false,11)] (by decide +kernel)
private theorem l559 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,2),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,2),(false,13)] (by decide +kernel)
private theorem l560 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,2),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,2),(false,7)] (by decide +kernel)
private theorem l561 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,7),(false,8)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,7),(false,8)] (by decide +kernel)
private theorem l562 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,7),(false,13)] (by decide +kernel)
private theorem l563 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,6),(false,12)] (by decide +kernel)
private theorem l564 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,3),(false,6)] (by decide +kernel)
private theorem l565 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,3),(false,9)] (by decide +kernel)
private theorem l566 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,15),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,5),(false,15),(false,6),(false,12)] (by decide +kernel)
private theorem l567 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,2),(false,13)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,2),(false,13)] (by decide +kernel)
private theorem l568 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,14),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,1),(false,14),(false,8),(false,13)] (by decide +kernel)
private theorem l569 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,14),(false,2),(false,7)]) :=
  localH s hd hs dir k [(false,4),(false,14),(false,2),(false,7)] (by decide +kernel)
private theorem l570 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,11),(false,14),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,11),(false,14),(false,8),(false,13)] (by decide +kernel)
private theorem l571 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,9),(false,12)] (by decide +kernel)
private theorem l572 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,14),(false,9),(false,12)]) :=
  localH s hd hs dir k [(false,4),(false,14),(false,9),(false,12)] (by decide +kernel)
private theorem l573 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,13),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,2),(false,13),(false,6),(false,9)] (by decide +kernel)
private theorem l574 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,8),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,7),(false,8),(false,6),(false,12)] (by decide +kernel)
private theorem l575 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,4),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,4),(false,7)] (by decide +kernel)
private theorem l576 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,4),(false,5)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,4),(false,5)] (by decide +kernel)
private theorem l577 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,6),(false,9),(false,10)]) :=
  localH s hd hs dir k [(false,4),(false,6),(false,9),(false,10)] (by decide +kernel)
private theorem l578 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,5),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,5),(false,14),(false,15)] (by decide +kernel)
private theorem l579 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,2),(false,10)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,2),(false,10)] (by decide +kernel)
private theorem l580 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,2),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,2),(false,14)] (by decide +kernel)
private theorem l581 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,8),(false,6),(false,14)]) :=
  localH s hd hs dir k [(false,4),(false,8),(false,6),(false,14)] (by decide +kernel)
private theorem l582 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,6),(false,10)] (by decide +kernel)
private theorem l583 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,13),(false,2),(false,10)]) :=
  localH s hd hs dir k [(false,1),(false,13),(false,2),(false,10)] (by decide +kernel)
private theorem l584 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,9),(false,7),(false,11)]) :=
  localH s hd hs dir k [(false,1),(false,9),(false,7),(false,11)] (by decide +kernel)
private theorem l585 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,1),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,1),(false,11)] (by decide +kernel)
private theorem l586 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,1),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,1),(false,11)] (by decide +kernel)
private theorem l587 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,1),(false,4)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,1),(false,4)] (by decide +kernel)
private theorem l588 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,14),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,1),(false,14),(false,7),(false,13)] (by decide +kernel)
private theorem l589 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,3),(false,6)] (by decide +kernel)
private theorem l590 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,14),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,1),(false,14),(false,3),(false,12)] (by decide +kernel)
private theorem l591 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,5),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,5),(false,7)] (by decide +kernel)
private theorem l592 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,4),(false,6)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,4),(false,6)] (by decide +kernel)
private theorem l593 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,5),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,5),(false,7)] (by decide +kernel)
private theorem l594 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,6),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,6),(false,7)] (by decide +kernel)
private theorem l595 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,6),(false,7)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,6),(false,7)] (by decide +kernel)
private theorem l596 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,8),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,8),(false,9)] (by decide +kernel)
private theorem l597 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,8),(false,10)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,8),(false,10)] (by decide +kernel)
private theorem l598 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,8),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,8),(false,11)] (by decide +kernel)
private theorem l599 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,8),(false,9)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,8),(false,9)] (by decide +kernel)
private theorem l600 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,12),(false,13)] (by decide +kernel)
private theorem l601 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,12),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,12),(false,14)] (by decide +kernel)
private theorem l602 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,12),(false,15)] (by decide +kernel)
private theorem l603 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,14),(false,15)] (by decide +kernel)
private theorem l604 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,13),(false,15)] (by decide +kernel)
private theorem l605 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,6),(false,8),(false,9)]) :=
  localH s hd hs dir k [(false,5),(false,6),(false,8),(false,9)] (by decide +kernel)
private theorem l606 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,7),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,5),(false,7),(false,14),(false,15)] (by decide +kernel)
private theorem l607 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,10),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,8),(false,10),(false,12),(false,15)] (by decide +kernel)
private theorem l608 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,1),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,1),(false,9)] (by decide +kernel)
private theorem l609 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,1),(false,9)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,1),(false,9)] (by decide +kernel)
private theorem l610 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,2),(false,6)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,2),(false,6)] (by decide +kernel)
private theorem l611 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,3),(false,11)] (by decide +kernel)
private theorem l612 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,11),(false,15)] (by decide +kernel)
private theorem l613 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,3),(false,7)] (by decide +kernel)
private theorem l614 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,3),(false,15)] (by decide +kernel)
private theorem l615 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,11),(false,15)] (by decide +kernel)
private theorem l616 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,7),(false,15)] (by decide +kernel)
private theorem l617 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,13),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,13),(false,10),(false,14)] (by decide +kernel)
private theorem l618 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,10),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,2),(false,10),(false,3),(false,15)] (by decide +kernel)
private theorem l619 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,14),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,2),(false,14),(false,3),(false,15)] (by decide +kernel)
private theorem l620 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,1),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,1),(false,14)] (by decide +kernel)
private theorem l621 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,4),(false,11)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,4),(false,11)] (by decide +kernel)
private theorem l622 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,2),(false,8)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,2),(false,8)] (by decide +kernel)
private theorem l623 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,3),(false,9)] (by decide +kernel)
private theorem l624 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,3),(false,9)] (by decide +kernel)
private theorem l625 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,6),(false,12)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,6),(false,12)] (by decide +kernel)
private theorem l626 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,14),(false,7),(false,8)]) :=
  localH s hd hs dir k [(false,4),(false,14),(false,7),(false,8)] (by decide +kernel)
private theorem l627 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,14),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,4),(false,14),(false,7),(false,13)] (by decide +kernel)
private theorem l628 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,11),(false,14),(false,2),(false,13)]) :=
  localH s hd hs dir k [(false,11),(false,14),(false,2),(false,13)] (by decide +kernel)
private theorem l629 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,8),(false,10)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,8),(false,10)] (by decide +kernel)
private theorem l630 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,8),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,8),(false,11)] (by decide +kernel)
private theorem l631 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,8),(false,9)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,8),(false,9)] (by decide +kernel)
private theorem l632 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,10),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,8),(false,10),(false,13),(false,15)] (by decide +kernel)
private theorem l633 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,10),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,8),(false,10),(false,14),(false,15)] (by decide +kernel)
private theorem l634 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,9),(false,10),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,9),(false,10),(false,12),(false,15)] (by decide +kernel)
private theorem l635 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,1),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,1),(false,13)] (by decide +kernel)
private theorem l636 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,2),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,2),(false,14)] (by decide +kernel)
private theorem l637 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,3),(false,7)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,3),(false,7)] (by decide +kernel)
private theorem l638 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,12),(false,3),(false,15)]) :=
  localH s hd hs dir k [(false,4),(false,12),(false,3),(false,15)] (by decide +kernel)
private theorem l639 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,9),(false,6),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,9),(false,6),(false,14)] (by decide +kernel)
private theorem l640 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,13),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,13),(false,11),(false,15)] (by decide +kernel)
private theorem l641 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,8),(false,13)] (by decide +kernel)
private theorem l642 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,8),(false,13)] (by decide +kernel)
private theorem l643 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,15),(false,7),(false,8)]) :=
  localH s hd hs dir k [(false,10),(false,15),(false,7),(false,8)] (by decide +kernel)
private theorem l644 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,5),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,0),(false,5),(false,3),(false,6)] (by decide +kernel)
private theorem l645 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,7),(false,8)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,7),(false,8)] (by decide +kernel)
private theorem l646 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,7),(false,8)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,7),(false,8)] (by decide +kernel)
private theorem l647 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,8),(false,13)] (by decide +kernel)
private theorem l648 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,13),(false,15)] (by decide +kernel)
private theorem l649 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,1),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,1),(false,14),(false,15)] (by decide +kernel)
private theorem l650 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,12),(false,15)] (by decide +kernel)
private theorem l651 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,3),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,1),(false,3),(false,12),(false,15)] (by decide +kernel)
private theorem l652 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,7),(false,15)] (by decide +kernel)
private theorem l653 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,11),(false,15)] (by decide +kernel)
private theorem l654 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,7),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,7),(false,15)] (by decide +kernel)
private theorem l655 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,11),(false,15)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,11),(false,15)] (by decide +kernel)
private theorem l656 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,2),(false,8)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,2),(false,8)] (by decide +kernel)
private theorem l657 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,4),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,1),(false,4),(false,8),(false,13)] (by decide +kernel)
private theorem l658 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,14),(false,2),(false,8)]) :=
  localH s hd hs dir k [(false,1),(false,14),(false,2),(false,8)] (by decide +kernel)
private theorem l659 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,4),(false,5)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,4),(false,5)] (by decide +kernel)
private theorem l660 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,2),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,2),(false,13),(false,15)] (by decide +kernel)
private theorem l661 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,1),(false,13)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,1),(false,13)] (by decide +kernel)
private theorem l662 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,13),(false,6),(false,14)]) :=
  localH s hd hs dir k [(false,5),(false,13),(false,6),(false,14)] (by decide +kernel)
private theorem l663 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,10),(false,1),(false,4)]) :=
  localH s hd hs dir k [(false,5),(false,10),(false,1),(false,4)] (by decide +kernel)
private theorem l664 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,2),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,2),(false,13)] (by decide +kernel)
private theorem l665 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,7),(false,13)] (by decide +kernel)
private theorem l666 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,7),(false,13)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,7),(false,13)] (by decide +kernel)
private theorem l667 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,11),(false,14),(false,2),(false,7)]) :=
  localH s hd hs dir k [(false,11),(false,14),(false,2),(false,7)] (by decide +kernel)
private theorem l668 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,2),(false,8),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,2),(false,8),(false,3),(false,12)] (by decide +kernel)
private theorem l669 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,6),(false,7)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,6),(false,7)] (by decide +kernel)
private theorem l670 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,12),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,0),(false,12),(false,6),(false,10)] (by decide +kernel)
private theorem l671 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,3),(false,12),(false,15)]) :=
  localH s hd hs dir k [(false,0),(false,3),(false,12),(false,15)] (by decide +kernel)
private theorem l672 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,9),(false,6),(false,10)]) :=
  localH s hd hs dir k [(false,1),(false,9),(false,6),(false,10)] (by decide +kernel)
private theorem l673 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,2),(false,8),(false,10)]) :=
  localH s hd hs dir k [(false,1),(false,2),(false,8),(false,10)] (by decide +kernel)
private theorem l674 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,8),(false,3),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,8),(false,3),(false,11)] (by decide +kernel)
private theorem l675 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,13),(false,6),(false,9)]) :=
  localH s hd hs dir k [(false,8),(false,13),(false,6),(false,9)] (by decide +kernel)
private theorem l676 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,6),(false,8),(false,10)]) :=
  localH s hd hs dir k [(false,5),(false,6),(false,8),(false,10)] (by decide +kernel)
private theorem l677 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,6),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,6),(false,14)] (by decide +kernel)
private theorem l678 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,1),(false,11)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,1),(false,11)] (by decide +kernel)
private theorem l679 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,7),(false,8),(false,3),(false,12)]) :=
  localH s hd hs dir k [(false,7),(false,8),(false,3),(false,12)] (by decide +kernel)
private theorem l680 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,7),(false,8)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,7),(false,8)] (by decide +kernel)
private theorem l681 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,8),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,8),(false,13)] (by decide +kernel)
private theorem l682 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,6),(false,7),(false,8),(false,10)]) :=
  localH s hd hs dir k [(false,6),(false,7),(false,8),(false,10)] (by decide +kernel)
private theorem l683 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,12),(false,10),(false,14)]) :=
  localH s hd hs dir k [(false,8),(false,12),(false,10),(false,14)] (by decide +kernel)
private theorem l684 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,5),(false,2),(false,14)]) :=
  localH s hd hs dir k [(false,1),(false,5),(false,2),(false,14)] (by decide +kernel)
private theorem l685 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,3),(false,9)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,3),(false,9)] (by decide +kernel)
private theorem l686 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,1),(false,14)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,1),(false,14)] (by decide +kernel)
private theorem l687 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,15),(false,2),(false,13)]) :=
  localH s hd hs dir k [(false,0),(false,15),(false,2),(false,13)] (by decide +kernel)
private theorem l688 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,5),(false,7),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,5),(false,7),(false,13),(false,15)] (by decide +kernel)
private theorem l689 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,11),(false,13),(false,15)]) :=
  localH s hd hs dir k [(false,10),(false,11),(false,13),(false,15)] (by decide +kernel)
private theorem l690 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,13),(false,2),(false,6)]) :=
  localH s hd hs dir k [(false,1),(false,13),(false,2),(false,6)] (by decide +kernel)
private theorem l691 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,4),(false,6),(false,8),(false,11)]) :=
  localH s hd hs dir k [(false,4),(false,6),(false,8),(false,11)] (by decide +kernel)
private theorem l692 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,10),(false,11),(false,14),(false,15)]) :=
  localH s hd hs dir k [(false,10),(false,11),(false,14),(false,15)] (by decide +kernel)
private theorem l693 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,1),(false,11),(false,3),(false,6)]) :=
  localH s hd hs dir k [(false,1),(false,11),(false,3),(false,6)] (by decide +kernel)
private theorem l694 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,8),(false,9),(false,12),(false,13)]) :=
  localH s hd hs dir k [(false,8),(false,9),(false,12),(false,13)] (by decide +kernel)
private theorem l695 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,4),(false,1),(false,5)]) :=
  localH s hd hs dir k [(false,0),(false,4),(false,1),(false,5)] (by decide +kernel)
private theorem l696 (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80)
    (dir : Bool) (k : Pair) : Holds (clueModel s) (listMask (fun i => cellNum (slot dir k (pairAt i))) [(false,0),(false,10),(false,1),(false,4)]) :=
  localH s hd hs dir k [(false,0),(false,10),(false,1),(false,4)] (by decide +kernel)
private theorem u0 (s : Finset Cell) (hn : Normal s) : Holds (clueModel s) (2^(signedAt true (cellNum (0,0,0,0)))) := unitH s hn 0 0 true (by decide)
private theorem u1 (s : Finset Cell) (hn : Normal s) : Holds (clueModel s) (2^(signedAt true (cellNum (0,0,1,0)))) := unitH s hn 0 1 true (by decide)
private theorem u4 (s : Finset Cell) (hn : Normal s) : Holds (clueModel s) (2^(signedAt false (cellNum (0,1,0,0)))) := unitH s hn 1 0 false (by decide)
private theorem u5 (s : Finset Cell) (hn : Normal s) : Holds (clueModel s) (2^(signedAt false (cellNum (0,1,1,0)))) := unitH s hn 1 1 false (by decide)
private theorem u6 (s : Finset Cell) (hn : Normal s) : Holds (clueModel s) (2^(signedAt true (cellNum (0,1,2,0)))) := unitH s hn 1 2 true (by decide)
private theorem u8 (s : Finset Cell) (hn : Normal s) : Holds (clueModel s) (2^(signedAt true (cellNum (0,2,0,0)))) := unitH s hn 2 0 true (by decide)
private structure Guaranteed where
  mask : Nat
  valid : ∀ s : Finset Cell, Determines grid s → s.card ≤ 80 → Normal s → Holds (clueModel s) mask

private def kindAt0x14 (k : Nat) : Nat → Guaranteed := (if k < 7 then (if k < 3 then (if k < 1 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,1),(true,2),(true,13),(true,14)],fun s hd hs _ => l0 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 2 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,1),(true,3),(true,9),(true,11)],fun s hd hs _ => l1 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,0),(true,1),(true,4),(true,5)],fun s hd hs _ => l2 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 5 then (if k < 4 then (fun _ : Nat => ⟨listMask id (([1,6,18,21,194,197,209,214] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g3 s hd⟩) else (fun _ : Nat => ⟨listMask id (([1,7,19,21,131,133,145,151] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g4 s hd⟩)) else (if k < 6 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,0),(true,2),(true,8),(true,10)],fun s hd hs _ => l3 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun _ : Nat => ⟨listMask id (([1,10,34,41,194,201,225,234] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g6 s hd⟩)))) else (if k < 10 then (if k < 8 then (fun _ : Nat => ⟨listMask id (([1,11,35,41,131,137,161,171] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g7 s hd⟩) else (if k < 9 then (fun _ : Nat => ⟨listMask id (([1,12,48,61,64,77,113,124] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g8 s hd⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,0),(true,3),(true,12),(true,15)],fun s hd hs _ => l4 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 12 then (if k < 11 then (fun _ : Nat => ⟨listMask id (([1,14,50,61,194,205,241,254] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g10 s hd⟩) else (fun _ : Nat => ⟨listMask id (([1,15,51,61,131,141,177,191] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g11 s hd⟩)) else (if k < 13 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,2),(true,3),(true,6),(true,7)],fun s hd hs _ => l5 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun _ : Nat => ⟨listMask id (([2,5,17,22,193,198,210,213] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g13 s hd⟩)))))
private def kindAt14x29 (k : Nat) : Nat → Guaranteed := (if k < 21 then (if k < 17 then (if k < 15 then (fun _ : Nat => ⟨listMask id (([2,7,19,22,67,70,82,87] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g15 s hd⟩) else (if k < 16 then (fun _ : Nat => ⟨listMask id (([2,9,33,42,193,202,226,233] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g16 s hd⟩) else (fun _ : Nat => ⟨listMask id (([2,11,35,42,67,74,98,107] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g18 s hd⟩))) else (if k < 19 then (if k < 18 then (fun _ : Nat => ⟨listMask id (([2,12,48,62,128,142,178,188] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g19 s hd⟩) else (fun _ : Nat => ⟨listMask id (([2,13,49,62,193,206,242,253] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g20 s hd⟩)) else (if k < 20 then (fun _ : Nat => ⟨listMask id (([2,15,51,62,67,78,114,127] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g22 s hd⟩) else (fun _ : Nat => ⟨listMask id (([3,5,17,23,129,135,147,149] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g23 s hd⟩)))) else (if k < 25 then (if k < 23 then (if k < 22 then (fun _ : Nat => ⟨listMask id (([3,6,18,23,66,71,83,86] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g24 s hd⟩) else (fun _ : Nat => ⟨listMask id (([3,9,33,43,129,139,163,169] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g26 s hd⟩)) else (if k < 24 then (fun _ : Nat => ⟨listMask id (([3,10,34,43,66,75,99,106] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g27 s hd⟩) else (fun _ : Nat => ⟨listMask id (([3,12,48,63,192,207,243,252] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g29 s hd⟩))) else (if k < 27 then (if k < 26 then (fun _ : Nat => ⟨listMask id (([3,13,49,63,129,143,179,189] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g30 s hd⟩) else (fun _ : Nat => ⟨listMask id (([3,14,50,63,66,79,115,126] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g31 s hd⟩)) else (if k < 28 then (fun _ : Nat => ⟨listMask id (([5,8,52,57,68,73,117,120] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g35 s hd⟩) else (fun _ : Nat => ⟨listMask id (([5,11,55,57,135,137,181,187] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g36 s hd⟩)))))
private def kindAt0x29 (k : Nat) : Nat → Guaranteed := (if k < 14 then (kindAt0x14 k) else (kindAt14x29 k))
private def kindAt29x43 (k : Nat) : Nat → Guaranteed := (if k < 36 then (if k < 32 then (if k < 30 then (fun _ : Nat => ⟨listMask id (([5,12,36,45,68,77,101,108] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g37 s hd⟩) else (if k < 31 then (fun _ : Nat => ⟨listMask id (([5,14,38,45,198,205,229,238] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g39 s hd⟩) else (fun _ : Nat => ⟨listMask id (([5,15,39,45,135,141,165,175] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g40 s hd⟩))) else (if k < 34 then (if k < 33 then (fun _ : Nat => ⟨listMask id (([6,8,52,58,132,138,182,184] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g42 s hd⟩) else (fun _ : Nat => ⟨listMask id (([6,9,53,58,197,202,246,249] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g43 s hd⟩)) else (if k < 35 then (fun _ : Nat => ⟨listMask id (([6,11,55,58,71,74,118,123] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g45 s hd⟩) else (fun _ : Nat => ⟨listMask id (([6,12,36,46,132,142,166,172] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g46 s hd⟩)))) else (if k < 39 then (if k < 37 then (fun _ : Nat => ⟨listMask id (([6,13,37,46,197,206,230,237] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g47 s hd⟩) else (if k < 38 then (fun _ : Nat => ⟨listMask id (([6,15,39,46,71,78,102,111] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g49 s hd⟩) else (fun _ : Nat => ⟨listMask id (([7,8,52,59,196,203,247,248] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g50 s hd⟩))) else (if k < 41 then (if k < 40 then (fun _ : Nat => ⟨listMask id (([7,9,53,59,133,139,183,185] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g51 s hd⟩) else (fun _ : Nat => ⟨listMask id (([7,10,54,59,70,75,119,122] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g52 s hd⟩)) else (if k < 42 then (fun _ : Nat => ⟨listMask id (([7,12,36,47,196,207,231,236] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g54 s hd⟩) else (fun _ : Nat => ⟨listMask id (([7,13,37,47,133,143,167,173] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g55 s hd⟩)))))
private def kindAt43x58 (k : Nat) : Nat → Guaranteed := (if k < 50 then (if k < 46 then (if k < 44 then (fun _ : Nat => ⟨listMask id (([7,14,38,47,70,79,103,110] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g56 s hd⟩) else (if k < 45 then (fun _ : Nat => ⟨listMask id (([8,13,25,28,73,76,88,93] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g61 s hd⟩) else (fun _ : Nat => ⟨listMask id (([8,14,26,28,138,140,152,158] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g62 s hd⟩))) else (if k < 48 then (if k < 47 then (fun _ : Nat => ⟨listMask id (([8,15,27,28,203,204,216,223] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g63 s hd⟩) else (fun _ : Nat => ⟨listMask id (([9,14,26,29,202,205,217,222] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g67 s hd⟩)) else (if k < 49 then (fun _ : Nat => ⟨listMask id (([9,15,27,29,139,141,153,159] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g68 s hd⟩) else (fun _ : Nat => ⟨listMask id (([10,13,25,30,201,206,218,221] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g70 s hd⟩)))) else (if k < 54 then (if k < 52 then (if k < 51 then (fun _ : Nat => ⟨listMask id (([10,15,27,30,75,78,90,95] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g72 s hd⟩) else (fun _ : Nat => ⟨listMask id (([11,13,25,31,137,143,155,157] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g73 s hd⟩)) else (if k < 53 then (fun _ : Nat => ⟨listMask id (([11,14,26,31,74,79,91,94] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g74 s hd⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,0),(true,1),(true,3),(true,5),(true,6),(true,7),(true,8),(true,10),(true,11),(true,12),(true,13),(true,14)],fun s hd hs _ => l6 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 56 then (if k < 55 then (fun _ : Nat => ⟨listMask id (([16,25,49,56,81,88,112,121] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g86 s hd⟩) else (fun _ : Nat => ⟨listMask id (([16,26,50,56,146,152,176,186] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g87 s hd⟩)) else (if k < 57 then (fun _ : Nat => ⟨listMask id (([16,27,51,56,211,216,240,251] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g88 s hd⟩) else (fun _ : Nat => ⟨listMask id (([16,29,33,44,81,92,96,109] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g89 s hd⟩)))))
private def kindAt29x58 (k : Nat) : Nat → Guaranteed := (if k < 43 then (kindAt29x43 k) else (kindAt43x58 k))
private def kindAt0x58 (k : Nat) : Nat → Guaranteed := (if k < 29 then (kindAt0x29 k) else (kindAt29x58 k))
private def kindAt58x72 (k : Nat) : Nat → Guaranteed := (if k < 65 then (if k < 61 then (if k < 59 then (fun _ : Nat => ⟨listMask id (([16,30,34,44,146,156,160,174] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g90 s hd⟩) else (if k < 60 then (fun _ : Nat => ⟨listMask id (([16,31,35,44,211,220,224,239] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g91 s hd⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,4),(true,6),(true,12),(true,14)],fun s hd hs _ => l7 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 63 then (if k < 62 then (fun _ : Nat => ⟨listMask id (([17,26,50,57,210,217,241,250] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g95 s hd⟩) else (fun _ : Nat => ⟨listMask id (([17,27,51,57,147,153,177,187] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g96 s hd⟩)) else (if k < 64 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,4),(true,7),(true,8),(true,11)],fun s hd hs _ => l8 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun _ : Nat => ⟨listMask id (([17,30,34,45,210,221,225,238] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g98 s hd⟩)))) else (if k < 68 then (if k < 66 then (fun _ : Nat => ⟨listMask id (([18,25,49,58,209,218,242,249] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g100 s hd⟩) else (if k < 67 then (fun _ : Nat => ⟨listMask id (([18,27,51,58,83,90,114,123] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g102 s hd⟩) else (fun _ : Nat => ⟨listMask id (([18,29,33,46,209,222,226,237] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g103 s hd⟩))) else (if k < 70 then (if k < 69 then (fun _ : Nat => ⟨listMask id (([18,31,35,46,83,94,98,111] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g105 s hd⟩) else (fun _ : Nat => ⟨listMask id (([19,25,49,59,145,155,179,185] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g106 s hd⟩)) else (if k < 71 then (fun _ : Nat => ⟨listMask id (([19,26,50,59,82,91,115,122] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g107 s hd⟩) else (fun _ : Nat => ⟨listMask id (([19,30,34,47,82,95,99,110] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g109 s hd⟩)))))
private def kindAt72x87 (k : Nat) : Nat → Guaranteed := (if k < 79 then (if k < 75 then (if k < 73 then (fun _ : Nat => ⟨listMask id (([20,25,37,40,85,88,100,105] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g114 s hd⟩) else (if k < 74 then (fun _ : Nat => ⟨listMask id (([20,26,38,40,150,152,164,170] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g115 s hd⟩) else (fun _ : Nat => ⟨listMask id (([20,27,39,40,215,216,228,235] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g116 s hd⟩))) else (if k < 77 then (if k < 76 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,5),(true,6),(true,9),(true,10)],fun s hd hs _ => l9 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun _ : Nat => ⟨listMask id (([21,26,38,41,214,217,229,234] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g120 s hd⟩)) else (if k < 78 then (fun _ : Nat => ⟨listMask id (([21,27,39,41,151,153,165,171] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g121 s hd⟩) else (fun _ : Nat => ⟨listMask id (([21,28,52,61,84,93,117,124] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g122 s hd⟩)))) else (if k < 83 then (if k < 81 then (if k < 80 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,5),(true,7),(true,13),(true,15)],fun s hd hs _ => l10 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun _ : Nat => ⟨listMask id (([21,30,54,61,214,221,245,254] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g124 s hd⟩)) else (if k < 82 then (fun _ : Nat => ⟨listMask id (([21,31,55,61,151,157,181,191] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g125 s hd⟩) else (fun _ : Nat => ⟨listMask id (([22,25,37,42,213,218,230,233] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g127 s hd⟩))) else (if k < 85 then (if k < 84 then (fun _ : Nat => ⟨listMask id (([22,27,39,42,87,90,102,107] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g129 s hd⟩) else (fun _ : Nat => ⟨listMask id (([22,28,52,62,148,158,182,188] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g130 s hd⟩)) else (if k < 86 then (fun _ : Nat => ⟨listMask id (([22,29,53,62,213,222,246,253] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g131 s hd⟩) else (fun _ : Nat => ⟨listMask id (([22,31,55,62,87,94,118,127] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g133 s hd⟩)))))
private def kindAt58x87 (k : Nat) : Nat → Guaranteed := (if k < 72 then (kindAt58x72 k) else (kindAt72x87 k))
private def kindAt87x101 (k : Nat) : Nat → Guaranteed := (if k < 94 then (if k < 90 then (if k < 88 then (fun _ : Nat => ⟨listMask id (([23,25,37,43,149,155,167,169] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g134 s hd⟩) else (if k < 89 then (fun _ : Nat => ⟨listMask id (([23,26,38,43,86,91,103,106] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g135 s hd⟩) else (fun _ : Nat => ⟨listMask id (([23,28,52,63,212,223,247,252] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g137 s hd⟩))) else (if k < 92 then (if k < 91 then (fun _ : Nat => ⟨listMask id (([23,29,53,63,149,159,183,189] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g138 s hd⟩) else (fun _ : Nat => ⟨listMask id (([23,30,54,63,86,95,119,126] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g139 s hd⟩)) else (if k < 93 then (fun _ : Nat => ⟨listMask id (([33,36,48,53,96,101,113,116] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g152 s hd⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,8),(true,9),(true,12),(true,13)],fun s hd hs _ => l11 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 97 then (if k < 95 then (fun _ : Nat => ⟨listMask id (([33,38,50,53,226,229,241,246] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g154 s hd⟩) else (if k < 96 then (fun _ : Nat => ⟨listMask id (([33,39,51,53,163,165,177,183] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g155 s hd⟩) else (fun _ : Nat => ⟨listMask id (([34,36,48,54,160,166,178,180] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g157 s hd⟩))) else (if k < 99 then (if k < 98 then (fun _ : Nat => ⟨listMask id (([34,37,49,54,225,230,242,245] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g158 s hd⟩) else (fun _ : Nat => ⟨listMask id (([34,39,51,54,99,102,114,119] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g160 s hd⟩)) else (if k < 100 then (fun _ : Nat => ⟨listMask id (([35,36,48,55,224,231,243,244] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g161 s hd⟩) else (fun _ : Nat => ⟨listMask id (([35,37,49,55,161,167,179,181] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g162 s hd⟩)))))
private def kindAt101x116 (k : Nat) : Nat → Guaranteed := (if k < 108 then (if k < 104 then (if k < 102 then (fun _ : Nat => ⟨listMask id (([35,38,50,55,98,103,115,118] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g163 s hd⟩) else (if k < 103 then (fun _ : Nat => ⟨listMask id (([41,44,56,61,104,109,121,124] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g176 s hd⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,10),(true,11),(true,14),(true,15)],fun s hd hs _ => l12 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 106 then (if k < 105 then (fun _ : Nat => ⟨listMask id (([41,46,58,61,234,237,249,254] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g178 s hd⟩) else (fun _ : Nat => ⟨listMask id (([41,47,59,61,171,173,185,191] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g179 s hd⟩)) else (if k < 107 then (fun _ : Nat => ⟨listMask id (([42,44,56,62,168,174,186,188] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g181 s hd⟩) else (fun _ : Nat => ⟨listMask id (([42,45,57,62,233,238,250,253] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g182 s hd⟩)))) else (if k < 112 then (if k < 110 then (if k < 109 then (fun _ : Nat => ⟨listMask id (([42,47,59,62,107,110,122,127] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g184 s hd⟩) else (fun _ : Nat => ⟨listMask id (([43,44,56,63,232,239,251,252] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g185 s hd⟩)) else (if k < 111 then (fun _ : Nat => ⟨listMask id (([43,45,57,63,169,175,187,189] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g186 s hd⟩) else (fun _ : Nat => ⟨listMask id (([43,46,58,63,106,111,123,126] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g187 s hd⟩))) else (if k < 114 then (if k < 113 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,0),(true,1),(true,2),(true,4),(true,6),(true,7),(true,9),(true,10),(true,11),(true,12),(true,13),(true,15)],fun s hd hs _ => l13 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,0),(true,1),(true,2),(true,5),(true,6),(true,7),(true,8),(true,9),(true,11),(true,12),(true,14),(true,15)],fun s hd hs _ => l14 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 115 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,0),(true,2),(true,3),(true,4),(true,5),(true,7),(true,9),(true,10),(true,11),(true,12),(true,13),(true,14)],fun s hd hs _ => l15 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun _ : Nat => ⟨listMask id (([64,70,82,84,194,196,208,214] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g222 s hd⟩)))))
private def kindAt87x116 (k : Nat) : Nat → Guaranteed := (if k < 101 then (kindAt87x101 k) else (kindAt101x116 k))
private def kindAt58x116 (k : Nat) : Nat → Guaranteed := (if k < 87 then (kindAt58x87 k) else (kindAt87x116 k))
private def kindAt0x116 (k : Nat) : Nat → Guaranteed := (if k < 58 then (kindAt0x58 k) else (kindAt58x116 k))
private def kindAt116x130 (k : Nat) : Nat → Guaranteed := (if k < 123 then (if k < 119 then (if k < 117 then (fun _ : Nat => ⟨listMask id (([64,71,83,84,131,132,144,151] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g223 s hd⟩) else (if k < 118 then (fun _ : Nat => ⟨listMask id (([64,74,98,104,194,200,224,234] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g225 s hd⟩) else (fun _ : Nat => ⟨listMask id (([64,75,99,104,131,136,160,171] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g226 s hd⟩))) else (if k < 121 then (if k < 120 then (fun _ : Nat => ⟨listMask id (([64,78,114,124,194,204,240,254] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g228 s hd⟩) else (fun _ : Nat => ⟨listMask id (([64,79,115,124,131,140,176,191] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g229 s hd⟩)) else (if k < 122 then (fun _ : Nat => ⟨listMask id (([65,70,82,85,130,133,145,150] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g234 s hd⟩) else (fun _ : Nat => ⟨listMask id (([65,71,83,85,195,197,209,215] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g235 s hd⟩)))) else (if k < 126 then (if k < 124 then (fun _ : Nat => ⟨listMask id (([65,74,98,105,130,137,161,170] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g237 s hd⟩) else (if k < 125 then (fun _ : Nat => ⟨listMask id (([65,75,99,105,195,201,225,235] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g238 s hd⟩) else (fun _ : Nat => ⟨listMask id (([65,78,114,125,130,141,177,190] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g240 s hd⟩))) else (if k < 128 then (if k < 127 then (fun _ : Nat => ⟨listMask id (([65,79,115,125,195,205,241,255] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g241 s hd⟩) else (fun _ : Nat => ⟨listMask id (([66,68,80,86,192,198,210,212] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g242 s hd⟩)) else (if k < 129 then (fun _ : Nat => ⟨listMask id (([66,72,96,106,192,202,226,232] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g244 s hd⟩) else (fun _ : Nat => ⟨listMask id (([66,73,97,106,129,138,162,169] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g245 s hd⟩)))))
private def kindAt130x145 (k : Nat) : Nat → Guaranteed := (if k < 137 then (if k < 133 then (if k < 131 then (fun _ : Nat => ⟨listMask id (([66,76,112,126,192,206,242,252] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g247 s hd⟩) else (if k < 132 then (fun _ : Nat => ⟨listMask id (([66,77,113,126,129,142,178,189] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g248 s hd⟩) else (fun _ : Nat => ⟨listMask id (([67,68,80,87,128,135,147,148] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g250 s hd⟩))) else (if k < 135 then (if k < 134 then (fun _ : Nat => ⟨listMask id (([67,69,81,87,193,199,211,213] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g251 s hd⟩) else (fun _ : Nat => ⟨listMask id (([67,72,96,107,128,139,163,168] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g253 s hd⟩)) else (if k < 136 then (fun _ : Nat => ⟨listMask id (([67,73,97,107,193,203,227,233] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g254 s hd⟩) else (fun _ : Nat => ⟨listMask id (([67,76,112,127,128,143,179,188] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g256 s hd⟩)))) else (if k < 141 then (if k < 139 then (if k < 138 then (fun _ : Nat => ⟨listMask id (([67,77,113,127,193,207,243,253] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g257 s hd⟩) else (fun _ : Nat => ⟨listMask id (([68,75,119,120,135,136,180,187] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g262 s hd⟩)) else (if k < 140 then (fun _ : Nat => ⟨listMask id (([68,78,102,108,198,204,228,238] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g264 s hd⟩) else (fun _ : Nat => ⟨listMask id (([68,79,103,108,135,140,164,175] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g265 s hd⟩))) else (if k < 143 then (if k < 142 then (fun _ : Nat => ⟨listMask id (([69,74,118,121,134,137,181,186] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g269 s hd⟩) else (fun _ : Nat => ⟨listMask id (([69,75,119,121,199,201,245,251] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g270 s hd⟩)) else (if k < 144 then (fun _ : Nat => ⟨listMask id (([69,78,102,109,134,141,165,174] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g272 s hd⟩) else (fun _ : Nat => ⟨listMask id (([69,79,103,109,199,205,229,239] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g273 s hd⟩)))))
private def kindAt116x145 (k : Nat) : Nat → Guaranteed := (if k < 130 then (kindAt116x130 k) else (kindAt130x145 k))
private def kindAt145x159 (k : Nat) : Nat → Guaranteed := (if k < 152 then (if k < 148 then (if k < 146 then (fun _ : Nat => ⟨listMask id (([70,73,117,122,133,138,182,185] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g274 s hd⟩) else (if k < 147 then (fun _ : Nat => ⟨listMask id (([70,76,100,110,196,206,230,236] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g276 s hd⟩) else (fun _ : Nat => ⟨listMask id (([70,77,101,110,133,142,166,173] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g277 s hd⟩))) else (if k < 150 then (if k < 149 then (fun _ : Nat => ⟨listMask id (([71,72,116,123,132,139,183,184] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g279 s hd⟩) else (fun _ : Nat => ⟨listMask id (([71,76,100,111,132,143,167,172] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g281 s hd⟩)) else (if k < 151 then (fun _ : Nat => ⟨listMask id (([71,77,101,111,197,207,231,237] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g282 s hd⟩) else (fun _ : Nat => ⟨listMask id (([72,78,90,92,202,204,216,222] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g287 s hd⟩)))) else (if k < 155 then (if k < 153 then (fun _ : Nat => ⟨listMask id (([72,79,91,92,139,140,152,159] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g288 s hd⟩) else (if k < 154 then (fun _ : Nat => ⟨listMask id (([73,78,90,93,138,141,153,158] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g292 s hd⟩) else (fun _ : Nat => ⟨listMask id (([73,79,91,93,203,205,217,223] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g293 s hd⟩))) else (if k < 157 then (if k < 156 then (fun _ : Nat => ⟨listMask id (([74,76,88,94,200,206,218,220] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g294 s hd⟩) else (fun _ : Nat => ⟨listMask id (([74,77,89,94,137,142,154,157] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g295 s hd⟩)) else (if k < 158 then (fun _ : Nat => ⟨listMask id (([75,76,88,95,136,143,155,156] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g297 s hd⟩) else (fun _ : Nat => ⟨listMask id (([75,77,89,95,201,207,219,221] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g298 s hd⟩)))))
private def kindAt159x174 (k : Nat) : Nat → Guaranteed := (if k < 166 then (if k < 162 then (if k < 160 then (fun _ : Nat => ⟨listMask id (([80,90,114,120,210,216,240,250] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g307 s hd⟩) else (if k < 161 then (fun _ : Nat => ⟨listMask id (([80,91,115,120,147,152,176,187] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g308 s hd⟩) else (fun _ : Nat => ⟨listMask id (([80,95,99,108,147,156,160,175] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g310 s hd⟩))) else (if k < 164 then (if k < 163 then (fun _ : Nat => ⟨listMask id (([81,90,114,121,146,153,177,186] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g314 s hd⟩) else (fun _ : Nat => ⟨listMask id (([81,91,115,121,211,217,241,251] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g315 s hd⟩)) else (if k < 165 then (fun _ : Nat => ⟨listMask id (([81,94,98,109,146,157,161,174] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g317 s hd⟩) else (fun _ : Nat => ⟨listMask id (([82,88,112,122,208,218,242,248] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g318 s hd⟩)))) else (if k < 170 then (if k < 168 then (if k < 167 then (fun _ : Nat => ⟨listMask id (([82,89,113,122,145,154,178,185] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g319 s hd⟩) else (fun _ : Nat => ⟨listMask id (([82,93,97,110,145,158,162,173] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g321 s hd⟩)) else (if k < 169 then (fun _ : Nat => ⟨listMask id (([83,88,112,123,144,155,179,184] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g323 s hd⟩) else (fun _ : Nat => ⟨listMask id (([83,89,113,123,209,219,243,249] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g324 s hd⟩))) else (if k < 172 then (if k < 171 then (fun _ : Nat => ⟨listMask id (([83,92,96,111,144,159,163,172] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g326 s hd⟩) else (fun _ : Nat => ⟨listMask id (([83,93,97,111,209,223,227,237] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g327 s hd⟩)) else (if k < 173 then (fun _ : Nat => ⟨listMask id (([84,90,102,104,214,216,228,234] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g332 s hd⟩) else (fun _ : Nat => ⟨listMask id (([84,91,103,104,151,152,164,171] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g333 s hd⟩)))))
private def kindAt145x174 (k : Nat) : Nat → Guaranteed := (if k < 159 then (kindAt145x159 k) else (kindAt159x174 k))
private def kindAt116x174 (k : Nat) : Nat → Guaranteed := (if k < 145 then (kindAt116x145 k) else (kindAt145x174 k))
private def kindAt174x188 (k : Nat) : Nat → Guaranteed := (if k < 181 then (if k < 177 then (if k < 175 then (fun _ : Nat => ⟨listMask id (([84,95,119,124,151,156,180,191] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g335 s hd⟩) else (if k < 176 then (fun _ : Nat => ⟨listMask id (([85,94,118,125,150,157,181,190] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g340 s hd⟩) else (fun _ : Nat => ⟨listMask id (([85,95,119,125,215,221,245,255] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g341 s hd⟩))) else (if k < 179 then (if k < 178 then (fun _ : Nat => ⟨listMask id (([86,89,101,106,149,154,166,169] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g342 s hd⟩) else (fun _ : Nat => ⟨listMask id (([86,92,116,126,212,222,246,252] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g344 s hd⟩)) else (if k < 180 then (fun _ : Nat => ⟨listMask id (([86,93,117,126,149,158,182,189] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g345 s hd⟩) else (fun _ : Nat => ⟨listMask id (([87,88,100,107,148,155,167,168] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g347 s hd⟩)))) else (if k < 184 then (if k < 182 then (fun _ : Nat => ⟨listMask id (([87,89,101,107,213,219,231,233] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g348 s hd⟩) else (if k < 183 then (fun _ : Nat => ⟨listMask id (([87,92,116,127,148,159,183,188] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g350 s hd⟩) else (fun _ : Nat => ⟨listMask id (([87,93,117,127,213,223,247,253] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g351 s hd⟩))) else (if k < 186 then (if k < 185 then (fun _ : Nat => ⟨listMask id (([96,102,114,116,226,228,240,246] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g364 s hd⟩) else (fun _ : Nat => ⟨listMask id (([96,103,115,116,163,164,176,183] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g365 s hd⟩)) else (if k < 187 then (fun _ : Nat => ⟨listMask id (([97,102,114,117,162,165,177,182] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g369 s hd⟩) else (fun _ : Nat => ⟨listMask id (([97,103,115,117,227,229,241,247] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g370 s hd⟩)))))
private def kindAt188x203 (k : Nat) : Nat → Guaranteed := (if k < 195 then (if k < 191 then (if k < 189 then (fun _ : Nat => ⟨listMask id (([98,100,112,118,224,230,242,244] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g371 s hd⟩) else (if k < 190 then (fun _ : Nat => ⟨listMask id (([98,101,113,118,161,166,178,181] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g372 s hd⟩) else (fun _ : Nat => ⟨listMask id (([99,100,112,119,160,167,179,180] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g374 s hd⟩))) else (if k < 193 then (if k < 192 then (fun _ : Nat => ⟨listMask id (([99,101,113,119,225,231,243,245] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g375 s hd⟩) else (fun _ : Nat => ⟨listMask id (([104,111,123,124,171,172,184,191] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g384 s hd⟩)) else (if k < 194 then (fun _ : Nat => ⟨listMask id (([105,110,122,125,170,173,185,190] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g388 s hd⟩) else (fun _ : Nat => ⟨listMask id (([105,111,123,125,235,237,249,255] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g389 s hd⟩)))) else (if k < 199 then (if k < 197 then (if k < 196 then (fun _ : Nat => ⟨listMask id (([106,108,120,126,232,238,250,252] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g390 s hd⟩) else (fun _ : Nat => ⟨listMask id (([106,109,121,126,169,174,186,189] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g391 s hd⟩)) else (if k < 198 then (fun _ : Nat => ⟨listMask id (([107,108,120,127,168,175,187,188] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g393 s hd⟩) else (fun _ : Nat => ⟨listMask id (([107,109,121,127,233,239,251,253] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g394 s hd⟩))) else (if k < 201 then (if k < 200 then (fun _ : Nat => ⟨listMask id (([128,133,145,148,193,196,208,213] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g418 s hd⟩) else (fun _ : Nat => ⟨listMask id (([128,137,161,168,193,200,224,233] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g420 s hd⟩)) else (if k < 202 then (fun _ : Nat => ⟨listMask id (([128,141,177,188,193,204,240,253] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g422 s hd⟩) else (fun _ : Nat => ⟨listMask id (([129,132,144,149,192,197,209,212] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g423 s hd⟩)))))
private def kindAt174x203 (k : Nat) : Nat → Guaranteed := (if k < 188 then (kindAt174x188 k) else (kindAt188x203 k))
private def kindAt203x217 (k : Nat) : Nat → Guaranteed := (if k < 210 then (if k < 206 then (if k < 204 then (fun _ : Nat => ⟨listMask id (([129,136,160,169,192,201,225,232] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g425 s hd⟩) else (if k < 205 then (fun _ : Nat => ⟨listMask id (([129,140,176,189,192,205,241,252] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g427 s hd⟩) else (fun _ : Nat => ⟨listMask id (([130,135,147,150,195,198,210,215] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g431 s hd⟩))) else (if k < 208 then (if k < 207 then (fun _ : Nat => ⟨listMask id (([130,139,163,170,195,202,226,235] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g433 s hd⟩) else (fun _ : Nat => ⟨listMask id (([130,143,179,190,195,206,242,255] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g435 s hd⟩)) else (if k < 209 then (fun _ : Nat => ⟨listMask id (([131,142,178,191,194,207,243,254] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g438 s hd⟩) else (fun _ : Nat => ⟨listMask id (([132,137,181,184,197,200,244,249] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g442 s hd⟩)))) else (if k < 213 then (if k < 211 then (fun _ : Nat => ⟨listMask id (([132,141,165,172,197,204,228,237] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g444 s hd⟩) else (if k < 212 then (fun _ : Nat => ⟨listMask id (([133,140,164,173,196,205,229,236] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g446 s hd⟩) else (fun _ : Nat => ⟨listMask id (([134,139,183,186,199,202,246,251] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g450 s hd⟩))) else (if k < 215 then (if k < 214 then (fun _ : Nat => ⟨listMask id (([134,143,167,174,199,206,230,239] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g452 s hd⟩) else (fun _ : Nat => ⟨listMask id (([135,142,166,175,198,207,231,238] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g454 s hd⟩)) else (if k < 216 then (fun _ : Nat => ⟨listMask id (([136,141,153,156,201,204,216,221] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g458 s hd⟩) else (fun _ : Nat => ⟨listMask id (([137,140,152,157,200,205,217,220] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g459 s hd⟩)))))
private def kindAt217x232 (k : Nat) : Nat → Guaranteed := (if k < 224 then (if k < 220 then (if k < 218 then (fun _ : Nat => ⟨listMask id (([138,143,155,158,203,206,218,223] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g463 s hd⟩) else (if k < 219 then (fun _ : Nat => ⟨listMask id (([139,142,154,159,202,207,219,222] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g464 s hd⟩) else (fun _ : Nat => ⟨listMask id (([144,153,177,184,209,216,240,249] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g470 s hd⟩))) else (if k < 222 then (if k < 221 then (fun _ : Nat => ⟨listMask id (([144,157,161,172,209,220,224,237] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g472 s hd⟩) else (fun _ : Nat => ⟨listMask id (([145,152,176,185,208,217,241,248] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g473 s hd⟩)) else (if k < 223 then (fun _ : Nat => ⟨listMask id (([145,156,160,173,208,221,225,236] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g475 s hd⟩) else (fun _ : Nat => ⟨listMask id (([146,155,179,186,211,218,242,251] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g479 s hd⟩)))) else (if k < 228 then (if k < 226 then (if k < 225 then (fun _ : Nat => ⟨listMask id (([146,159,163,174,211,222,226,239] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g481 s hd⟩) else (fun _ : Nat => ⟨listMask id (([147,154,178,187,210,219,243,250] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g482 s hd⟩)) else (if k < 227 then (fun _ : Nat => ⟨listMask id (([147,158,162,175,210,223,227,238] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g484 s hd⟩) else (fun _ : Nat => ⟨listMask id (([148,153,165,168,213,216,228,233] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g488 s hd⟩))) else (if k < 230 then (if k < 229 then (fun _ : Nat => ⟨listMask id (([148,157,181,188,213,220,244,253] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g490 s hd⟩) else (fun _ : Nat => ⟨listMask id (([149,152,164,169,212,217,229,232] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g491 s hd⟩)) else (if k < 231 then (fun _ : Nat => ⟨listMask id (([149,156,180,189,212,221,245,252] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g493 s hd⟩) else (fun _ : Nat => ⟨listMask id (([150,159,183,190,215,222,246,255] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g498 s hd⟩)))))
private def kindAt203x232 (k : Nat) : Nat → Guaranteed := (if k < 217 then (kindAt203x217 k) else (kindAt217x232 k))
private def kindAt174x232 (k : Nat) : Nat → Guaranteed := (if k < 203 then (kindAt174x203 k) else (kindAt203x232 k))
private def kindAt116x232 (k : Nat) : Nat → Guaranteed := (if k < 174 then (kindAt116x174 k) else (kindAt174x232 k))
private def kindAt0x232 (k : Nat) : Nat → Guaranteed := (if k < 116 then (kindAt0x116 k) else (kindAt116x232 k))
private def kindAt232x246 (k : Nat) : Nat → Guaranteed := (if k < 239 then (if k < 235 then (if k < 233 then (fun _ : Nat => ⟨listMask id (([151,154,166,171,214,219,231,234] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g499 s hd⟩) else (if k < 234 then (fun _ : Nat => ⟨listMask id (([151,158,182,191,214,223,247,254] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g501 s hd⟩) else (fun _ : Nat => ⟨listMask id (([160,165,177,180,225,228,240,245] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g509 s hd⟩))) else (if k < 237 then (if k < 236 then (fun _ : Nat => ⟨listMask id (([161,164,176,181,224,229,241,244] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g510 s hd⟩) else (fun _ : Nat => ⟨listMask id (([162,167,179,182,227,230,242,247] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g514 s hd⟩)) else (if k < 238 then (fun _ : Nat => ⟨listMask id (([163,166,178,183,226,231,243,246] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g515 s hd⟩) else (fun _ : Nat => ⟨listMask id (([168,173,185,188,233,236,248,253] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g521 s hd⟩)))) else (if k < 242 then (if k < 240 then (fun _ : Nat => ⟨listMask id (([169,172,184,189,232,237,249,252] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g522 s hd⟩) else (if k < 241 then (fun _ : Nat => ⟨listMask id (([170,175,187,190,235,238,250,255] : List Nat).map (fun n => (true,n))),fun s hd _ _ => g526 s hd⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,0),(true,1),(true,3),(true,4),(true,6),(true,7),(true,8),(true,9),(true,10),(true,13),(true,14),(true,15)],fun s hd hs _ => l16 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 244 then (if k < 243 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,2)],fun s hd hs _ => l17 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,3)],fun s hd hs _ => l18 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 245 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,12),(true,13),(true,14),(true,15)],fun s hd hs _ => l19 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,6),(false,7)],fun s hd hs _ => l20 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt246x261 (k : Nat) : Nat → Guaranteed := (if k < 253 then (if k < 249 then (if k < 247 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,8),(false,11)],fun s hd hs _ => l21 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 248 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,12)],fun s hd hs _ => l22 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,1),(false,9)],fun s hd hs _ => l23 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 251 then (if k < 250 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,1),(false,13)],fun s hd hs _ => l24 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,6),(false,10)],fun s hd hs _ => l25 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 252 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,6),(false,14)],fun s hd hs _ => l26 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,0),(true,1),(true,2),(true,3)],fun s hd hs _ => l27 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 257 then (if k < 255 then (if k < 254 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,3)],fun s hd hs _ => l28 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,4),(true,5),(true,6),(true,7)],fun s hd hs _ => l29 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 256 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,6)],fun s hd hs _ => l30 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,7)],fun s hd hs _ => l31 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 259 then (if k < 258 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,6),(false,7)],fun s hd hs _ => l32 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,6),(false,7)],fun s hd hs _ => l33 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 260 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,8),(true,9),(true,10),(true,11)],fun s hd hs _ => l34 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,9),(false,10)],fun s hd hs _ => l35 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt232x261 (k : Nat) : Nat → Guaranteed := (if k < 246 then (kindAt232x246 k) else (kindAt246x261 k))
private def kindAt261x275 (k : Nat) : Nat → Guaranteed := (if k < 268 then (if k < 264 then (if k < 262 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,9),(false,11)],fun s hd hs _ => l36 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 263 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,10),(false,11)],fun s hd hs _ => l37 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,10),(false,11)],fun s hd hs _ => l38 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 266 then (if k < 265 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,12),(false,13),(false,14)],fun s hd hs _ => l39 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,12),(false,13),(false,15)],fun s hd hs _ => l40 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 267 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,12),(false,14),(false,15)],fun s hd hs _ => l41 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,13),(false,14),(false,15)],fun s hd hs _ => l42 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 271 then (if k < 269 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,5),(false,7)],fun s hd hs _ => l43 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 270 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,4),(false,7)],fun s hd hs _ => l44 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,4),(false,5)],fun s hd hs _ => l45 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 273 then (if k < 272 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,5),(false,7)],fun s hd hs _ => l46 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,4),(false,5)],fun s hd hs _ => l47 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 274 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,4),(false,7)],fun s hd hs _ => l48 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,4),(false,5)],fun s hd hs _ => l49 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt275x290 (k : Nat) : Nat → Guaranteed := (if k < 282 then (if k < 278 then (if k < 276 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,4),(false,6)],fun s hd hs _ => l50 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 277 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,4),(false,7)],fun s hd hs _ => l51 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,5),(false,6)],fun s hd hs _ => l52 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 280 then (if k < 279 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,5),(false,7)],fun s hd hs _ => l53 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,8),(false,9)],fun s hd hs _ => l54 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 281 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,9),(false,10)],fun s hd hs _ => l55 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,9),(false,10)],fun s hd hs _ => l56 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 286 then (if k < 284 then (if k < 283 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,9),(false,11)],fun s hd hs _ => l57 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,8),(false,11)],fun s hd hs _ => l58 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 285 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,8),(false,10)],fun s hd hs _ => l59 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,8),(false,9)],fun s hd hs _ => l60 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 288 then (if k < 287 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,8),(false,10)],fun s hd hs _ => l61 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,8),(false,11)],fun s hd hs _ => l62 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 289 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,9),(false,10)],fun s hd hs _ => l63 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,9),(false,11)],fun s hd hs _ => l64 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt261x290 (k : Nat) : Nat → Guaranteed := (if k < 275 then (kindAt261x275 k) else (kindAt275x290 k))
private def kindAt232x290 (k : Nat) : Nat → Guaranteed := (if k < 261 then (kindAt232x261 k) else (kindAt261x290 k))
private def kindAt290x304 (k : Nat) : Nat → Guaranteed := (if k < 297 then (if k < 293 then (if k < 291 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,10),(false,11)],fun s hd hs _ => l65 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 292 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,13),(false,14)],fun s hd hs _ => l66 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,12),(false,14)],fun s hd hs _ => l67 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 295 then (if k < 294 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,12),(false,15)],fun s hd hs _ => l68 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,13),(false,15)],fun s hd hs _ => l69 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 296 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,12),(false,15)],fun s hd hs _ => l70 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,14),(false,15)],fun s hd hs _ => l71 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 300 then (if k < 298 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,8),(false,10)],fun s hd hs _ => l72 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 299 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,8),(false,11)],fun s hd hs _ => l73 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,9),(false,10)],fun s hd hs _ => l74 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 302 then (if k < 301 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,9),(false,11)],fun s hd hs _ => l75 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,10),(false,11)],fun s hd hs _ => l76 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 303 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,6),(false,8),(false,9)],fun s hd hs _ => l77 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,6),(false,8),(false,10)],fun s hd hs _ => l78 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt304x319 (k : Nat) : Nat → Guaranteed := (if k < 311 then (if k < 307 then (if k < 305 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,6),(false,9),(false,11)],fun s hd hs _ => l79 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 306 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,6),(false,10),(false,11)],fun s hd hs _ => l80 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,7),(false,8),(false,9)],fun s hd hs _ => l81 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 309 then (if k < 308 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,7),(false,8),(false,10)],fun s hd hs _ => l82 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,7),(false,9),(false,10)],fun s hd hs _ => l83 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 310 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,6),(false,8),(false,11)],fun s hd hs _ => l84 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,7),(false,8),(false,9)],fun s hd hs _ => l85 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 315 then (if k < 313 then (if k < 312 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,7),(false,8),(false,10)],fun s hd hs _ => l86 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,7),(false,8),(false,11)],fun s hd hs _ => l87 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 314 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,7),(false,9),(false,11)],fun s hd hs _ => l88 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,7),(false,10),(false,11)],fun s hd hs _ => l89 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 317 then (if k < 316 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,7),(false,8),(false,9)],fun s hd hs _ => l90 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,12),(false,14)],fun s hd hs _ => l91 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 318 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,13),(false,14)],fun s hd hs _ => l92 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,13),(false,15)],fun s hd hs _ => l93 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt290x319 (k : Nat) : Nat → Guaranteed := (if k < 304 then (kindAt290x304 k) else (kindAt304x319 k))
private def kindAt319x333 (k : Nat) : Nat → Guaranteed := (if k < 326 then (if k < 322 then (if k < 320 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,6),(false,13),(false,15)],fun s hd hs _ => l94 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 321 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,6),(false,14),(false,15)],fun s hd hs _ => l95 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,7),(false,12),(false,13)],fun s hd hs _ => l96 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 324 then (if k < 323 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,7),(false,12),(false,15)],fun s hd hs _ => l97 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,7),(false,13),(false,14)],fun s hd hs _ => l98 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 325 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,7),(false,13),(false,15)],fun s hd hs _ => l99 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,7),(false,14),(false,15)],fun s hd hs _ => l100 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 329 then (if k < 327 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,6),(false,12),(false,15)],fun s hd hs _ => l101 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 328 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,6),(false,13),(false,14)],fun s hd hs _ => l102 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,6),(false,13),(false,15)],fun s hd hs _ => l103 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 331 then (if k < 330 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,7),(false,12),(false,14)],fun s hd hs _ => l104 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,7),(false,12),(false,15)],fun s hd hs _ => l105 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 332 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,7),(false,12),(false,15)],fun s hd hs _ => l106 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,7),(false,13),(false,14)],fun s hd hs _ => l107 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt333x348 (k : Nat) : Nat → Guaranteed := (if k < 340 then (if k < 336 then (if k < 334 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,7),(false,14),(false,15)],fun s hd hs _ => l108 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 335 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,9),(false,13),(false,14)],fun s hd hs _ => l109 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,9),(false,13),(false,15)],fun s hd hs _ => l110 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 338 then (if k < 337 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,9),(false,14),(false,15)],fun s hd hs _ => l111 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,11),(false,12),(false,13)],fun s hd hs _ => l112 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 339 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,11),(false,13),(false,15)],fun s hd hs _ => l113 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,11),(false,14),(false,15)],fun s hd hs _ => l114 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 344 then (if k < 342 then (if k < 341 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,10),(false,12),(false,14)],fun s hd hs _ => l115 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,10),(false,13),(false,14)],fun s hd hs _ => l116 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 343 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,10),(false,13),(false,15)],fun s hd hs _ => l117 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,11),(false,12),(false,13)],fun s hd hs _ => l118 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 346 then (if k < 345 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,11),(false,13),(false,14)],fun s hd hs _ => l119 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,11),(false,14),(false,15)],fun s hd hs _ => l120 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 347 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,11),(false,12),(false,13)],fun s hd hs _ => l121 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,11),(false,12),(false,14)],fun s hd hs _ => l122 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt319x348 (k : Nat) : Nat → Guaranteed := (if k < 333 then (kindAt319x333 k) else (kindAt333x348 k))
private def kindAt290x348 (k : Nat) : Nat → Guaranteed := (if k < 319 then (kindAt290x319 k) else (kindAt319x348 k))
private def kindAt232x348 (k : Nat) : Nat → Guaranteed := (if k < 290 then (kindAt232x290 k) else (kindAt290x348 k))
private def kindAt348x362 (k : Nat) : Nat → Guaranteed := (if k < 355 then (if k < 351 then (if k < 349 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,11),(false,13),(false,14)],fun s hd hs _ => l123 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 350 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,0),(true,4),(true,8),(true,12)],fun s hd hs _ => l124 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,8)],fun s hd hs _ => l125 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 353 then (if k < 352 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,12)],fun s hd hs _ => l126 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,12)],fun s hd hs _ => l127 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 354 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,1),(true,5),(true,9),(true,13)],fun s hd hs _ => l128 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,9)],fun s hd hs _ => l129 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 358 then (if k < 356 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,13)],fun s hd hs _ => l130 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 357 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,9),(false,13)],fun s hd hs _ => l131 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,13)],fun s hd hs _ => l132 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 360 then (if k < 359 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,2),(true,6),(true,10),(true,14)],fun s hd hs _ => l133 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,6),(false,10)],fun s hd hs _ => l134 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 361 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,6),(false,14)],fun s hd hs _ => l135 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,10),(false,14)],fun s hd hs _ => l136 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt362x377 (k : Nat) : Nat → Guaranteed := (if k < 369 then (if k < 365 then (if k < 363 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,10),(false,14)],fun s hd hs _ => l137 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 364 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,3),(true,7),(true,11),(true,15)],fun s hd hs _ => l138 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,3),(false,7),(false,11)],fun s hd hs _ => l139 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 367 then (if k < 366 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,3),(false,7),(false,15)],fun s hd hs _ => l140 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,3),(false,11),(false,15)],fun s hd hs _ => l141 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 368 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,11),(false,15)],fun s hd hs _ => l142 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,1),(false,9)],fun s hd hs _ => l143 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 373 then (if k < 371 then (if k < 370 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,5),(false,9)],fun s hd hs _ => l144 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,9),(false,13)],fun s hd hs _ => l145 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 372 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,5),(false,9)],fun s hd hs _ => l146 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,1),(false,13)],fun s hd hs _ => l147 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 375 then (if k < 374 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,5),(false,9)],fun s hd hs _ => l148 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,5),(false,13)],fun s hd hs _ => l149 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 376 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,9),(false,13)],fun s hd hs _ => l150 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,1),(false,5)],fun s hd hs _ => l151 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt348x377 (k : Nat) : Nat → Guaranteed := (if k < 362 then (kindAt348x362 k) else (kindAt362x377 k))
private def kindAt377x391 (k : Nat) : Nat → Guaranteed := (if k < 384 then (if k < 380 then (if k < 378 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,1),(false,9)],fun s hd hs _ => l152 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 379 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,1),(false,13)],fun s hd hs _ => l153 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,5),(false,9)],fun s hd hs _ => l154 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 382 then (if k < 381 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,5),(false,13)],fun s hd hs _ => l155 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,1),(false,5)],fun s hd hs _ => l156 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 383 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,2),(false,14)],fun s hd hs _ => l157 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,10),(false,14)],fun s hd hs _ => l158 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 387 then (if k < 385 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,2),(false,6)],fun s hd hs _ => l159 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 386 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,2),(false,10)],fun s hd hs _ => l160 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,2),(false,14)],fun s hd hs _ => l161 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 389 then (if k < 388 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,6),(false,10)],fun s hd hs _ => l162 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,2),(false,10)],fun s hd hs _ => l163 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 390 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,6),(false,10)],fun s hd hs _ => l164 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,6),(false,14)],fun s hd hs _ => l165 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt391x406 (k : Nat) : Nat → Guaranteed := (if k < 398 then (if k < 394 then (if k < 392 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,7),(false,11)],fun s hd hs _ => l166 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 393 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,7),(false,11)],fun s hd hs _ => l167 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,3),(false,7)],fun s hd hs _ => l168 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 396 then (if k < 395 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,7),(false,11)],fun s hd hs _ => l169 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,3),(false,7)],fun s hd hs _ => l170 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 397 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,3),(false,11)],fun s hd hs _ => l171 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,3),(false,15)],fun s hd hs _ => l172 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 402 then (if k < 400 then (if k < 399 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,7),(false,15)],fun s hd hs _ => l173 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,11),(false,15)],fun s hd hs _ => l174 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 401 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,7),(false,11)],fun s hd hs _ => l175 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,3),(false,15)],fun s hd hs _ => l176 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 404 then (if k < 403 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,7),(false,11)],fun s hd hs _ => l177 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,2),(false,6)],fun s hd hs _ => l178 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 405 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,10),(false,14)],fun s hd hs _ => l179 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,13),(false,6),(false,10)],fun s hd hs _ => l180 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt377x406 (k : Nat) : Nat → Guaranteed := (if k < 391 then (kindAt377x391 k) else (kindAt391x406 k))
private def kindAt348x406 (k : Nat) : Nat → Guaranteed := (if k < 377 then (kindAt348x377 k) else (kindAt377x406 k))
private def kindAt406x420 (k : Nat) : Nat → Guaranteed := (if k < 413 then (if k < 409 then (if k < 407 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,2),(false,6)],fun s hd hs _ => l181 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 408 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,2),(false,14)],fun s hd hs _ => l182 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,10),(false,14)],fun s hd hs _ => l183 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 411 then (if k < 410 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,13),(false,2),(false,6)],fun s hd hs _ => l184 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,13),(false,2),(false,10)],fun s hd hs _ => l185 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 412 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,13),(false,2),(false,14)],fun s hd hs _ => l186 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,13),(false,10),(false,14)],fun s hd hs _ => l187 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 416 then (if k < 414 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,13),(false,2),(false,10)],fun s hd hs _ => l188 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 415 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,13),(false,2),(false,14)],fun s hd hs _ => l189 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,13),(false,10),(false,14)],fun s hd hs _ => l190 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 418 then (if k < 417 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,11),(false,15)],fun s hd hs _ => l191 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,9),(false,7),(false,15)],fun s hd hs _ => l192 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 419 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,13),(false,7),(false,11)],fun s hd hs _ => l193 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,3),(false,7)],fun s hd hs _ => l194 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt420x435 (k : Nat) : Nat → Guaranteed := (if k < 427 then (if k < 423 then (if k < 421 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,3),(false,11)],fun s hd hs _ => l195 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 422 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,7),(false,15)],fun s hd hs _ => l196 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,11),(false,15)],fun s hd hs _ => l197 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 425 then (if k < 424 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,13),(false,3),(false,7)],fun s hd hs _ => l198 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,13),(false,3),(false,11)],fun s hd hs _ => l199 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 426 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,13),(false,3),(false,15)],fun s hd hs _ => l200 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,13),(false,7),(false,11)],fun s hd hs _ => l201 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 431 then (if k < 429 then (if k < 428 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,13),(false,11),(false,15)],fun s hd hs _ => l202 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,13),(false,3),(false,11)],fun s hd hs _ => l203 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 430 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,13),(false,3),(false,15)],fun s hd hs _ => l204 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,13),(false,7),(false,11)],fun s hd hs _ => l205 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 433 then (if k < 432 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,13),(false,11),(false,15)],fun s hd hs _ => l206 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,6),(false,7),(false,15)],fun s hd hs _ => l207 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 434 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,6),(false,11),(false,15)],fun s hd hs _ => l208 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,10),(false,7),(false,11)],fun s hd hs _ => l209 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt406x435 (k : Nat) : Nat → Guaranteed := (if k < 420 then (kindAt406x420 k) else (kindAt420x435 k))
private def kindAt435x449 (k : Nat) : Nat → Guaranteed := (if k < 442 then (if k < 438 then (if k < 436 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,10),(false,7),(false,15)],fun s hd hs _ => l210 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 437 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,10),(false,11),(false,15)],fun s hd hs _ => l211 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,14),(false,3),(false,7)],fun s hd hs _ => l212 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 440 then (if k < 439 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,14),(false,7),(false,11)],fun s hd hs _ => l213 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,14),(false,7),(false,15)],fun s hd hs _ => l214 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 441 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,14),(false,11),(false,15)],fun s hd hs _ => l215 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,10),(false,3),(false,11)],fun s hd hs _ => l216 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 445 then (if k < 443 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,10),(false,3),(false,15)],fun s hd hs _ => l217 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 444 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,14),(false,3),(false,7)],fun s hd hs _ => l218 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,14),(false,3),(false,11)],fun s hd hs _ => l219 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 447 then (if k < 446 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,14),(false,7),(false,11)],fun s hd hs _ => l220 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,14),(false,7),(false,15)],fun s hd hs _ => l221 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 448 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,0),(true,5),(true,10),(true,15)],fun s hd hs _ => l222 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,10)],fun s hd hs _ => l223 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt449x464 (k : Nat) : Nat → Guaranteed := (if k < 456 then (if k < 452 then (if k < 450 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,15)],fun s hd hs _ => l224 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 451 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,15)],fun s hd hs _ => l225 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,15)],fun s hd hs _ => l226 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 454 then (if k < 453 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,1),(true,4),(true,11),(true,14)],fun s hd hs _ => l227 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,11)],fun s hd hs _ => l228 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 455 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,14)],fun s hd hs _ => l229 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,14)],fun s hd hs _ => l230 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 460 then (if k < 458 then (if k < 457 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,11),(false,14)],fun s hd hs _ => l231 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,2),(true,7),(true,8),(true,13)],fun s hd hs _ => l232 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 459 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,7),(false,8)],fun s hd hs _ => l233 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,7),(false,13)],fun s hd hs _ => l234 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 462 then (if k < 461 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,8),(false,13)],fun s hd hs _ => l235 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,8),(false,13)],fun s hd hs _ => l236 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 463 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(true,3),(true,6),(true,9),(true,12)],fun s hd hs _ => l237 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,3),(false,6),(false,9)],fun s hd hs _ => l238 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt435x464 (k : Nat) : Nat → Guaranteed := (if k < 449 then (kindAt435x449 k) else (kindAt449x464 k))
private def kindAt406x464 (k : Nat) : Nat → Guaranteed := (if k < 435 then (kindAt406x435 k) else (kindAt435x464 k))
private def kindAt348x464 (k : Nat) : Nat → Guaranteed := (if k < 406 then (kindAt348x406 k) else (kindAt406x464 k))
private def kindAt232x464 (k : Nat) : Nat → Guaranteed := (if k < 348 then (kindAt232x348 k) else (kindAt348x464 k))
private def kindAt0x464 (k : Nat) : Nat → Guaranteed := (if k < 232 then (kindAt0x232 k) else (kindAt232x464 k))
private def kindAt464x478 (k : Nat) : Nat → Guaranteed := (if k < 471 then (if k < 467 then (if k < 465 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,3),(false,6),(false,12)],fun s hd hs _ => l239 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 466 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,3),(false,9),(false,12)],fun s hd hs _ => l240 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,9),(false,12)],fun s hd hs _ => l241 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 469 then (if k < 468 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,4),(false,11)],fun s hd hs _ => l242 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,11),(false,14)],fun s hd hs _ => l243 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 470 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,4),(false,11)],fun s hd hs _ => l244 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,4),(false,14)],fun s hd hs _ => l245 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 474 then (if k < 472 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,11),(false,14)],fun s hd hs _ => l246 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 473 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,4),(false,11)],fun s hd hs _ => l247 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,11),(false,14)],fun s hd hs _ => l248 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 476 then (if k < 475 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,1),(false,11)],fun s hd hs _ => l249 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,4),(false,14)],fun s hd hs _ => l250 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 477 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,11),(false,14)],fun s hd hs _ => l251 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,1),(false,4)],fun s hd hs _ => l252 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt478x493 (k : Nat) : Nat → Guaranteed := (if k < 485 then (if k < 481 then (if k < 479 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,4),(false,11)],fun s hd hs _ => l253 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 480 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,4),(false,14)],fun s hd hs _ => l254 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,11),(false,14)],fun s hd hs _ => l255 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 483 then (if k < 482 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,1),(false,4)],fun s hd hs _ => l256 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,7),(false,13)],fun s hd hs _ => l257 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 484 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,7),(false,13)],fun s hd hs _ => l258 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,2),(false,7)],fun s hd hs _ => l259 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 489 then (if k < 487 then (if k < 486 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,7),(false,13)],fun s hd hs _ => l260 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,8),(false,13)],fun s hd hs _ => l261 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 488 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,2),(false,8)],fun s hd hs _ => l262 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,2),(false,13)],fun s hd hs _ => l263 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 491 then (if k < 490 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,2),(false,8)],fun s hd hs _ => l264 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,2),(false,13)],fun s hd hs _ => l265 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 492 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,7),(false,13)],fun s hd hs _ => l266 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,3),(false,12)],fun s hd hs _ => l267 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt464x493 (k : Nat) : Nat → Guaranteed := (if k < 478 then (kindAt464x478 k) else (kindAt478x493 k))
private def kindAt493x507 (k : Nat) : Nat → Guaranteed := (if k < 500 then (if k < 496 then (if k < 494 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,9),(false,12)],fun s hd hs _ => l268 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 495 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,6),(false,9)],fun s hd hs _ => l269 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,6),(false,9)],fun s hd hs _ => l270 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 498 then (if k < 497 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,6),(false,12)],fun s hd hs _ => l271 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,9),(false,12)],fun s hd hs _ => l272 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 499 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,3),(false,6)],fun s hd hs _ => l273 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,3),(false,9)],fun s hd hs _ => l274 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 503 then (if k < 501 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,3),(false,12)],fun s hd hs _ => l275 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 502 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,6),(false,12)],fun s hd hs _ => l276 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,9),(false,12)],fun s hd hs _ => l277 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 505 then (if k < 504 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,3),(false,6)],fun s hd hs _ => l278 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,3),(false,9)],fun s hd hs _ => l279 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 506 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,3),(false,12)],fun s hd hs _ => l280 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,9),(false,12)],fun s hd hs _ => l281 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt507x522 (k : Nat) : Nat → Guaranteed := (if k < 514 then (if k < 510 then (if k < 508 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,3),(false,12)],fun s hd hs _ => l282 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 509 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,2),(false,7)],fun s hd hs _ => l283 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,2),(false,8)],fun s hd hs _ => l284 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 512 then (if k < 511 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,2),(false,7)],fun s hd hs _ => l285 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,14),(false,2),(false,7)],fun s hd hs _ => l286 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 513 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,14),(false,7),(false,8)],fun s hd hs _ => l287 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,11),(false,2),(false,7)],fun s hd hs _ => l288 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 518 then (if k < 516 then (if k < 515 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,11),(false,2),(false,8)],fun s hd hs _ => l289 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,11),(false,2),(false,13)],fun s hd hs _ => l290 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 517 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,11),(false,7),(false,13)],fun s hd hs _ => l291 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,11),(false,8),(false,13)],fun s hd hs _ => l292 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 520 then (if k < 519 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,14),(false,2),(false,8)],fun s hd hs _ => l293 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,11),(false,14),(false,2),(false,8)],fun s hd hs _ => l294 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 521 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,11),(false,14),(false,7),(false,8)],fun s hd hs _ => l295 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,11),(false,14),(false,7),(false,13)],fun s hd hs _ => l296 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt493x522 (k : Nat) : Nat → Guaranteed := (if k < 507 then (kindAt493x507 k) else (kindAt507x522 k))
private def kindAt464x522 (k : Nat) : Nat → Guaranteed := (if k < 493 then (kindAt464x493 k) else (kindAt493x522 k))
private def kindAt522x536 (k : Nat) : Nat → Guaranteed := (if k < 529 then (if k < 525 then (if k < 523 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,6),(false,12)],fun s hd hs _ => l297 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 524 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,6),(false,12)],fun s hd hs _ => l298 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,11),(false,3),(false,6)],fun s hd hs _ => l299 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 527 then (if k < 526 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,11),(false,3),(false,9)],fun s hd hs _ => l300 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,11),(false,9),(false,12)],fun s hd hs _ => l301 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 528 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,14),(false,3),(false,6)],fun s hd hs _ => l302 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,14),(false,3),(false,9)],fun s hd hs _ => l303 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 532 then (if k < 530 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,14),(false,3),(false,12)],fun s hd hs _ => l304 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 531 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,11),(false,14),(false,6),(false,9)],fun s hd hs _ => l305 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,11),(false,14),(false,9),(false,12)],fun s hd hs _ => l306 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 534 then (if k < 533 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,7),(false,3),(false,12)],fun s hd hs _ => l307 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,7),(false,6),(false,12)],fun s hd hs _ => l308 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 535 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,7),(false,9),(false,12)],fun s hd hs _ => l309 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,8),(false,6),(false,9)],fun s hd hs _ => l310 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt536x551 (k : Nat) : Nat → Guaranteed := (if k < 543 then (if k < 539 then (if k < 537 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,8),(false,6),(false,12)],fun s hd hs _ => l311 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 538 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,8),(false,9),(false,12)],fun s hd hs _ => l312 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,13),(false,3),(false,9)],fun s hd hs _ => l313 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 541 then (if k < 540 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,13),(false,6),(false,12)],fun s hd hs _ => l314 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,8),(false,9),(false,12)],fun s hd hs _ => l315 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 542 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,13),(false,3),(false,9)],fun s hd hs _ => l316 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,13),(false,3),(false,12)],fun s hd hs _ => l317 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 547 then (if k < 545 then (if k < 544 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,13),(false,6),(false,9)],fun s hd hs _ => l318 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,13),(false,9),(false,12)],fun s hd hs _ => l319 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 546 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,13),(false,3),(false,6)],fun s hd hs _ => l320 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,3)],fun s hd hs _ => l321 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 549 then (if k < 548 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,4),(false,6)],fun s hd hs _ => l322 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,5),(false,6)],fun s hd hs _ => l323 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 550 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,4),(false,6)],fun s hd hs _ => l324 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,5),(false,6)],fun s hd hs _ => l325 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt522x551 (k : Nat) : Nat → Guaranteed := (if k < 536 then (kindAt522x536 k) else (kindAt536x551 k))
private def kindAt551x565 (k : Nat) : Nat → Guaranteed := (if k < 558 then (if k < 554 then (if k < 552 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,6),(false,7)],fun s hd hs _ => l326 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 553 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,4),(false,7)],fun s hd hs _ => l327 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,5),(false,6)],fun s hd hs _ => l328 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 556 then (if k < 555 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,4),(false,6)],fun s hd hs _ => l329 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,5),(false,7)],fun s hd hs _ => l330 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 557 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,9),(false,11)],fun s hd hs _ => l331 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,10),(false,11)],fun s hd hs _ => l332 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 561 then (if k < 559 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,8),(false,9)],fun s hd hs _ => l333 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 560 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,10),(false,11)],fun s hd hs _ => l334 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,9),(false,10)],fun s hd hs _ => l335 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 563 then (if k < 562 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,9),(false,11)],fun s hd hs _ => l336 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,10),(false,11)],fun s hd hs _ => l337 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 564 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,9),(false,10)],fun s hd hs _ => l338 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,10),(false,11)],fun s hd hs _ => l339 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt565x580 (k : Nat) : Nat → Guaranteed := (if k < 572 then (if k < 568 then (if k < 566 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,12),(false,14)],fun s hd hs _ => l340 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 567 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,12),(false,14)],fun s hd hs _ => l341 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,12),(false,13)],fun s hd hs _ => l342 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 570 then (if k < 569 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,13),(false,15)],fun s hd hs _ => l343 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,14),(false,15)],fun s hd hs _ => l344 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 571 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,12),(false,13)],fun s hd hs _ => l345 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,12),(false,14)],fun s hd hs _ => l346 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 576 then (if k < 574 then (if k < 573 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,13),(false,14)],fun s hd hs _ => l347 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,14),(false,15)],fun s hd hs _ => l348 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 575 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,12),(false,13)],fun s hd hs _ => l349 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,12),(false,14)],fun s hd hs _ => l350 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 578 then (if k < 577 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,13),(false,14)],fun s hd hs _ => l351 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,3),(false,13),(false,15)],fun s hd hs _ => l352 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 579 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,7),(false,9),(false,11)],fun s hd hs _ => l353 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,7),(false,10),(false,11)],fun s hd hs _ => l354 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt551x580 (k : Nat) : Nat → Guaranteed := (if k < 565 then (kindAt551x565 k) else (kindAt565x580 k))
private def kindAt522x580 (k : Nat) : Nat → Guaranteed := (if k < 551 then (kindAt522x551 k) else (kindAt551x580 k))
private def kindAt464x580 (k : Nat) : Nat → Guaranteed := (if k < 522 then (kindAt464x522 k) else (kindAt522x580 k))
private def kindAt580x594 (k : Nat) : Nat → Guaranteed := (if k < 587 then (if k < 583 then (if k < 581 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,7),(false,8),(false,11)],fun s hd hs _ => l355 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 582 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,7),(false,9),(false,11)],fun s hd hs _ => l356 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,7),(false,10),(false,11)],fun s hd hs _ => l357 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 585 then (if k < 584 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,12),(false,13)],fun s hd hs _ => l358 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,12),(false,15)],fun s hd hs _ => l359 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 586 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,6),(false,12),(false,13)],fun s hd hs _ => l360 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,6),(false,13),(false,14)],fun s hd hs _ => l361 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 590 then (if k < 588 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,7),(false,12),(false,14)],fun s hd hs _ => l362 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 589 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,6),(false,12),(false,13)],fun s hd hs _ => l363 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,6),(false,12),(false,14)],fun s hd hs _ => l364 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 592 then (if k < 591 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,6),(false,14),(false,15)],fun s hd hs _ => l365 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,7),(false,12),(false,13)],fun s hd hs _ => l366 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 593 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,7),(false,13),(false,14)],fun s hd hs _ => l367 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,7),(false,12),(false,14)],fun s hd hs _ => l368 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt594x609 (k : Nat) : Nat → Guaranteed := (if k < 601 then (if k < 597 then (if k < 595 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,7),(false,13),(false,15)],fun s hd hs _ => l369 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 596 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,9),(false,12),(false,14)],fun s hd hs _ => l370 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,9),(false,12),(false,15)],fun s hd hs _ => l371 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 599 then (if k < 598 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,10),(false,12),(false,14)],fun s hd hs _ => l372 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,10),(false,13),(false,14)],fun s hd hs _ => l373 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 600 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,11),(false,12),(false,14)],fun s hd hs _ => l374 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,11),(false,12),(false,15)],fun s hd hs _ => l375 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 605 then (if k < 603 then (if k < 602 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,11),(false,13),(false,14)],fun s hd hs _ => l376 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,10),(false,12),(false,13)],fun s hd hs _ => l377 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 604 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,10),(false,14),(false,15)],fun s hd hs _ => l378 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,11),(false,12),(false,14)],fun s hd hs _ => l379 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 607 then (if k < 606 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,11),(false,12),(false,15)],fun s hd hs _ => l380 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,11),(false,13),(false,15)],fun s hd hs _ => l381 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 608 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,11),(false,12),(false,15)],fun s hd hs _ => l382 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,1),(false,13)],fun s hd hs _ => l383 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt580x609 (k : Nat) : Nat → Guaranteed := (if k < 594 then (kindAt580x594 k) else (kindAt594x609 k))
private def kindAt609x623 (k : Nat) : Nat → Guaranteed := (if k < 616 then (if k < 612 then (if k < 610 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,5),(false,13)],fun s hd hs _ => l384 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 611 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,1),(false,5)],fun s hd hs _ => l385 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,9),(false,13)],fun s hd hs _ => l386 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 614 then (if k < 613 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,9),(false,13)],fun s hd hs _ => l387 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,1),(false,5)],fun s hd hs _ => l388 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 615 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,1),(false,9)],fun s hd hs _ => l389 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,9),(false,13)],fun s hd hs _ => l390 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 619 then (if k < 617 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,5),(false,9)],fun s hd hs _ => l391 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 618 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,6),(false,10)],fun s hd hs _ => l392 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,6),(false,14)],fun s hd hs _ => l393 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 621 then (if k < 620 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,10),(false,14)],fun s hd hs _ => l394 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,2),(false,10)],fun s hd hs _ => l395 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 622 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,6),(false,14)],fun s hd hs _ => l396 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,2),(false,6)],fun s hd hs _ => l397 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt623x638 (k : Nat) : Nat → Guaranteed := (if k < 630 then (if k < 626 then (if k < 624 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,6),(false,10)],fun s hd hs _ => l398 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 625 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,10),(false,14)],fun s hd hs _ => l399 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,2),(false,6)],fun s hd hs _ => l400 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 628 then (if k < 627 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,2),(false,14)],fun s hd hs _ => l401 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,3),(false,15)],fun s hd hs _ => l402 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 629 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,3),(false,7)],fun s hd hs _ => l403 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,11),(false,15)],fun s hd hs _ => l404 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 634 then (if k < 632 then (if k < 631 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,3),(false,7)],fun s hd hs _ => l405 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,3),(false,11)],fun s hd hs _ => l406 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 633 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,2),(false,10)],fun s hd hs _ => l407 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,9),(false,2),(false,6)],fun s hd hs _ => l408 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 636 then (if k < 635 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,9),(false,2),(false,10)],fun s hd hs _ => l409 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,9),(false,2),(false,14)],fun s hd hs _ => l410 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 637 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,9),(false,10),(false,14)],fun s hd hs _ => l411 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,2),(false,10)],fun s hd hs _ => l412 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt609x638 (k : Nat) : Nat → Guaranteed := (if k < 623 then (kindAt609x623 k) else (kindAt623x638 k))
private def kindAt580x638 (k : Nat) : Nat → Guaranteed := (if k < 609 then (kindAt580x609 k) else (kindAt609x638 k))
private def kindAt638x652 (k : Nat) : Nat → Guaranteed := (if k < 645 then (if k < 641 then (if k < 639 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,13),(false,6),(false,10)],fun s hd hs _ => l413 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 640 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,13),(false,2),(false,6)],fun s hd hs _ => l414 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,13),(false,6),(false,14)],fun s hd hs _ => l415 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 643 then (if k < 642 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,3),(false,11)],fun s hd hs _ => l416 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,7),(false,11)],fun s hd hs _ => l417 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 644 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,7),(false,15)],fun s hd hs _ => l418 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,9),(false,3),(false,15)],fun s hd hs _ => l419 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 648 then (if k < 646 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,9),(false,11),(false,15)],fun s hd hs _ => l420 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 647 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,13),(false,3),(false,7)],fun s hd hs _ => l421 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,13),(false,3),(false,11)],fun s hd hs _ => l422 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 650 then (if k < 649 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,13),(false,3),(false,15)],fun s hd hs _ => l423 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,3),(false,15)],fun s hd hs _ => l424 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 651 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,7),(false,11)],fun s hd hs _ => l425 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,13),(false,3),(false,7)],fun s hd hs _ => l426 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt652x667 (k : Nat) : Nat → Guaranteed := (if k < 659 then (if k < 655 then (if k < 653 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,13),(false,7),(false,15)],fun s hd hs _ => l427 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 654 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,6),(false,3),(false,11)],fun s hd hs _ => l428 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,6),(false,3),(false,15)],fun s hd hs _ => l429 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 657 then (if k < 656 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,10),(false,3),(false,7)],fun s hd hs _ => l430 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,10),(false,3),(false,11)],fun s hd hs _ => l431 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 658 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,14),(false,3),(false,11)],fun s hd hs _ => l432 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,10),(false,3),(false,7)],fun s hd hs _ => l433 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 663 then (if k < 661 then (if k < 660 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,10),(false,7),(false,15)],fun s hd hs _ => l434 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,10),(false,11),(false,15)],fun s hd hs _ => l435 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 662 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,14),(false,3),(false,7)],fun s hd hs _ => l436 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,14),(false,3),(false,11)],fun s hd hs _ => l437 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 665 then (if k < 664 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,14),(false,3),(false,15)],fun s hd hs _ => l438 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,14),(false,7),(false,11)],fun s hd hs _ => l439 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 666 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,14),(false,7),(false,15)],fun s hd hs _ => l440 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,14),(false,11),(false,15)],fun s hd hs _ => l441 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt638x667 (k : Nat) : Nat → Guaranteed := (if k < 652 then (kindAt638x652 k) else (kindAt652x667 k))
private def kindAt667x681 (k : Nat) : Nat → Guaranteed := (if k < 674 then (if k < 670 then (if k < 668 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,14),(false,3),(false,15)],fun s hd hs _ => l442 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 669 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,1),(false,14)],fun s hd hs _ => l443 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,1),(false,14)],fun s hd hs _ => l444 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 672 then (if k < 671 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,1),(false,14)],fun s hd hs _ => l445 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,4),(false,11)],fun s hd hs _ => l446 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 673 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,4),(false,14)],fun s hd hs _ => l447 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,2),(false,7)],fun s hd hs _ => l448 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 677 then (if k < 675 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,7),(false,8)],fun s hd hs _ => l449 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 676 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,2),(false,7)],fun s hd hs _ => l450 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,7),(false,8)],fun s hd hs _ => l451 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 679 then (if k < 678 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,2),(false,8)],fun s hd hs _ => l452 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,2),(false,13)],fun s hd hs _ => l453 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 680 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,7),(false,8)],fun s hd hs _ => l454 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,2),(false,7)],fun s hd hs _ => l455 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt681x696 (k : Nat) : Nat → Guaranteed := (if k < 688 then (if k < 684 then (if k < 682 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,8),(false,13)],fun s hd hs _ => l456 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 683 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,2),(false,7)],fun s hd hs _ => l457 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,8),(false,13)],fun s hd hs _ => l458 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 686 then (if k < 685 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,6),(false,9)],fun s hd hs _ => l459 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,3),(false,12)],fun s hd hs _ => l460 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 687 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,9),(false,12)],fun s hd hs _ => l461 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,3),(false,6)],fun s hd hs _ => l462 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 692 then (if k < 690 then (if k < 689 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,6),(false,9)],fun s hd hs _ => l463 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,3),(false,6)],fun s hd hs _ => l464 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 691 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,3),(false,9)],fun s hd hs _ => l465 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,6),(false,9)],fun s hd hs _ => l466 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 694 then (if k < 693 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,6),(false,12)],fun s hd hs _ => l467 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,9),(false,12)],fun s hd hs _ => l468 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 695 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,7),(false,13)],fun s hd hs _ => l469 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,2),(false,8)],fun s hd hs _ => l470 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt667x696 (k : Nat) : Nat → Guaranteed := (if k < 681 then (kindAt667x681 k) else (kindAt681x696 k))
private def kindAt638x696 (k : Nat) : Nat → Guaranteed := (if k < 667 then (kindAt638x667 k) else (kindAt667x696 k))
private def kindAt580x696 (k : Nat) : Nat → Guaranteed := (if k < 638 then (kindAt580x638 k) else (kindAt638x696 k))
private def kindAt464x696 (k : Nat) : Nat → Guaranteed := (if k < 580 then (kindAt464x580 k) else (kindAt580x696 k))
private def kindAt696x710 (k : Nat) : Nat → Guaranteed := (if k < 703 then (if k < 699 then (if k < 697 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,2),(false,13)],fun s hd hs _ => l471 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 698 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,14),(false,2),(false,13)],fun s hd hs _ => l472 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,14),(false,8),(false,13)],fun s hd hs _ => l473 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 701 then (if k < 700 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,3),(false,9)],fun s hd hs _ => l474 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,3),(false,12)],fun s hd hs _ => l475 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 702 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,6),(false,9)],fun s hd hs _ => l476 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,3),(false,12)],fun s hd hs _ => l477 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 706 then (if k < 704 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,6),(false,9)],fun s hd hs _ => l478 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 705 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,9),(false,12)],fun s hd hs _ => l479 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,14),(false,3),(false,6)],fun s hd hs _ => l480 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 708 then (if k < 707 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,14),(false,3),(false,9)],fun s hd hs _ => l481 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,14),(false,6),(false,9)],fun s hd hs _ => l482 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 709 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,14),(false,6),(false,12)],fun s hd hs _ => l483 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,14),(false,9),(false,12)],fun s hd hs _ => l484 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt710x725 (k : Nat) : Nat → Guaranteed := (if k < 717 then (if k < 713 then (if k < 711 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,11),(false,3),(false,12)],fun s hd hs _ => l485 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 712 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,11),(false,6),(false,9)],fun s hd hs _ => l486 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,11),(false,6),(false,12)],fun s hd hs _ => l487 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 715 then (if k < 714 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,14),(false,6),(false,9)],fun s hd hs _ => l488 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,11),(false,14),(false,3),(false,6)],fun s hd hs _ => l489 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 716 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,11),(false,14),(false,3),(false,9)],fun s hd hs _ => l490 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,11),(false,14),(false,3),(false,12)],fun s hd hs _ => l491 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 721 then (if k < 719 then (if k < 718 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,11),(false,14),(false,6),(false,12)],fun s hd hs _ => l492 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,7),(false,3),(false,9)],fun s hd hs _ => l493 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 720 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,7),(false,6),(false,9)],fun s hd hs _ => l494 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,8),(false,3),(false,6)],fun s hd hs _ => l495 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 723 then (if k < 722 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,8),(false,3),(false,9)],fun s hd hs _ => l496 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,13),(false,3),(false,6)],fun s hd hs _ => l497 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 724 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,13),(false,3),(false,12)],fun s hd hs _ => l498 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,13),(false,9),(false,12)],fun s hd hs _ => l499 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt696x725 (k : Nat) : Nat → Guaranteed := (if k < 710 then (kindAt696x710 k) else (kindAt710x725 k))
private def kindAt725x739 (k : Nat) : Nat → Guaranteed := (if k < 732 then (if k < 728 then (if k < 726 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,8),(false,3),(false,6)],fun s hd hs _ => l500 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 727 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,8),(false,3),(false,9)],fun s hd hs _ => l501 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,8),(false,6),(false,9)],fun s hd hs _ => l502 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 730 then (if k < 729 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,13),(false,3),(false,6)],fun s hd hs _ => l503 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,13),(false,6),(false,12)],fun s hd hs _ => l504 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 731 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,13),(false,3),(false,9)],fun s hd hs _ => l505 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,13),(false,3),(false,12)],fun s hd hs _ => l506 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 735 then (if k < 733 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,13),(false,6),(false,12)],fun s hd hs _ => l507 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 734 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,4),(false,7)],fun s hd hs _ => l508 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,5),(false,6)],fun s hd hs _ => l509 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 737 then (if k < 736 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,4),(false,6)],fun s hd hs _ => l510 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,5),(false,6)],fun s hd hs _ => l511 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 738 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,9),(false,10)],fun s hd hs _ => l512 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,9),(false,11)],fun s hd hs _ => l513 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt739x754 (k : Nat) : Nat → Guaranteed := (if k < 746 then (if k < 742 then (if k < 740 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,10),(false,11)],fun s hd hs _ => l514 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 741 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,8),(false,11)],fun s hd hs _ => l515 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,13),(false,14)],fun s hd hs _ => l516 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 744 then (if k < 743 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,12),(false,13)],fun s hd hs _ => l517 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,12),(false,13)],fun s hd hs _ => l518 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 745 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,13),(false,14)],fun s hd hs _ => l519 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,14),(false,15)],fun s hd hs _ => l520 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 750 then (if k < 748 then (if k < 747 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,8),(false,9)],fun s hd hs _ => l521 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,6),(false,9),(false,11)],fun s hd hs _ => l522 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 749 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,6),(false,10),(false,11)],fun s hd hs _ => l523 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,7),(false,9),(false,10)],fun s hd hs _ => l524 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 752 then (if k < 751 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,7),(false,9),(false,10)],fun s hd hs _ => l525 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,6),(false,12),(false,15)],fun s hd hs _ => l526 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 753 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,7),(false,12),(false,13)],fun s hd hs _ => l527 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,10),(false,12),(false,13)],fun s hd hs _ => l528 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt725x754 (k : Nat) : Nat → Guaranteed := (if k < 739 then (kindAt725x739 k) else (kindAt739x754 k))
private def kindAt696x754 (k : Nat) : Nat → Guaranteed := (if k < 725 then (kindAt696x725 k) else (kindAt725x754 k))
private def kindAt754x768 (k : Nat) : Nat → Guaranteed := (if k < 761 then (if k < 757 then (if k < 755 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,5),(false,13)],fun s hd hs _ => l529 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 756 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,1),(false,5)],fun s hd hs _ => l530 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,5),(false,9)],fun s hd hs _ => l531 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 759 then (if k < 758 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,5),(false,13)],fun s hd hs _ => l532 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,5),(false,13)],fun s hd hs _ => l533 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 760 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,2),(false,6)],fun s hd hs _ => l534 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,10),(false,14)],fun s hd hs _ => l535 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 764 then (if k < 762 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,2),(false,6)],fun s hd hs _ => l536 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 763 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,10),(false,14)],fun s hd hs _ => l537 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,2),(false,10)],fun s hd hs _ => l538 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 766 then (if k < 765 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,2),(false,14)],fun s hd hs _ => l539 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,7),(false,15)],fun s hd hs _ => l540 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 767 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,3),(false,11)],fun s hd hs _ => l541 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,3),(false,11)],fun s hd hs _ => l542 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt768x783 (k : Nat) : Nat → Guaranteed := (if k < 775 then (if k < 771 then (if k < 769 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,7),(false,15)],fun s hd hs _ => l543 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 770 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,13),(false,6),(false,14)],fun s hd hs _ => l544 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,6),(false,10)],fun s hd hs _ => l545 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 773 then (if k < 772 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,9),(false,6),(false,14)],fun s hd hs _ => l546 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,13),(false,6),(false,10)],fun s hd hs _ => l547 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 774 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,3),(false,7)],fun s hd hs _ => l548 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,3),(false,15)],fun s hd hs _ => l549 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 779 then (if k < 777 then (if k < 776 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,9),(false,3),(false,7)],fun s hd hs _ => l550 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,13),(false,7),(false,15)],fun s hd hs _ => l551 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 778 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,6),(false,7),(false,11)],fun s hd hs _ => l552 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,10),(false,7),(false,11)],fun s hd hs _ => l553 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 781 then (if k < 780 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,1),(false,14)],fun s hd hs _ => l554 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,4),(false,14)],fun s hd hs _ => l555 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 782 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,4),(false,14)],fun s hd hs _ => l556 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,1),(false,11)],fun s hd hs _ => l557 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt754x783 (k : Nat) : Nat → Guaranteed := (if k < 768 then (kindAt754x768 k) else (kindAt768x783 k))
private def kindAt783x797 (k : Nat) : Nat → Guaranteed := (if k < 790 then (if k < 786 then (if k < 784 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,1),(false,11)],fun s hd hs _ => l558 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 785 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,2),(false,13)],fun s hd hs _ => l559 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,2),(false,7)],fun s hd hs _ => l560 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 788 then (if k < 787 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,7),(false,8)],fun s hd hs _ => l561 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,7),(false,13)],fun s hd hs _ => l562 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 789 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,6),(false,12)],fun s hd hs _ => l563 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,3),(false,6)],fun s hd hs _ => l564 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 793 then (if k < 791 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,3),(false,9)],fun s hd hs _ => l565 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 792 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,15),(false,6),(false,12)],fun s hd hs _ => l566 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,2),(false,13)],fun s hd hs _ => l567 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 795 then (if k < 794 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,14),(false,8),(false,13)],fun s hd hs _ => l568 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,14),(false,2),(false,7)],fun s hd hs _ => l569 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 796 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,11),(false,14),(false,8),(false,13)],fun s hd hs _ => l570 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,9),(false,12)],fun s hd hs _ => l571 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt797x812 (k : Nat) : Nat → Guaranteed := (if k < 804 then (if k < 800 then (if k < 798 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,14),(false,9),(false,12)],fun s hd hs _ => l572 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 799 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,13),(false,6),(false,9)],fun s hd hs _ => l573 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,8),(false,6),(false,12)],fun s hd hs _ => l574 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 802 then (if k < 801 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,4),(false,7)],fun s hd hs _ => l575 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,4),(false,5)],fun s hd hs _ => l576 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 803 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,6),(false,9),(false,10)],fun s hd hs _ => l577 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,5),(false,14),(false,15)],fun s hd hs _ => l578 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 808 then (if k < 806 then (if k < 805 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,2),(false,10)],fun s hd hs _ => l579 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,2),(false,14)],fun s hd hs _ => l580 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 807 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,8),(false,6),(false,14)],fun s hd hs _ => l581 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,6),(false,10)],fun s hd hs _ => l582 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 810 then (if k < 809 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,13),(false,2),(false,10)],fun s hd hs _ => l583 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,9),(false,7),(false,11)],fun s hd hs _ => l584 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 811 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,1),(false,11)],fun s hd hs _ => l585 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,1),(false,11)],fun s hd hs _ => l586 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt783x812 (k : Nat) : Nat → Guaranteed := (if k < 797 then (kindAt783x797 k) else (kindAt797x812 k))
private def kindAt754x812 (k : Nat) : Nat → Guaranteed := (if k < 783 then (kindAt754x783 k) else (kindAt783x812 k))
private def kindAt696x812 (k : Nat) : Nat → Guaranteed := (if k < 754 then (kindAt696x754 k) else (kindAt754x812 k))
private def kindAt812x826 (k : Nat) : Nat → Guaranteed := (if k < 819 then (if k < 815 then (if k < 813 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,1),(false,4)],fun s hd hs _ => l587 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 814 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,14),(false,7),(false,13)],fun s hd hs _ => l588 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,3),(false,6)],fun s hd hs _ => l589 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 817 then (if k < 816 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,14),(false,3),(false,12)],fun s hd hs _ => l590 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,5),(false,7)],fun s hd hs _ => l591 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 818 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,4),(false,6)],fun s hd hs _ => l592 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,5),(false,7)],fun s hd hs _ => l593 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 822 then (if k < 820 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,6),(false,7)],fun s hd hs _ => l594 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 821 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,6),(false,7)],fun s hd hs _ => l595 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,8),(false,9)],fun s hd hs _ => l596 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 824 then (if k < 823 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,8),(false,10)],fun s hd hs _ => l597 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,8),(false,11)],fun s hd hs _ => l598 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 825 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,8),(false,9)],fun s hd hs _ => l599 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,12),(false,13)],fun s hd hs _ => l600 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt826x841 (k : Nat) : Nat → Guaranteed := (if k < 833 then (if k < 829 then (if k < 827 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,12),(false,14)],fun s hd hs _ => l601 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 828 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,12),(false,15)],fun s hd hs _ => l602 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,14),(false,15)],fun s hd hs _ => l603 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 831 then (if k < 830 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,13),(false,15)],fun s hd hs _ => l604 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,6),(false,8),(false,9)],fun s hd hs _ => l605 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 832 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,7),(false,14),(false,15)],fun s hd hs _ => l606 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,10),(false,12),(false,15)],fun s hd hs _ => l607 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 837 then (if k < 835 then (if k < 834 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,1),(false,9)],fun s hd hs _ => l608 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,1),(false,9)],fun s hd hs _ => l609 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 836 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,2),(false,6)],fun s hd hs _ => l610 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,3),(false,11)],fun s hd hs _ => l611 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 839 then (if k < 838 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,11),(false,15)],fun s hd hs _ => l612 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,3),(false,7)],fun s hd hs _ => l613 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 840 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,3),(false,15)],fun s hd hs _ => l614 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,11),(false,15)],fun s hd hs _ => l615 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt812x841 (k : Nat) : Nat → Guaranteed := (if k < 826 then (kindAt812x826 k) else (kindAt826x841 k))
private def kindAt841x855 (k : Nat) : Nat → Guaranteed := (if k < 848 then (if k < 844 then (if k < 842 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,7),(false,15)],fun s hd hs _ => l616 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 843 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,13),(false,10),(false,14)],fun s hd hs _ => l617 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,10),(false,3),(false,15)],fun s hd hs _ => l618 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 846 then (if k < 845 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,14),(false,3),(false,15)],fun s hd hs _ => l619 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,1),(false,14)],fun s hd hs _ => l620 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 847 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,4),(false,11)],fun s hd hs _ => l621 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,2),(false,8)],fun s hd hs _ => l622 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 851 then (if k < 849 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,3),(false,9)],fun s hd hs _ => l623 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 850 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,3),(false,9)],fun s hd hs _ => l624 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,6),(false,12)],fun s hd hs _ => l625 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 853 then (if k < 852 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,14),(false,7),(false,8)],fun s hd hs _ => l626 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,14),(false,7),(false,13)],fun s hd hs _ => l627 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 854 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,11),(false,14),(false,2),(false,13)],fun s hd hs _ => l628 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,8),(false,10)],fun s hd hs _ => l629 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt855x870 (k : Nat) : Nat → Guaranteed := (if k < 862 then (if k < 858 then (if k < 856 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,8),(false,11)],fun s hd hs _ => l630 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 857 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,8),(false,9)],fun s hd hs _ => l631 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,10),(false,13),(false,15)],fun s hd hs _ => l632 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 860 then (if k < 859 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,10),(false,14),(false,15)],fun s hd hs _ => l633 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,9),(false,10),(false,12),(false,15)],fun s hd hs _ => l634 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 861 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,1),(false,13)],fun s hd hs _ => l635 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,2),(false,14)],fun s hd hs _ => l636 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 866 then (if k < 864 then (if k < 863 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,3),(false,7)],fun s hd hs _ => l637 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,12),(false,3),(false,15)],fun s hd hs _ => l638 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 865 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,9),(false,6),(false,14)],fun s hd hs _ => l639 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,13),(false,11),(false,15)],fun s hd hs _ => l640 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 868 then (if k < 867 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,8),(false,13)],fun s hd hs _ => l641 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,8),(false,13)],fun s hd hs _ => l642 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 869 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,15),(false,7),(false,8)],fun s hd hs _ => l643 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,5),(false,3),(false,6)],fun s hd hs _ => l644 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt841x870 (k : Nat) : Nat → Guaranteed := (if k < 855 then (kindAt841x855 k) else (kindAt855x870 k))
private def kindAt812x870 (k : Nat) : Nat → Guaranteed := (if k < 841 then (kindAt812x841 k) else (kindAt841x870 k))
private def kindAt870x884 (k : Nat) : Nat → Guaranteed := (if k < 877 then (if k < 873 then (if k < 871 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,7),(false,8)],fun s hd hs _ => l645 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 872 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,7),(false,8)],fun s hd hs _ => l646 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,8),(false,13)],fun s hd hs _ => l647 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 875 then (if k < 874 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,13),(false,15)],fun s hd hs _ => l648 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,1),(false,14),(false,15)],fun s hd hs _ => l649 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 876 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,12),(false,15)],fun s hd hs _ => l650 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,3),(false,12),(false,15)],fun s hd hs _ => l651 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 880 then (if k < 878 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,7),(false,15)],fun s hd hs _ => l652 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 879 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,11),(false,15)],fun s hd hs _ => l653 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,7),(false,15)],fun s hd hs _ => l654 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 882 then (if k < 881 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,11),(false,15)],fun s hd hs _ => l655 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,2),(false,8)],fun s hd hs _ => l656 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 883 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,4),(false,8),(false,13)],fun s hd hs _ => l657 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,14),(false,2),(false,8)],fun s hd hs _ => l658 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt884x899 (k : Nat) : Nat → Guaranteed := (if k < 891 then (if k < 887 then (if k < 885 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,4),(false,5)],fun s hd hs _ => l659 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 886 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,2),(false,13),(false,15)],fun s hd hs _ => l660 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,1),(false,13)],fun s hd hs _ => l661 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 889 then (if k < 888 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,13),(false,6),(false,14)],fun s hd hs _ => l662 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,10),(false,1),(false,4)],fun s hd hs _ => l663 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 890 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,2),(false,13)],fun s hd hs _ => l664 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,7),(false,13)],fun s hd hs _ => l665 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 895 then (if k < 893 then (if k < 892 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,7),(false,13)],fun s hd hs _ => l666 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,11),(false,14),(false,2),(false,7)],fun s hd hs _ => l667 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 894 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,2),(false,8),(false,3),(false,12)],fun s hd hs _ => l668 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,6),(false,7)],fun s hd hs _ => l669 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 897 then (if k < 896 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,12),(false,6),(false,10)],fun s hd hs _ => l670 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,3),(false,12),(false,15)],fun s hd hs _ => l671 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 898 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,9),(false,6),(false,10)],fun s hd hs _ => l672 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,2),(false,8),(false,10)],fun s hd hs _ => l673 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt870x899 (k : Nat) : Nat → Guaranteed := (if k < 884 then (kindAt870x884 k) else (kindAt884x899 k))
private def kindAt899x913 (k : Nat) : Nat → Guaranteed := (if k < 906 then (if k < 902 then (if k < 900 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,8),(false,3),(false,11)],fun s hd hs _ => l674 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 901 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,13),(false,6),(false,9)],fun s hd hs _ => l675 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,6),(false,8),(false,10)],fun s hd hs _ => l676 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 904 then (if k < 903 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,6),(false,14)],fun s hd hs _ => l677 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,1),(false,11)],fun s hd hs _ => l678 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 905 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,7),(false,8),(false,3),(false,12)],fun s hd hs _ => l679 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,7),(false,8)],fun s hd hs _ => l680 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 909 then (if k < 907 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,8),(false,13)],fun s hd hs _ => l681 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 908 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,6),(false,7),(false,8),(false,10)],fun s hd hs _ => l682 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,12),(false,10),(false,14)],fun s hd hs _ => l683 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 911 then (if k < 910 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,5),(false,2),(false,14)],fun s hd hs _ => l684 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,3),(false,9)],fun s hd hs _ => l685 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 912 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,1),(false,14)],fun s hd hs _ => l686 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,15),(false,2),(false,13)],fun s hd hs _ => l687 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))))
private def kindAt913x928 (k : Nat) : Nat → Guaranteed := (if k < 920 then (if k < 916 then (if k < 914 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,5),(false,7),(false,13),(false,15)],fun s hd hs _ => l688 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (if k < 915 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,11),(false,13),(false,15)],fun s hd hs _ => l689 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,13),(false,2),(false,6)],fun s hd hs _ => l690 s hd hs (decide (a<16)) (pairAt (a%16))⟩))) else (if k < 918 then (if k < 917 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,4),(false,6),(false,8),(false,11)],fun s hd hs _ => l691 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,10),(false,11),(false,14),(false,15)],fun s hd hs _ => l692 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 919 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,1),(false,11),(false,3),(false,6)],fun s hd hs _ => l693 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,8),(false,9),(false,12),(false,13)],fun s hd hs _ => l694 s hd hs (decide (a<16)) (pairAt (a%16))⟩)))) else (if k < 924 then (if k < 922 then (if k < 921 then (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,4),(false,1),(false,5)],fun s hd hs _ => l695 s hd hs (decide (a<16)) (pairAt (a%16))⟩) else (fun a : Nat => ⟨listMask (fun i => cellNum (slot (decide (a<16)) (pairAt (a%16)) (pairAt i))) [(false,0),(false,10),(false,1),(false,4)],fun s hd hs _ => l696 s hd hs (decide (a<16)) (pairAt (a%16))⟩)) else (if k < 923 then (fun _ : Nat => ⟨2^(signedAt true (cellNum (0,0,0,0))),fun s _ _ hn => u0 s hn⟩) else (fun _ : Nat => ⟨2^(signedAt true (cellNum (0,0,1,0))),fun s _ _ hn => u1 s hn⟩))) else (if k < 926 then (if k < 925 then (fun _ : Nat => ⟨2^(signedAt false (cellNum (0,1,0,0))),fun s _ _ hn => u4 s hn⟩) else (fun _ : Nat => ⟨2^(signedAt false (cellNum (0,1,1,0))),fun s _ _ hn => u5 s hn⟩)) else (if k < 927 then (fun _ : Nat => ⟨2^(signedAt true (cellNum (0,1,2,0))),fun s _ _ hn => u6 s hn⟩) else (fun _ : Nat => ⟨2^(signedAt true (cellNum (0,2,0,0))),fun s _ _ hn => u8 s hn⟩)))))
private def kindAt899x928 (k : Nat) : Nat → Guaranteed := (if k < 913 then (kindAt899x913 k) else (kindAt913x928 k))
private def kindAt870x928 (k : Nat) : Nat → Guaranteed := (if k < 899 then (kindAt870x899 k) else (kindAt899x928 k))
private def kindAt812x928 (k : Nat) : Nat → Guaranteed := (if k < 870 then (kindAt812x870 k) else (kindAt870x928 k))
private def kindAt696x928 (k : Nat) : Nat → Guaranteed := (if k < 812 then (kindAt696x812 k) else (kindAt812x928 k))
private def kindAt464x928 (k : Nat) : Nat → Guaranteed := (if k < 696 then (kindAt464x696 k) else (kindAt696x928 k))
private def kindAt0x928 (k : Nat) : Nat → Guaranteed := (if k < 464 then (kindAt0x464 k) else (kindAt464x928 k))
private def kind (k : Nat) : Nat → Guaranteed := (kindAt0x928 k)
private def routeAt0x12 (k : Nat) : Nat := (if k < 6 then (if k < 3 then (if k < 1 then (0x2800260012202400220020000a201e001c0004201a00190016001400121010000e000c000a100800060004100300010) else (if k < 2 then (0x48004600440000204200400019103e003c0002103a00380036000310011012303400320030000a302e002c0004302a0) else (0x18206200192060005e001810032001205c005a00580013200b2005200230560054005200003050004e004c004a00022))) else (if k < 4 then (0x7a0078100340014076007400720070006e006c0013400b40054019300330013013300b3005306b30183068006600640) else (if k < 5 then (0x96100350015094009200900013500b5005507e308e0078308c008a0088007e208600840078208200194080007e107c0) else (0x1960036001609e30b600b400b2009630b000ae00ac009e20aa00a800a6009620a4001950a200a0009e109c009a00980)))) else (if k < 9 then (if k < 7 then (0x13900b900590ba30ca00c800c600c400ba20c200c0001980be00bc00ba10b8000380018019700370017013700b70057) else (if k < 8 then (0x13b00bb005b0ce30de00dc00da00d800ce20d600d40019a0d200d000ce10cc0003a001a013a00ba005a019900390019) else (0x19e003e001e013e00be005e019d003d001d013d00bd005d019c003c001c013c00bc0e5c005c0e3c0e1c019b003b001b))) else (if k < 10 then (0x1250f800f6000a50f400f2000450e2509f009700f000ee001240ec00ea000a40e800e60004407f00790019f003f001f) else (if k < 11 then (0x241140000407f1079101271120110000a710e010c0004710a0108001261060104000a61020100000460fe00fc00fa0) else (0x12e0018407f20792002712c012a00007128000261260124000061220120011e0002511c011a0000509f1097111801160)))))
private def routeAt12x25 (k : Nat) : Nat := (if k < 18 then (if k < 15 then (if k < 13 then (0x974142007e4140013e0078407f4079409f3097307f30793018713c013a001861380136013401320018509f209721300) else (if k < 14 then (0x15c009e415a01580096407f5079507e71560154007871520150007e614e0078614c014a0148007e514601440078509f4) else (0x97707f7079709f6097607f6079609e716e016c0096716a0168009e61660164009661620160015e009e5096509f50975))) else (if k < 16 then (0xce407fa079a09f9097907f907990ba717e017c00ba617a01780176017400ba509f80978172017000ba407f8079809f7) else (if k < 17 then (0x9fd097d07fd079d09fc097c07fc079c09fb097b07fb079b0ce718c018a00ce618801860184018200ce509fa097a1800) else (0x19a0004a0cf00129198000a919600049194019200128190000a818e000480bb009ff097f07ff079f09fe097e07fe079e)))) else (if k < 21 then (if k < 19 then (0x2b1ac0000b1aa0002a1a80000a0cf100291a6000091a4000281a2000080bb1012b1a0000ab004b19e0012a19c000aa) else (if k < 20 then (0x1be0078a0cf407e91bc007891ba01b8007e81b6007880bb40cf30bb3018b1b401b20018a0cf201891b001ae001880bb2) else (0xbb609eb1d20096b1d001ce009ea096a0cf509e91cc009691ca01c8009e81c6009680bb507eb1c40078b1c201c0007ea))) else (if k < 23 then (if k < 22 then (0xceb1e000cea0cfa0ce91de01dc00ce80bba0cf90bb90bab1da01d800baa0cf80ba91d601d400ba80bb80cf70bb70cf6) else (0x12f00af004f1e2f0e2f012e00ae004e012d00ad004d012c00ac004c0cff0bbf0cfe0bbe0cfd0bbd0cfc0bbc0cfb0bbb)) else (if k < 24 then (0x9ed096d09ec096c07ef078f07ee078e07ed078d07ec078c018f018e018d018c002f000f002e000e002d000d002c000c) else (0x1e411f811f601f401f201f001ee01ec01ea01e801e601e400cef0cee0ced0cec0baf0bae0bad0bac09ef096f09ee096e)))))
private def routeAt0x25 (k : Nat) : Nat := (if k < 12 then (routeAt0x12 k) else (routeAt12x25 k))
private def routeAt25x38 (k : Nat) : Nat := (if k < 31 then (if k < 28 then (if k < 26 then (0x2221220121e121c121a11ea1218121612141212121011e8120e120c120a1208120612041202120011fe11fc11fa11e61) else (if k < 27 then (0x2521250124e124c124a12481246124412421240123e123c123a12381236123412321230122e122c122a1228122612241) else (0x2821280127e127c127a12781276127412721270126e126c126a12681266126412621260125e125c125a1258125612541))) else (if k < 29 then (0x2b212b012ae12ac12aa12a812a612a412a212a0129e129c129a12981296129412921290128e128c128a1288128612841) else (if k < 30 then (0x2e012de12dc12da12d812d612d412d212d012ce12cc12ca12c812c612c412c212c011ee12be12bc12ba12b812b612b41) else (0x30c130a1308130613041302130012fe11f611f412fc12fa12f812f612f412f212f012ee12ec12ea12e812e612e412e21)))) else (if k < 34 then (if k < 32 then (0x33c133a13381336133413321330132e132c132a13281326132413221320131e131c131a13181316131413121310130e1) else (if k < 33 then (0x36c136a13681366136413621360135e135c135a13581356135413521350134e134c134a13481346134413421340133e1) else (0x39c139a13981396139413921390138e138c138a13881386138413821380137e137c137a13781376137413721370136e1))) else (if k < 36 then (if k < 35 then (0x3cc13ca13c813c613c413c213c013be13bc13ba13b813b613b413b213b013ae13ac13aa13a813a613a413a213a0139e1) else (0x3fc13fa13f813f613f413f213f013ee13ec13ea13e813e613e413e213e013de13dc13da13d813d613d413d213d013ce1)) else (if k < 37 then (0x42c142a14281426142414221420141e141c141a14181416141414121410140e140c140a1408140614041402140013fe1) else (0x20c220a2208220622042202220021fe21fc21fa244421e421f824421440143e143c143a14381436143414321430142e1)))))
private def routeAt38x51 (k : Nat) : Nat := (if k < 44 then (if k < 41 then (if k < 39 then (0x22a2228222622242456222224542220221e24522450244e244c244a21ea221824482446221622142212221021e8220e2) else (if k < 40 then (0x248246e246c246a224422422240223e223a246824662238246424622460245e22342232245c245a24582230222e222c2) else (0x26c226a248624842268226422622260225c225a2258225024822480247e247c247a224c24782476247424722470224a2))) else (if k < 42 then (0x28e228c249a2498228a228822862284249622822280227e24942492227a24902278248e248c248a24882274227222702) else (if k < 43 then (0x2ae24b622ac22aa22a824b424b224b024ae22a224ac24aa22a0229e24a824a6229a24a4229824a224a02292249e249c2) else (0x2d422d222d022ce22cc22ca22c822c622c422c222c021ee22be22bc22ba22b824be22b622b422b224bc22b024ba24b82)))) else (if k < 47 then (if k < 45 then (0x4ce22f622f422f222f022ec22ea22e824cc24ca24c824c622e624c422e424c222e224c022e022de22dc22da22d822d62) else (if k < 46 then (0x314230e24e6230a24e4230824e224e0230623042302230022fe24de24dc24da24d824d621f621f424d424d224d022fa2) else (0x33824fc23362330232e24fa232a24f824f624f424f2232824f02324232224ee24ec24ea232024e8231e231c231a23182))) else (if k < 49 then (if k < 48 then (0x3542350234e234c234a251425122348234623442510250e250c250a2342250823402506250425022500233c233a24fe2) else (0x52c252a25282526237225242370236e236c2522236a236823642520251e23622360251c251a2518235c235a235825162)) else (if k < 50 then (0x39c239a23982396239423922390238e238c238a23882386238423822380237e237c253623782376253425322530252e2) else (0x54425422540253e253c23c223c023be23bc253a23ba23b823b623b423ae23ac23aa253823a823a623a423a223a0239e2)))))
private def routeAt25x51 (k : Nat) : Nat := (if k < 38 then (routeAt25x38 k) else (routeAt38x51 k))
private def routeAt0x51 (k : Nat) : Nat := (if k < 25 then (routeAt0x25 k) else (routeAt25x51 k))
private def routeAt51x64 (k : Nat) : Nat := (if k < 57 then (if k < 54 then (if k < 52 then (0x3e223e023de255e255c23dc255a23da2558255623d22554255223d023ce2550254e254c254a23c823c62548254623c42) else (if k < 53 then (0x4062402240023fe2570256e23fc256c23fa256a2568256623f62564256223f4256023f023ee23ec23ea23e823e623e42) else (0x420241e241c2590258e258c241a2418258a258825862584258225802416257e257c257a257825762412240e257425722))) else (if k < 55 then (0x5ae25ac25aa25a8243625a6243425a42432242e25a225a0242c242a259e2428259c259a2424259825962594259224222) else (if k < 56 then (0x20e320c320a3208320632043202320031fe31fc31fa344431e631e431f835b825b625b42442244025b2243e243c25b02) else (0x5c2345e32343232322a3228322435c032223220321e3452345035be35bc35ba344c31ea3448321632143212321031e83)))) else (if k < 60 then (if k < 58 then (0x47634743470324a3248346e35d235d035ce35cc35ca32443240323e323c323a346635c8323834643462346035c635c43) else (if k < 59 then (0x274327235da326e326c35d835d6326a348432683260325e325a32583256325235d4325034823480324e347e324c34783) else (0x5e034a03292349e349c328e349a3498328a32883286349632823280327e349435de3492327a3490348e348c35dc32763))) else (if k < 62 then (if k < 61 then (0x2bc32ba32b632b432b234bc32b034b832ae32ac32aa32a834b434b234ae32a234ac34aa35e232a0329e34a6329a32983) else (0x1f032e434c232e234c032e032de32dc32da32d832d632d432d232d032ce32cc32ca32c832c632c432c232c031ee32be3)) else (if k < 63 then (0x5f434d631f635f235f034d434d232fc35ee35ec34d032fa32f832f632f432f232f032ee32e834cc35ea35e835e635e43) else (0x4ea3600332035fe34e8331c331a33183316331435fc3312331035fa330a34e4330834e03304330232fe35f835f634dc3)))))
private def routeAt64x77 (k : Nat) : Nat := (if k < 70 then (if k < 67 then (if k < 65 then (0x504360c360a3608333a333834fc333633343332333036063604332e34fa3602332a34f834f2332834f03324332234ee3) else (if k < 66 then (0x6123518335c335a33583516335633543350334e334c334a35143348334636103344350e350c350a33423508360e35063) else (0x37e337a35363378337635343530352c352a3614337235243370336e336c3522336a3368336633643520351e336233603))) else (if k < 68 then (0x3b4361a33aa33a83618361633a433a233a0339e339c339a33983396339433923390338e338c338a33883386338233803) else (if k < 69 then (0x3d23626362433d033ce355033ca354c33c8362233c63548362035423540353e361e33c233c033be33bc361c33ba33b63) else (0x400356c363035663564362e356033f033ec33ea33e833e633e433de362c33dc362a33da3628355833d8355633d633d43)))) else (if k < 73 then (if k < 71 then (0x41c3590358c341a3418358a35863584358034163638357a3578357636363410340e357435723634340a3406340236323) else (if k < 72 then (0x5ac35aa35a83436363c35a6343435a434323430342e35a2342c359e3428359c3424359835963594363a34223420341e3) else (0x1e8420e420c420a4208420642044202420041fe41fc41fa41e641e441f845b43442344035b2343e343c343a35b0363e3))) else (if k < 75 then (if k < 74 then (0x5d245d045ce4240423e423a4238446442344230422a42264224421e45be444e464241ea4218464042164214421242104) else (0x4964280427e44924646427a4278448e42724270426a448642684644425a42564252447e447a447844744470424a42484)) else (if k < 76 then (0x2b844be42b442b044ba44b842ae42ac42a844b044ae44ac44aa42a0429e429a42984292449e428c449a4498428842844) else (0x1f042e444c244c042de42dc42da42d842d642d442d242d042ce42cc42ca42c842c642c442c242c041ee42be42bc42ba4)))))
private def routeAt51x77 (k : Nat) : Nat := (if k < 64 then (routeAt51x64 k) else (routeAt64x77 k))
private def routeAt77x90 (k : Nat) : Nat := (if k < 83 then (if k < 80 then (if k < 78 then (0x64c45f844dc464a44d641f645f244d442fc464845ee45ec44d042fa42f642f442f242f042ee42ec42e844cc44ca42e64) else (if k < 79 then (0x32e432a465044f844f44328464e44f0432643244322431e431c431a43184316430e44e4430844e243064304430242fe4) else (0x35a43584356435045144348461043444510450e450c450a434246524508460e434045064504460c4502460a44fe43344))) else (if k < 81 then (0x39643944392438e438c438a438843864380437e437843764530437245244370436e436c452243644520451e436243604) else (if k < 82 then (0x3c843c643c4461e43c243c043bc453a43ba43b643b4465843ae43ac43aa4656465443a443a243a0439e439c439a43984) else (0x65a4400456e43fc43f843f6456243f443ec43ea43e843e643e443da462843d8455643d443d2455443d043ce455043cc4)))) else (if k < 86 then (if k < 84 then (0x5a845a645a0442c442444224420441c4590458e4586465e45804416457e457c44144578465c440e4574440a440644044) else (if k < 85 then (0x21652145212521051e8520e520c520a5208520652045202520051fe51fc51fa544451e651e451f855b444424438463e4) else (0x66c566a545e5234522c522a5228522652245668545655c052225220521e5666566455bc55ba5662521c5660521a51ea5))) else (if k < 88 then (if k < 87 then (0x46c5678546a55cc567656745672524452425240523e523c523a546652385670546454625460523655c655c455c2566e5) else (0x67c54865484526852665262525a52585252525054825480524e547e547c547a524c5478524a5248546e55d2567a55d05)) else (if k < 89 then (0x49e528e528c549a54985286528454965282527e549455de527c527a54905278548c55dc527455da5270526e526c526a5) else (0x4bc54ba52ae52ac52aa52a854b454b054ae54ac568054aa52a0529c54a854a65298529654a255e0567e54a0529452925)))))
private def routeAt90x103 (k : Nat) : Nat := (if k < 96 then (if k < 93 then (if k < 91 then (0x2de52dc52da52d852d652d452d252d052ce52cc52ca52c852c652c452c252c051ee52be52bc52ba52b854be52b652b45) else (if k < 92 then (0x4d8568651f652fc55ec54d0568452fa54ce52f852f652f452f252f052ec52ea54c855ea568255e652e654c452e454c25) else (0x320531a531853165690531455fc568e568c568a530e54e65688530c530a54e454e0530653045302530052fe55f454da5))) else (if k < 94 then (0x508560e5504560c5502560a533a533854fc53365334533253305606532e54fa5694532a532854f05692532454ec54ea5) else (if k < 95 then (0x6965520551e53625612551c535c535a535855165356535453525350534e534c55145512534853465344550e550c53425) else (0x3885386538453825380537e537a5536537853765530552e552c552a5614537453725524536c56985522536a536853645)))) else (if k < 99 then (if k < 97 then (0x3b6569c569a53ac53aa5538565653a85618565453a453a253a0539e539c539a53985396539453925390538e538c538a5) else (if k < 98 then (0x62c555e555c56a453dc56a2562a53da5628555856a053d053ce53cc53ca554a53c853c655445620569e554053c053b85) else (0x40e557456a856a6540c540854065402540053fe53fc556c53f8556a53f65564556253f453f053ec53e853e653e453e25))) else (if k < 101 then (if k < 100 then (0x5965594563a54225420541e541c5590558c541a5418558a5588558455805416541455785576565c56365412541056aa5) else (0x1f865b454425440543c543a55b05438563e55ac55aa55a85436543455a4543255a255a0542c542a559c5426559a55985)) else (if k < 102 then (0x6646662621c644e644c644a61ea6218621662146212621061e8620c620a620862066204620261fc61fa644461e661e46) else (0x676667465c86238623666b065c665c465c2666e666c666a645e6234623266ae645c645a645861ec66ac622e65be66666)))))
private def routeAt77x103 (k : Nat) : Nat := (if k < 90 then (routeAt77x90 k) else (routeAt90x103 k))
private def routeAt51x103 (k : Nat) : Nat := (if k < 77 then (routeAt51x77 k) else (routeAt77x103 k))
private def routeAt0x103 (k : Nat) : Nat := (if k < 51 then (routeAt0x51 k) else (routeAt51x103 k))
private def routeAt103x115 (k : Nat) : Nat := (if k < 109 then (if k < 106 then (if k < 104 then (0x29262886284627e65de6490648a65dc64886276626a625c62506482647a6472624a646e65d265d0646c646a65cc65ca6) else (if k < 105 then (0x2d062cc62ca62c862c262c061ee62be62bc62ba62b466b664b066b466b2668062a0629e64a8629a64a4629665e062946) else (0x1f666ba64d4668462fa62ea64cc64c865ea65e866b8668265e664c661f264c462e464c062de62dc62da62d862d662d46))) else (if k < 107 then (0x50a634265086340660c6500632a66c064f2669266be631a63146310668c668866bc64e2630265f464da64d8668664d66) else (if k < 108 then (0x3926390638e638c63886386638463826380637e6536637665326530652e652666966362635a65166352635066c265106) else (0x6ca655666c863d2662463ce66c663c666c465446542653c661e63c263aa63a8665463a463a263a0639e639c639a63966)))) else (if k < 112 then (if k < 110 then (0x406640066d066ce66cc63fa656865666564656263f4662e656063f063ee63e2655e655c66a4655a662a63da662865586) else (if k < 111 then (0x2067204720271fe71fc71fa744471e671e471f87442643e65b06436642e642c6420641e641a65886416657e657a64086) else (0x66c766a7234745c71ec722e722476687222745475be76627660744c71ea74487640721672147212721071e8720a72087))) else (if k < 113 then (0x26a725e7482724e747a724c76d874727470724a75d275d076d675cc76d476d275ca76767674723876b075c675c2766e7) else (if k < 114 then (0x2c071ee72be72bc72ba74be72b474ba76b672a674b076b2768072a074a8729a72967294728c72887284727e749072767) else (0x6ba75f272fc75ee72fa74c875ea76b875e672e472e272e072de72dc72da72d872d672d072ce72cc72c872c672c472c27)))))
private def routeAt115x128 (k : Nat) : Nat := (if k < 121 then (if k < 118 then (if k < 116 then (0x32a74f874f276e07692732274ea731c731a769076de731475fc76dc76da74e6768876bc74dc74da764a74d8768671f67) else (if k < 117 then (0x380737e75367376752e7526737476987366769673627360751c73587516751273487610750e750c750a7342760c75027) else (0x3ce76e273c675487620769e754273c2753a765873ac73a873a473a273a0739e739c73947392738e738c7388738673827))) else (if k < 119 then (0x40076e676e476cc73fa7568756673f4762e756073ee73e273e073de76a473dc755a76a2762a73da7628755876ca76c87) else (if k < 120 then (0x20682048202820081fe81fc81fa844481e681e481f8843e75b0742e742c74267592742075867416757e757a740676327) else (0x5be86e8866485bc85ba844e8660844c821a844a81ea8218844886408446821682148212821081e8820e820c820a82088)))) else (if k < 124 then (if k < 122 then (0x464846286b085c4866e845e82348232845c8458823081ec822e822c822a82288226822485c0822284548220821e84508) else (if k < 123 then (0x24a8248846e85d0846c85ce86ea8246846a85cc86d485ca86768674824482428240823e823c823a84688466823886708) else (0x26a84868484826882628260825c825a8258825682548252825084828480824e847e847a824c847886d88476847484728))) else (if k < 126 then (if k < 125 then (0x284849682828280827e849485de8492827c827a84908278848e848c848a85dc8488827485da8270826e826c85d885d68) else (0x4ae82a286b486b284ac84aa82a0829e84a884a68298829684a285e082948292849e849c8290828e8498828a828882868)) else (if k < 127 then (0x2c482c282c081ee82be82bc82ba82b884be82b682b482b284bc82b084ba82ae84b682ac82a884b482a682a484b284b08) else (0x2ea84cc86b885e684c682e682e484c282e284c082e082de82dc82da82d882d682d482d282d082ce82cc82ca82c882c68)))))
private def routeAt103x128 (k : Nat) : Nat := (if k < 115 then (routeAt103x115 k) else (routeAt115x128 k))
private def routeAt128x141 (k : Nat) : Nat := (if k < 134 then (if k < 131 then (if k < 129 then (0x4e083068302830082fe864c84de85f884dc84da84d884d681f686ba84d484d285ec84d086ec82fa82f682f482f082ec8) else (if k < 130 then (0x6928324832284ee84ec84ea832086be831e831c831a83188316831485fc8312868c868a830e830c830a84e4830884e28) else (0x500833c833a84fe833886ee83368334833283308606832e84fa832c8694832a84f886c084f684f484f2832884f083268))) else (if k < 132 then (0x35c835a8358851683528350834e834c8514834883468344850e850c850a834286528508860e850685048502860a833e8) else (if k < 133 then (0x53485328530852e852c852a8526837285248370836e836c85228368836486968520851e836283608612851a835e85188) else (0x3a483a283a0839e839c839a83988396839483928390838e838c838a83888386838483828380837e837a8536837883768)))) else (if k < 137 then (if k < 135 then (0x6c483c486208540853e83c283be83bc83ba83b883b6869c83b486f083b2865883ae83ac83aa8538865683a8861886168) else (if k < 136 then (0x62a83da86288558855686c883d483d28554862483d083ce855083cc83ca854e854a83c886f486c683c6854886f285468) else (0x6e4856c856a856885668564856283f4862e856083f083ee83ec83ea83e883e683e483e283e083de862c855e86a483dc8))) else (if k < 139 then (if k < 138 then (0x57c86388414857a85788576865c8412840e86f885748572840c8634840884068402865a840083fe86f68570856e83fc8) else (0x428859c8426859a842485988596859485928420841e841c8590858e858c841a8418858a85888584858285808416857e8)) else (if k < 140 then (0x5b48442844085b2843e843c843a85b085ae85ac85aa85a8843685a6843485a48432842e86fa85a285a0842c842a859e8) else (0x218944896409446921692149212921091e8920e920c920a920892069204920291fc91fa944491e691e491f895b885b68)))))
private def routeAt141x154 (k : Nat) : Nat := (if k < 147 then (if k < 144 then (if k < 142 then (0x6b095c695c4966e966c966a923496ae945c9458923091ec922e9224922096fc9666966495ba9662921c944e944c91ea9) else (if k < 143 then (0x5de94909276926a9268925e92509482947a924c94729470924a95d2967a95d096ea96d6946a95cc96749238946092369) else (0x2c091ee92be92bc92ba92b094ba94b892a696b496b2968092a094a8929a9298929692949292928c928692849280927e9))) else (if k < 145 then (0x5ee92fa94cc94c895ea95e896b8968295e694c691f292e494c292de92dc92da92d892d692d492d092cc92c892c492c29) else (if k < 146 then (0x6e0969294ea931a969096de931495fc9310968c94e6968896bc94e2930294dc94da96fe94d8968691f695f295f094d49) else (0x37e937a9536937893769530952e937496969362951c935c935a9516935095129342950893409506960c9500932e932a9)))) else (if k < 150 then (if k < 148 then (0x54093c2953a9538965693a89616965493a493a0939e939c939a93989396939493929390938e938893869384938293809) else (if k < 149 then (0x566956493f4956093f293ee93de962c955e955c93dc96a2962a9628955893d896a096ca96c893d293ce96c693c695429) else (0x1fca1faa444a1e6a1e4a1f8a44295b2943e942e942495929420958695829416957a965c941296f8940096e693fa95689))) else (if k < 152 then (if k < 151 then (0x6fca21ea452a666a664a5baa21ca21aa1eaa218a216a214a212a210a1e8a20ea20ca20aa208a206a204a202a200a1fea) else (0x23aa468a466a5c8a238a670a464a462a460a5c6a5c4a66ea66ca45ea234a232a22ca22aa228a226a224a222a454a220a)) else (if k < 153 then (0x480a47ea47ca47aa24ca478a6d8a474a24aa248a46ea5d2a5d0a700a246a6d6a46aa5cca674a672a244a240a23ea23ca) else (0x284a496a282a5dea492a646a27aa490a48ea48ca5dca274a270a26ca5d6a486a268a262a25aa258a256a252a250a482a)))))
private def routeAt128x154 (k : Nat) : Nat := (if k < 141 then (routeAt128x141 k) else (routeAt141x154 k))
private def routeAt103x154 (k : Nat) : Nat := (if k < 128 then (routeAt103x128 k) else (routeAt128x154 k))
private def routeAt154x167 (k : Nat) : Nat := (if k < 160 then (if k < 157 then (if k < 155 then (0x6b6a2a8a4b4a4b2a4b0a4aea2a2a4aca4aaa5e2a2a0a29ca4a8a298a296a4a2a5e0a4a0a294a292a49ea28ea49aa498a) else (if k < 156 then (0x2d6a2d4a2d2a2d0a2cea2cca2caa2c8a2c6a2c4a2c2a2c0a1eea2bea2bca2baa4bea2b6a2b4a2b0a4baa4b8a2aea2aaa) else (0x5eea5eca4d0a6eca684a2faa2f6a2f4a2f2a2f0a2eca4c8a5eaa682a5e6a4c6a2e4a4c2a2e2a4c0a2dea2dca2daa2d8a))) else (if k < 158 then (0x314a312a68ca30ea4e6a688a4e4a308a4e0a306a304a302a300a2fea5f8a5f6a5f4a4daa4d8a686a5f0a4d4a4d2a2fca) else (if k < 159 then (0x338a336a334a332a330a32ea4faa32ca32aa650a4f8a702a4f4a4f0a324a4eea4eaa320a6bea4e8a31aa318a316a6dea) else (0x51ca51aa35ca35aa516a354a352a350a34ea34ca514a348a346a344a50ea50ca342a652a508a60ea504a60ca60aa33aa)))) else (if k < 163 then (if k < 161 then (0x390a38ea38ca38aa388a386a380a37ea536a378a376a52ea52ca52aa372a524a36ca522a36aa364a696a520a51ea612a) else (if k < 162 then (0x3c0a3bea3b8a3b6a69ca69aa3b4a6f0a3b0a3aea3aaa3a8a3a6a654a3a4a3a2a3a0a39ea39ca39aa398a396a394a392a) else (0x55ca6a4a6a2a62aa3daa628a3d8a6a0a6caa550a3cca3caa54ca54aa3c8a3c6a548a6f2a3c4a620a542a540a53ca3c2a))) else (if k < 165 then (if k < 164 then (0x40aa406a402a632a65aa400a6d0a6f6a6cea3fca56ca3f8a56aa564a3f4a3f2a3f0a3eea3eca3eaa3e8a3e6a3e0a55ea) else (0x41ca58ca41aa418a58aa588a584a580a416a57ca638a414a578a576a636a412a6aaa40ea574a6a8a6a6a572a40ca634a)) else (if k < 166 then (0x438a5aca5aaa5a8a436a63ca5a6a434a5a4a432a430a6faa5a0a42ca42aa428a59ca426a59aa598a596a422a420a41ea) else (0x216b214b212b210b1e8b20ab208b206b204b202b1feb1fcb1fab444b1e6b1e4b1f8b5b6a5b4a442a440a5b2a43ca5b0a)))))
private def routeAt167x180 (k : Nat) : Nat := (if k < 173 then (if k < 170 then (if k < 168 then (0x5c6b5c4b5c2b66cb66ab234b6aeb45ab458b1ecb454b452b5beb666b664b5bab662b44eb660b44ab1eab218b640b446b) else (if k < 169 then (0x276b26ab67cb25cb250b482b47ab24cb472b470b24ab67ab5d0b46ab5ccb6d2b674b5c8b238b670b460b236b704b6b0b) else (0x4b0b6b4b6b2b680b2a0b29eb4a8b29ab298b296b4a2b294b292b49cb28eb28cb284b496b27eb494b5deb492b490b48ab))) else (if k < 171 then (0x4c0b2e0b2deb2dcb2dab2d8b2d6b2d4b2d0b2ceb2ccb2c8b2c6b2c4b2c2b2c0b1eeb2beb2bcb2bab4beb2aab6b6b2a4b) else (if k < 172 then (0x688b4e2b302b4deb5f4b4dab6feb4d8b686b1f6b1f4b6bab5f2b4d2b648b2fab4ccb5eab6b8b5e6b4c6b1f2b2e4b2e2b) else (0x352b350b50ab342b508b506b60cb500b32eb602b32ab4f8b6c0b692b31eb31cb31ab314b5fcb312b310b68eb706b68cb)))) else (if k < 176 then (if k < 174 then (0x39ab396b394b392b38eb38ab388b386b384b382b380b37eb536b376b530b52eb526b366b696b362b51cb35ab358b516b) else (if k < 175 then (0x55cb62ab3dab628b3d8b6cab556b6c8b3d2b624b3ceb3c6b620b53cb61eb3c2b61cb3acb3a8b654b3a4b3a0b39eb39cb) else (0x63cb434b430b42eb42cb420b41eb416b57ab400b6d0b6f6b568b3f6b564b562b3f4b62eb560b3f0b3eeb3e2b3e0b3deb))) else (if k < 178 then (if k < 177 then (0x212c210c1e8c20ec20cc20ac208c206c204c202c200c1fec1fcc1fac444c1e6c1e4c1f8c708b5b4b442b63eb5aeb436b) else (0x228c226c224c5c0c222c454c220c6fcc21ec452c450c6e8c666c664c5bcc5bac44ec642c1eac218c448c640c216c214c)) else (if k < 179 then (0x672c244c242c240c23ec23cc23ac466c238c464c462c460c236c5c6c5c4c5c2c66ec66ac234c45cc1ecc22ec22cc22ac) else (0x258c254c252c482c47ec47cc24cc476c474c472c24ac248c46ec5d0c700c5cec678c6eac246c6d6c46ac5ccc5cac674c)))))
private def routeAt154x180 (k : Nat) : Nat := (if k < 167 then (routeAt154x167 k) else (routeAt167x180 k))
private def routeAt180x193 (k : Nat) : Nat := (if k < 186 then (if k < 183 then (if k < 181 then (0x282c280c27ec494c5dec492c27cc27ac278c48ec48cc48ac5dcc274c272c26ec26cc5d8c26ac70ac268c262c260c644c) else (if k < 182 then (0x4b2c4b0c2a2c4acc4aac5e2c2a0c29cc29ac298c4a2c5e0c67ec4a0c292c49ec49cc290c28ec49ac498c28ac286c496c) else (0x2ccc2cac2c8c2c6c2c4c2c2c2c0c1eec2bec2bcc2bac2b8c4bec2b6c2b4c4bcc2b0c4bac4b8c2aec2acc2aac2a8c4b4c))) else (if k < 184 then (0x2eec2ecc2eac5eac5e8c5e6c4c6c5e4c2e6c1f2c4c4c2e4c4c2c2e2c4c0c2dec2dcc2dac2d8c2d6c2d4c2d2c2d0c2cec) else (if k < 185 then (0x4e4c308c306c304c302c2fec4dec5f6c4d8c4d6c1f6c6bac4d4c4d2c5eec5ecc4d0c684c2fac4cec2f6c2f4c2f2c2f0c) else (0x32ec32cc694c32ac4f8c328c324c322c4ecc4eac6bec5fec4e8c31ec31cc31ac318c316c6dec314c312c68cc688c30ac)))) else (if k < 189 then (if k < 187 then (0x358c516c356c354c352c350c34ec512c348c346c344c50cc342c652c508c504c60ac33ec33ac338c6eec336c332c330c) else (if k < 188 then (0x388c386c380c37ec376c534c52ec52ac372c524c370c36ec36cc522c368c364c51ec362c360c612c51ac518c35cc35ac) else (0x3bcc3b8c3b6c69cc3b4c3acc538c3a8c618c3a6c3a4c3a2c3a0c39ec39cc39ac398c396c394c392c390c38ec38cc38ac))) else (if k < 191 then (if k < 190 then (0x558c3d8c3d4c554c3d0c3cec550c3ccc3cac54ec54cc54ac3c8c6f4c6c6c3c6c546c3c4c620c542c540c53ec3c2c3bec) else (0x408c406c404c402c65ac400c3fec3fcc56cc3f2c3f0c3ecc3eac3e8c3e6c3e4c3e2c62cc55cc3dcc6a2c62ac3dac628c)) else (if k < 192 then (0x596c594c63ac422c420c41ec41cc41ac418c58ac584c580c416c57cc638c414c57ac576c412c40ec574c572c40cc634c) else (0x43ec43cc43ac5b0c438c63ec5aec5aac5a8c436c63cc434c5a4c432c430c42ec6fac42cc42ac428c59cc59ac424c598c)))))
private def routeAt193x206 (k : Nat) : Nat := (if k < 199 then (if k < 196 then (if k < 194 then (0x640d446d216d214d212d210d1e8d20ed20cd20ad208d206d204d202d1fcd1fad444d1e6d1e4d1f8d5b4c442c440c5b2c) else (if k < 195 then (0x5c6d66ed66cd66ad234d1ecd224d5c0d452d5bed666d664d5bad662d21cd44ed660d44cd21ad44ad642d1ead218d448d) else (0x26ad484d260d25ed25cd250d482d47ad24cd472d470d24ad67ad5d0d5ced246d46ad5ccd5cad676d674d672d466d238d))) else (if k < 197 then (0x6b2d680d5e2d2a0d4a8d29ad4a4d298d296d5e0d294d292d28cd49ad286d284d282d27ed5ded490d48ed488d274d272d) else (if k < 198 then (0x2dcd2dad2d8d2d6d2d4d2d0d2ced2ccd2cad2c8d2c6d2c4d2c2d2c0d1eed2bed2bcd2bad2b4d2b2d6b6d4b0d2a2d6b4d) else (0x5f4d4dad4d8d686d4d6d1f6d5f2d5f0d4d4d4d2d648d5eed2fad2f4d4c8d5ead5e6d4c6d2e6d1f0d2e4d4c2d4c0d2ded)))) else (if k < 202 then (if k < 200 then (0x340d506d60cd608d32ad6c0d4f2d70cd64ed692d324d4eed4ecd4ead31ad314d312d310d68ed5fad30ed688d302d4dcd) else (if k < 201 then (0x39ad396d392d38ed38cd388d386d382d380d37ed536d376d530d52ed526d374d696d362d51cd35ad350d514d342d652d) else (0x6cad6c8d3ced3c6d548d546d6c4d620d3c2d53ad3bad69ad3b4d70ed3acd538d3a8d3a6d616d3a4d3a2d3a0d39ed39cd))) else (if k < 204 then (if k < 203 then (0x57cd57ad636d412d6f8d6e4d566d564d562d3f4d560d3eed3ecd3e8d3e2d3ded3dcd55ad6a2d62ad3dad628d558d3d8d) else (0x210e1e8e20ee20ae208e206e204e202e1fee1fce1fae444e1e6e1e4e1f8e5b6d442d43cd5aed710d424d586d416d57ed)) else (if k < 205 then (0x66ae234e6aee458e1ece6ace224e454e452e666e664e5bae662e21ce44ee44ce21ae44ae1eae448e446e216e214e212e) else (0x482e24ee47ae24ce6d8e472e24ae5d2e67ae5d0e5cee6d6e46ae5cce6d4e676e674e672e238e5c6e5c4e5c2e66ee66ce)))))
private def routeAt180x206 (k : Nat) : Nat := (if k < 193 then (routeAt180x193 k) else (routeAt193x206 k))
private def routeAt154x206 (k : Nat) : Nat := (if k < 180 then (routeAt154x180 k) else (routeAt180x206 k))
private def routeAt103x206 (k : Nat) : Nat := (if k < 154 then (routeAt103x154 k) else (routeAt154x206 k))
private def routeAt0x206 (k : Nat) : Nat := (if k < 103 then (routeAt0x103 k) else (routeAt103x206 k))
private def routeAt206x218 (k : Nat) : Nat := (if k < 212 then (if k < 209 then (if k < 207 then (0x2a4e4b0e6b4e6b2e680e2a0e4a8e29ae4a4e298e296e67ee294e49ce28ce284e27ee5dee646e490e272e26ae260e250e) else (if k < 208 then (0x2dee2dce2dae2d8e2d6e2d4e2d0e2cee2cce2cae2c8e2c6e2c4e2c2e2c0e1eee2bee2bce2bae2b4e2b2e4b6e6b6e2a6e) else (0x6dee314e312e68ce688e302e4dce5f4e4dae4d8e686e1f6e5f2e4d2e2fae4cce4c8e5eae682e5e6e1f2e1f0e4c4e2e4e))) else (if k < 210 then (0x696e362e360e51ce35ae352e350e512e610e342e508e340e506e60ce500e602e32ae692e322e4eae6bee31ee31ce31ae) else (if k < 211 then (0x656e3a8e616e3a4e3a0e39ee39ce398e394e392e38ce38ae388e386e384e382e380e37ee536e376e52ee614e374e36ce) else (0x6a2e62ae3dae628e558e6a0e6cae3d6e6c8e3d2e552e624e3cee714e712e6e2e3c6e546e620e542e3c2e53ae3aee3aae)))) else (if k < 215 then (if k < 213 then (0x424e596e420e586e416e57ae40ce400e6e6e56ee6e4e568e566e3f6e564e562e3f4e560e3eee3dee55ce6a4e3dce55ae) else (if k < 214 then (0x212f210f1e8f20ef20cf20af208f206f204f202f200f1fef1fcf1faf444f1e6f1e4f1f8f708e442e5aee430e42ee42ce) else (0x66af234f22cf22af228f226f224f668f456f5c0f222f454f220f21ef6e8f666f664f5baf662f21cf1eaf640f216f214f))) else (if k < 216 then (0x46af5ccf676f674f672f244f242f240f23ef23cf23af468f466f5c8f238f670f464f462f460f5c6f5c4f5c2f66ef66cf) else (if k < 217 then (0x644f25ef25af258f256f254f252f5d4f250f482f480f24ef47af478f6d8f472f470f24af248f46ef5d2f67af5d0f678f) else (0x27ef494f5def646f27cf27af490f278f48ef48cf5dcf716f276f274f272f270f26ef26cf26af486f484f268f266f262f)))))
private def routeAt218x231 (k : Nat) : Nat := (if k < 224 then (if k < 221 then (if k < 219 then (0x4acf5e2f2a0f29cf4a8f29af298f296f67ef4a0f294f292f49ef49cf28ef28cf49af498f28af286f284f496f282f280f) else (if k < 220 then (0x2bcf2baf2b8f4bef2b6f2b4f2b2f4bcf2b0f4baf4b8f2aef4b6f2acf2aaf6b6f2a8f4b4f2a6f4b2f4b0f4aef2a2f6b4f) else (0x5e8f682f5e6f2e6f2e4f2e2f2def2dcf2daf2d8f2d6f2d4f2d2f2d0f2cef2ccf2caf2c8f2c6f2c4f2c2f2c0f1eef2bef))) else (if k < 222 then (0x302f300f2fef64cf5f6f5f4f4daf4d8f686f4d6f1f6f5f0f4d0f6ecf684f2faf4cef2f6f2f4f2f0f2ecf4caf4c8f5eaf) else (if k < 223 then (0x4f0f692f324f4ecf4eaf320f6bef4e8f31af318f316f690f314f312f68ef68cf4e6f688f718f30af4e4f308f4e0f304f) else (0x60ef504f60cf502f60af33ef608f33af4fef338f6eef4fcf336f334f332f330f32ef694f32af650f4f8f4f4f328f71af)))) else (if k < 227 then (if k < 225 then (0x35cf35af358f516f356f354f352f350f34ef34cf34af514f512f348f346f610f344f510f50ef50cf50af342f652f508f) else (if k < 226 then (0x382f380f37ef378f376f532f52cf52af528f374f372f524f36ef36cf522f36af364f696f51ef362f612f51cf51af518f) else (0x3b6f69cf69af3b4f61af3aaf3a8f3a4f3a2f3a0f39ef39cf39af398f396f394f392f390f38ef38cf38af388f386f384f))) else (if k < 229 then (if k < 228 then (0x3daf628f3d8f6a0f3d4f552f3d0f3cef550f3ccf3caf54cf3c8f3c6f6f2f546f3c4f544f540f53ef3c2f3bcf53af3b8f) else (0x6f6f6cef3fcf6e4f56cf6ccf3f8f566f564f3f4f560f3f2f3f0f3eef3ecf3e8f3e6f3e4f3e2f62cf55cf6a4f6a2f62af)) else (if k < 230 then (0x580f416f57ef71cf638f414f57af576f412f410f40ef6f8f574f6a6f572f40cf40af408f406f404f402f65af400f3fef) else (0x432f430f6faf5a2f5a0f42cf42af428f59cf598f596f594f420f41ef41cf58cf41af418f58af588f586f65ef584f582f)))))
private def routeAt206x231 (k : Nat) : Nat := (if k < 218 then (routeAt206x218 k) else (routeAt218x231 k))
private def routeAt231x244 (k : Nat) : Nat := (if k < 237 then (if k < 234 then (if k < 232 then (0x209020702050203020101fd044501e701e505b8f5b4f442f5b2f43cf43af5b0f63ef5acf5aaf5a8f436f5a6f434f5a4f) else (if k < 233 then (0x22f0667066505bd05bb0663021d044f0661044d021b044b064301eb04490641044702170213021101e9020f020d020b0) else (0x247046b05cd06d506d305cb06770675067305c705c505c3066f066d066b045f02350233045d045b0459023101ed06ad0))) else (if k < 235 then (0x2bd02b504bd02b104b902a1029b029904a305e1028f027f048b05dd0273026b04870269026105d305d1046d067906eb0) else (if k < 236 then (0x1f104c502e504c302e304c102e102df02dd02db02d902d702d502d302d102cf02cd02cb02c902c702c502c301ef02bf0) else (0x4db06ff064b04d9068704d701f701f505f305f104d504d302fd064905ef04c905eb06b9068305e704c705e502e701f30)))) else (if k < 240 then (if k < 238 then (0x609033d04ff03370607032f032b06c10327031505fd031306dd06db03110707068d068b05fb030f04e7068906bd05f50) else (if k < 239 then (0x39b0397039503930391038f03890385038303810377053505330531052d036f0363035f0519035d05170351034305010) else (0x54706c503c505450621054303b3061b03b1071f070f03af03ad03ab0539065703a903a70617065503a503a1039f039d0))) else (if k < 242 then (if k < 241 then (0x40106f703e303df055f055d06a503dd06a3062b03db0629055903d906a106cb071506f50721062306c703c7054906f30) else (0x205120311ff11fd144511e711e51443043f05b105af063d042d0427042505930421058704170637041306ab06a904070)) else (if k < 243 then (0x45b145911ed122f1667166515bd15bb1663121d144f1661144d121b144b164311eb144916411447121711e9120b12071) else (0x26d15d7126b126915d315d1146d167916eb124716d516d31675167315c715c515c3166f166b145f1235123316af145d1)))))
private def routeAt244x257 (k : Nat) : Nat := (if k < 250 then (if k < 247 then (if k < 245 then (0x2d512d112cf12cd12cb12c912c512c311ef12bf12bd12b514bd14b912af12ab12a115e114a11293128f127f127712731) else (if k < 246 then (0x1f716bb15f315f114d514d312fd15ef14c915eb16b9168314c715e512e711f114c512e512e314c112e112df12dd12d71) else (0x32b14f9169116df131515fd16dd16db13111707168d168b15fb130f14e7168916bd15f514db16ff164b14d9168714d71))) else (if k < 248 then (0x65513a513a1139f139d139713931391138f138b1389138513831381137b1377152d136f13631351134315011333132f1) else (if k < 249 then (0x6e3162316c713c7154916f3154716c513c515451621169f154313b3161b170f165913ad13ab153913a9161913a716171) else (0x4251421141716f916351407165b16d113e113df155f155d16a513dd155b162b13db1629155913d916a1171516f517211)))) else (if k < 253 then (if k < 251 then (0x6fd221f2453245126e9221722152213221121e9220f220d220b220922072203220121ff21fd21fb21f92443143f142d1) else (if k < 252 then (0x24b2249246f22452241223f223d223b2469246725c92239267124652463223726b1222b2227222525c12223245522212) else (0x26d25d9226b270b267d2487226922672263225f225b22572255225325d52251224f247f247d26d924772475247324712))) else (if k < 255 then (if k < 254 then (0x72322952293249f2291228d2499228b228522832281227f25df2647227d227b24912279248f248d271722752273226f2) else (0x72524bf22b722b524bd24bb22ab26b722a924b522a524b126b526b324ad268124ab25e322a1229f24a924a7229725e12)) else (if k < 256 then (0x2f522f322f122ef22ed22e924cd24cb22df22dd22db22d922d722d522d322d122cf22cd22cb22c722c522c322c122bb2) else (0x6bf25ff24e9231d231b2319230b24e5230924e324e123072303230122ff25f924dd25ed24d126ed268522fb24cf22f72)))))
private def routeAt231x257 (k : Nat) : Nat := (if k < 244 then (routeAt231x244 k) else (routeAt244x257 k))
private def routeAt206x257 (k : Nat) : Nat := (if k < 231 then (routeAt206x231 k) else (routeAt231x257 k))
private def routeAt257x270 (k : Nat) : Nat := (if k < 263 then (if k < 260 then (if k < 258 then (0x33b233323312607232f24fb232d2695232b2651272724f9270324f524f32329264f24f126932325232324ef24ed24eb2) else (if k < 259 then (0x3652697251f2363251d235b2351234f234d234b251326c326112511250d250b23432509260f23412505260d2503260b2) else (0x39d23992397239523932391238f238d238b23892387237f237d253723792377252f2527237523732525236f236923672))) else (if k < 261 then (0x553262523d123cf23cd254d23c92541253f253d261f23c323bf253b23bb23b923b7269d23b526f123a523a323a1239f2) else (if k < 262 then (0x4072633240126e726d1257123fd26e5256d26cd23fb256923f7256523f523ef23ed23eb23e923e723e526c923d523d32) else (0x4432441243d263f25ad242f26fb242d2429259924232421241f24192417241525792577240f26f925752573240d240b2)))) else (if k < 266 then (if k < 264 then (0x22136fd321f3453345135bf36e9321732153213321131e9320f320d320b3209320732053203320131ff31fd31fb31f93) else (if k < 265 then (0x241323f323d323b3469346735c932393671346534633461323736b1322d322b3229322732253669345735c1322334553) else (0x25f325d325b325932573255325335d5325134833481324f347f347d347b34793477347534733471324b3249346f32433))) else (if k < 268 then (if k < 267 then (0x5dd3489371732773275327335db3271326f326d35d935d7326b370b367d3487348532693267326532633261364537293) else (0x4a132953293349f349d328d349b3499328b32893285349732833281327f35df34933647327d327b34913279348f348d3)) else (if k < 269 then (0x4b532a732a534b334b134af32a336b536b334ad368134ab35e332a1329f329d34a934a7329b34a5329734a335e1367f3) else (0x2d132cf32cd32cb32c932c732c532c332c132bb372532b934bf32b732b532b334bb34b932af34b732ad32ab36b732a93)))))
private def routeAt270x283 (k : Nat) : Nat := (if k < 276 then (if k < 273 then (if k < 271 then (0x5f734dd35ed34d136ed368532fb34cf32f732f532f332f132ef32ed32e934cd34cb32df32dd32db32d932d732d532d33) else (if k < 272 then (0x4eb332136bf35ff34e9331f331d331b33193317330d330b34e5330934e334e1330733053303330132ff364d34df35f93) else (0x4fb332d36953603332b365134f936c1370334f734f534f33329370d364f371b34f1332736e136933325332334ef34ed3))) else (if k < 274 then (0x34736c3361133453511350d350b3343350935073505360d3503360b3609333b34ff333936ef3337333533333331332f3) else (if k < 275 then (0x36b33693367336536973521351f33633361351d351b335f335b335935173357335533533351334f334d334b351333493) else (0x38d338b33893387337f337d337b3537337933773535352f352d352b352935273375337335253371336f336d369935233)))) else (if k < 279 then (if k < 277 then (0x3c133bf33bd353b361d33bb33b933b7369d369b33b536f133a533a333a1339f339d339b33993397339533933391338f3) else (if k < 278 then (0x3e933e733e5355733d736c933d533d335553553362533d133cf355133cd33cb354f354d354b33c93541353f353d33c33) else (0x633365b340136e736d136f736cf357133fd356d36cd363133fb33f93569356733f73565356333f5356133ef33ed33eb3))) else (if k < 281 then (if k < 280 then (0x58335813417357f3639357b35793577365d3637341136ab340f357536a936a73573340d3635340b34093407340534033) else (0x4333431342f36fb35a335a1342d342b3429359d359b35993597359534233421341f341d341b3419358b3589365f35853)) else (if k < 282 then (0x20141ff41fd41fb41f945b9370935b735b53443343f343d343b35b13439363f371135ad35ab35a93437363d35a734353) else (0x22942274225445745c1422344554221421f445345bf46e9421742154213421141e9420f420d420b42094207420542034)))))
private def routeAt257x283 (k : Nat) : Nat := (if k < 270 then (routeAt257x270 k) else (routeAt270x283 k))
private def routeAt283x296 (k : Nat) : Nat := (if k < 289 then (if k < 286 then (if k < 284 then (0x47b424d46d9447544734471424b4249446f42454241423f423d423b4469446745c9423946714465470546b1422d422b4) else (if k < 285 then (0x717427745db426f426d426b470b4269426742634645425f425b425942574255425345d5425144834481424f447f447d4) else (0x67f42954293449f449d4291428f428d449b428b4289428542834281427f45df4647427d427b44914279448f448d45dd4))) else (if k < 287 then (0x2b344bd44bb44b944b742ad42ab46b742a942a742a544b344b144af46b546b344ad468144ab45e342a144a9429b45e14) else (if k < 288 then (0x4cb42df42dd42db42d942d742d542d342d142cf42cd42cb42c942c742c542c342c142bb472b472542b944bf42b742b54) else (0x4e5430944e344e143074305430342ff464d45f744dd45ed44d146ed468542fb42f742f542f342f142ef42ed42e944cd4)))) else (if k < 292 then (if k < 290 then (0x65144f9470344f744f54329470d464f471b44f146934325432344ef44eb432146bf45ff44e9431f431d431b430d430b4) else (if k < 291 then (0x3534351434b4513434946c34511450b43434509434145074505460d4503433f433b433944fd4331432f44fb4695432b4) else (0x37f437d4537437943774535452f4529452743754373436f436d469945234369436743654697451f4363451d4519435b4))) else (if k < 294 then (if k < 293 then (0x3c343bd453b43bb43b7469d43b546f143a543a343a1439f439d439b43994397439543934391438f438d438b438943874) else (0x3ef43ed43eb43e943e743e5455743d746c943d543d34553462543d143cf455143cd454d454b43c94541453f453d461f4)) else (if k < 295 then (0x577465d440f46a7440d44074403440146e743ff456f43fd456d46cd463143fb43f94569456743f7456543f5456143f34) else (0x4354433442f46fb45a345a1442d442b4429459944234421441d4591458d4419465f458345814417457d4415457b45794)))))
private def routeAt296x309 (k : Nat) : Nat := (if k < 302 then (if k < 299 then (if k < 297 then (0x20d520b5209520752055203520151ff51fd51fb51f955b745b544434441443d45b14439463f471145ad45a94437463d4) else (if k < 298 then (0x46755c9523954655463546156b1522d522b522952275225545755c1522354555221521f56e952175215521351e9520f5) else (0x729525d525b5259525552535483524f547b524d547956d95477547554735471524b5249546f52435241523f523d54695))) else (if k < 300 then (0x28552835281527f55df54935647527d54915279548f5717527552735271526f526b570b567d548752695267526156455) else (if k < 301 then (0x2bb54bf52b554bb52ad56b752a954b552a554b154af56b556b3568154ab55e352a154a9567f52955293549d528d54995) else (0x2f552f352f152ed52eb52e954cd54cb52df52dd52db52d952d752d552d352d152cf52cd52cb52c952c752c552c352c15)))) else (if k < 305 then (if k < 303 then (0x31f531d531b53195317530b54e5530954e354e1530753055303530152ff54df55f754dd55ed54d156ed568552fb52f75) else (if k < 304 then (0x4fd5335532f54fb532d5695532b565154f55329570d564f571b54f1532756e15693532354ef54ed54eb56bf55ff54e95) else (0x3695367536556975521551f5363551d535b53535351534d55135349534756c35611550d550b534355075505560d533b5))) else (if k < 307 then (if k < 306 then (0x6f153a553a353a1539d539b5399539553935391538f538d538b53895387537f537d553753795377552f5375536f56995) else (0x3d35553562553d153cf555153cd53cb554d554b53c95541553f553d561f53c353c153bd553b561d53bb53b7569b53b55)) else (if k < 308 then (0x6e753ff56cf556f53fd556d56cd563153fb53f95569556753f7556553f553f353ef53ed53eb53e953e753e556c953d55) else (0x5a1542d542b5429559954235421541f541d558d558b565f55815417557d5639541555795577565d540d5407540554015)))))
private def routeAt283x309 (k : Nat) : Nat := (if k < 296 then (routeAt283x296 k) else (routeAt296x309 k))
private def routeAt257x309 (k : Nat) : Nat := (if k < 283 then (routeAt257x283 k) else (routeAt283x309 k))
private def routeAt206x309 (k : Nat) : Nat := (if k < 257 then (routeAt206x257 k) else (routeAt257x309 k))
private def routeAt309x322 (k : Nat) : Nat := (if k < 315 then (if k < 312 then (if k < 310 then (0x4476217621161e9620d620b62076203620161ff61fd644561e761e565b75443543955a9543755a75433542f56fb55a35) else (if k < 311 then (0x5c5666f666d666b645f62356233645b623161ed622f6667666565bb6663644f644d621b644b664361eb6219644966416) else (0x2a562a1629965e1628f6287648b64896273626b64856263626165d3667b65d16679624765cd66d565cb6675667365c76))) else (if k < 313 then (0x4c965eb668364c762e761f362e562df62dd62db62d962d762d162cd62c962c361ef62bf62bd62b364bd62b164b962ab6) else (if k < 314 then (0x3436501632f66c16315631366dd66db6311668f668d668b65fb630f64e764db664b64d9668761f765f364d562fd65ef6) else (0x61763a563a1639f639d639b6397639563936391638f638963856383638163776531652d652b6363635d6359651763456)))) else (if k < 318 then (if k < 316 then (0x3d966a166cb671566f56721662366c763c7654966f3654766c563c565456621669f654363b3670f665963ad63a963a76) else (if k < 317 then (0x425659764216419641766376413641166ab663564096407640166f763e363e163df662d655f66a3662b63db662965596) else (0x453745172177215721371e9720f720d720b720972077203720171ff71fd71fb71f974436441643f65af65ad663d642d6))) else (if k < 320 then (if k < 319 then (0x26772657263725f72597257725375d57483724f747d747b724d7473724b7241723d7239746177057225745775c1721f7) else (0x29f74a7729b767f72957293749b7499728972857283727f74937647727d7717727775db726d75d9726b770b748772697)) else (if k < 321 then (0x2d572d372cf72cd72cb72c772c572c372bb772574bf72b574bb74b772ab76b772a972a574b176b574ad768174ab72a17) else (0x4f5764f771b74f1769374ef74ed74e9731b730d730b7309730372ff75f772fb72f772f372ed72df72dd72db72d972d77)))))
private def routeAt322x335 (k : Nat) : Nat := (if k < 328 then (if k < 325 then (if k < 323 then (0x367769775217363735b735573537351734b751373437507760d7503733974fd73377333732f74fb7695732b765174f97) else (if k < 324 then (0x541761f73c373c173b573a3739f739d739b73997397739573937391738b73897387737f737d737776157373736f75237) else (0x421741776a7740b74077401757173fd7569762f73ed73eb76c973d573d37553762573d173cf755173cd754d754b73c97))) else (if k < 326 then (0x213821181e9820f820b820782058203820181ff81fd844581e781e585b974437439763f75ad7437743575a3742d759d7) else (if k < 327 then (0x66b845f8235823386af845d845b8459823181ed866585bd85bb8663821d844f844d821b844b81eb82198449864182178) else (0x5e18293827f826d85d7826b82698263826185d3867b85d185cf867986eb85cd86d586d38675867385c785c585c3866f8)))) else (if k < 331 then (if k < 329 then (0x4c382e384c182e182df82db82d982d782d582d182cd82cb82c982c782c582c381ef82bf82bd82b584bd82b184b982a18) else (if k < 330 then (0x5fb830f84e7868985f586ff864b868784d781f784d584d382fd85ef85eb868385e784c785e582e781f381f184c582e58) else (0x3778531852b836f836d836385198351834383338607832f832b84f9870d869186df8315831386dd86db8311868d868b8))) else (if k < 333 then (if k < 332 then (0x65983af83ad83ab8539865783a9861983a78617865583a583a1839f839d839b839783938391838f83898385838383818) else (0x3e183df862d855d83dd862b83db8629855983d986a186cb871586f5862386c783c783c585458621854383b3861b870f8)) else (if k < 334 then (0x203920191ff91fd91fb91f9970984438437842d859f859b84258593842184198417841386ab86a986358407840183e38) else (0x463922d922b922792259669945795c19455922196fd921f945196e992179215921391e9920f920d920b9209920792059)))))
private def routeAt309x335 (k : Nat) : Nat := (if k < 322 then (routeAt309x322 k) else (routeAt322x335 k))
private def routeAt335x348 (k : Nat) : Nat := (if k < 341 then (if k < 338 then (if k < 336 then (0x2699267926396459729925f92599257925395d59483924f947d947994739471924b946f92439241923d9239967194659) else (if k < 337 then (0x29b92959293949f9291928f9499928b928592839281927f927b9279948f9489971795db9271926d95d9926b970b967d9) else (0x4bb94b792ad92ab96b792a994b592a792a594b394b194af92a396b596b394ad968194ab95e392a1929f929d94a994a79))) else (if k < 339 then (0x2df92dd92db92d992d792d592d392d192cf92cd92cb92c992c792c592c392c192bb972592b994bf92b792b592b394bd9) else (if k < 340 then (0x32796939323931d931b930d930b930994e394e19303930192ff94dd95ed94d196ed92fb92f792f392ef92ed92e994cd9) else (0x34796c39511934393419507933d933b933994fd93379333932f94fb932d9695932b9727970394f794f5970d964f971b9)))) else (if k < 344 then (if k < 342 then (0x52f95299527961593759373936f969993699367936596979521951f9363936196139519935b935793539351934b95159) else (if k < 343 then (0x3b993b7969b93b593a593a393a1939d939b93999397939593939391938f938d938b93899387937f937d937b953793779) else (0x3ed93eb93e993e793e596c993d593d39553962593d1955193cd954f954d93c99541953f953d961f93c393c1953b93bb9))) else (if k < 346 then (if k < 345 then (0x59d9421941d9589965f95819417957b940f96f9957596a7940b940794039633940196e796cf957193fd93f993f793f59) else (0x20da209a207a205a203a201a1ffa1fda1fba1f9a5b99443963f95af971195ad95ab95a99437963d95a596fb942d942b9)) else (if k < 347 then (0x463a461a237a705a22da22ba229a227a225a457a5c1a223a221a21fa453a451a5bfa6e9a217a215a213a211a1e9a20fa) else (0x253a5d5a251a483a481a24fa47fa47da47ba24da479a6d9a475a473a471a24ba245a241a23da469a467a239a671a465a)))))
private def routeAt348x361 (k : Nat) : Nat := (if k < 354 then (if k < 351 then (if k < 349 then (0x289a285a5dfa647a27da27ba491a279a48fa717a275a5dba271a26fa26ba70ba269a267a25fa25da25ba259a257a255a) else (if k < 350 then (0x2c9a2c7a2c5a2c3a2c1a2bba4bfa2b7a2b5a4b7a6b7a4b1a6b5a6b3a4ada681a4aba5e3a2a1a4a9a295a293a28da28ba) else (0x5eda4d1a6eda685a2fba2f7a2f5a2f3a2f1a2eda2e9a4cda4cba2dfa2dda2dba2d9a2d7a2d5a2d3a2d1a2cfa2cda2cba))) else (if k < 352 then (0x323a4efa4eda4eba6bfa5ffa4e9a31fa31da31ba317a719a30da30ba4e5a309a4e1a307a305a303a2ffa64da5f7a4dda) else (if k < 353 then (0x509a341a507a505a60da503a60ba33ba339a4fda337a335a32fa4fba695a32ba651a703a70da64fa71ba4f1a693a325a) else (0x38ba389a387a37fa537a379a377a52fa529a375a371a369a367a365a697a521a51fa363a51da353a351a34ba513a343a)))) else (if k < 357 then (if k < 355 then (0x3c9a541a53fa53da3c3a3c1a3bda53ba61da3bba3b7a69ba3b5a6f1a3a3a3a1a39fa39da39ba399a395a393a391a38da) else (if k < 356 then (0x3f5a561a3f3a3efa3eda3eba3e9a3e7a3e5a557a3d7a6c9a3d5a3d3a553a625a3d1a3cfa551a3cda3cba54fa54da54ba) else (0x599a421a41da587a65fa415a57ba579a577a65da575a40da405a401a571a3fda6e5a6cda3fba56ba569a567a3f7a565a))) else (if k < 359 then (if k < 358 then (0x1e9b20fb20db20bb209b207b205b203b201b1ffb1fdb1fbb1f9b5b9a443a711a5aba5a9a431a6fba5a3a5a1a42da429a) else (0x251b483b47bb24db477b473b471b24bb243b241b469b5c9b239b465b6b1b225b5c1b6fdb451b5bfb217b215b213b211b)) else (if k < 360 then (0x4a9b67fb293b28db499b28bb27fb48fb48db717b277b5dbb26fb26db26bb70bb269b267b265b263b645b25fb25db253b) else (0x2d1b2cfb2cdb2cbb2c9b2c7b2c5b2c3b2c1b2bbb2b5b4bbb2adb6b7b2a9b4b5b2a5b4b1b6b5b6b3b681b4abb5e3b2a1b)))))
private def routeAt335x361 (k : Nat) : Nat := (if k < 348 then (routeAt335x348 k) else (routeAt348x361 k))
private def routeAt309x361 (k : Nat) : Nat := (if k < 335 then (routeAt309x335 k) else (routeAt335x361 k))
private def routeAt361x374 (k : Nat) : Nat := (if k < 367 then (if k < 364 then (if k < 362 then (0x4f3b329b70db4f1b327b31bb30bb4e5b307b303b2ffb4ddb5edb6edb2fbb2f5b2edb2dfb2ddb2dbb2d9b2d7b2d5b2d3b) else (if k < 363 then (0x697b521b51fb363b35bb351b34db6c3b509b60fb341b60bb33bb333b331b32fb4fbb32db695b32bb651b4f9b703b4f5b) else (0x3a5b3a1b39fb39db39bb399b397b395b393b38db38bb389b387b37fb537b379b377b52fb527b375b373b369b367b365b))) else (if k < 365 then (0x40db407b401b6e7b6cdb569b565b3e9b3e7b3e5b3d7b6c9b3d5b553b625b3d1b3cfb551b3cdb3cbb53db61fb3c3b3b7b) else (if k < 366 then (0x20bc209c207c205c203c201c1ffc1fdc1fbc1f9c443b43bb711b437b5a5b433b431b6fbb5a3b5a1b42db421b417b72db) else (0x6b1c22dc22bc229c227c225c669c457c5c1c223c455c221c21fc453c451c5bfc6e9c217c215c213c211c1e9c20fc20dc)))) else (if k < 370 then (if k < 368 then (0x479c6d9c477c475c473c471c24bc249c46fc245c243c241c23fc23dc469c467c5c9c239c671c465c463c461c237c705c) else (if k < 369 then (0x70bc67dc487c485c269c267c263c261c645c729c25fc25dc259c257c255c253c251c483c481c24fc47fc47dc47bc24dc) else (0x285c497c283c281c27fc495c5dfc493c647c27dc27bc491c279c48fc5ddc489c717c275c5dbc271c26fc26dc5d7c26bc))) else (if k < 372 then (if k < 371 then (0x2a1c29fc29dc4a9c4a7c72fc29bc4a5c299c297c67fc4a1c295c293c49fc49dc291c28fc28dc49bc499c28bc289c287c) else (0x2b5c2b3c4bdc4bbc4b9c2afc4b7c2adc2abc6b7c2a9c4b5c2a7c2a5c4b3c4b1c4afc2a3c6b5c6b3c4adc681c4abc5e3c)) else (if k < 373 then (0x2e9c4cdc4cbc2dfc2ddc2dbc2d9c2d7c2d5c2d3c2d1c2cfc2cdc2cbc2c9c2c7c2c5c2c3c2c1c2bbc725c2b9c4bfc2b7c) else (0x4e1c307c305c303c301c2ffc64dc4dfc5f9c5f7c4ddc5edc4d1c6edc685c2fbc4cfc2f7c2f5c2f3c2f1c2efc2edc2ebc)))))
private def routeAt374x387 (k : Nat) : Nat := (if k < 380 then (if k < 377 then (if k < 375 then (0x4f1c327c6e1c693c325c323c4efc4edc4ebc601c321c5ffc4e9c31fc31dc31bc319c317c719c30dc30bc4e5c309c4e3c) else (if k < 376 then (0x33dc33bc339c4fdc337c335c333c331c607c32fc32dc695c32bc651c4f9c6c1c703c4f7c4f5c4f3c329c70dc64fc71bc) else (0x351c34fc34dc515c513c349c347c6c3c611c345c50fc50dc50bc343c653c509c60fc341c507c505c60dc503c60bc609c))) else (if k < 378 then (0x375c373c525c371c36fc36dc523c369c365c697c521c51fc363c361c613c51dc51bc519c35bc359c517c357c355c353c) else (if k < 379 then (0x39dc39bc399c397c395c393c391c38fc38dc38bc389c387c37fc37bc537c379c377c535c533c52fc52bc529c527c615c) else (0x3cbc54fc54bc3c9c541c53fc53dc61fc3c3c3c1c3bfc3bdc53bc61dc3bbc3b9c3b7c69dc3b5c6f1c3a5c3a3c3a1c39fc)))) else (if k < 383 then (if k < 381 then (0x567c3f7c565c3f5c561c3f3c3f1c3efc3edc3ebc3e9c3e7c3e5c3d7c6c9c3d5c3d3c555c553c625c3d1c3cfc551c3cdc) else (if k < 382 then (0x635c40bc409c407c405c403c633c65bc401c6e7c3ffc6d1c6cfc571c56fc3fdc6e5c56dc6cdc631c3fbc3f9c56bc569c) else (0x591c58fc58dc41bc419c58bc589c587c65fc583c581c417c57dc415c57bc579c577c65dc411c40fc575c6a9c6a7c40dc))) else (if k < 385 then (if k < 384 then (0x437c63dc435c5a5c433c431c42fc6fbc5a3c5a1c42dc42bc59fc429c59dc59bc599c597c595c63bc423c421c41fc41dc) else (0x20bd209d207d205d203d201d1ffd1fdd1fbd1f9d5b9c709c5b7c5b5c443c5b3c43dc5b1c63fc5afc711c5adc5abc5a9c)) else (if k < 386 then (0x253d5d5d251d483d47dd47bd24bd241d23fd467d5c9d239d671d465d6b1d225d5c1d453d217d215d213d1e9d20fd20dd) else (0x67fd293d28fd28dd499d28bd287d285d27fd5dfd27bd717d5dbd271d26fd26dd26bd70bd269d267d265d263d259d255d)))))
private def routeAt361x387 (k : Nat) : Nat := (if k < 374 then (routeAt361x374 k) else (routeAt374x387 k))
private def routeAt387x400 (k : Nat) : Nat := (if k < 393 then (if k < 390 then (if k < 388 then (0x2c5d2c3d2c1d2bbd72bd725d2b5d2b3d4bbd4b7d2abd2a9d2a5d4b1d6b5d6b3d4add681d4abd5e3d2a1d4a9d29bd297d) else (if k < 389 then (0x31dd31bd317d30bd4e5d303d2ffd4dfd2fbd2f3d4cdd2dfd2ddd2dbd2d9d2d7d2d5d2d3d2d1d2cfd2cdd2cbd2c9d2c7d) else (0x357d355d351d513d511d343d60dd60bd33bd4fdd32fd4fbd32dd32bd651d4f9d4f7d4f5d329d71bd4f1d693d323d4edd))) else (if k < 391 then (0x393d38dd38bd389d387d37fd37dd537d379d377d529d615d375d373d371d36fd523d369d367d365d697d521d51fd363d) else (if k < 392 then (0x3e9d3e7d6c9d3d5d3d3d553d625d3d1d3cfd551d3cdd54fd54dd54bd3c9d541d53dd3c3d3a3d39fd39dd39bd399d395d) else (0x443d5afd5abd5a3d42dd59dd421d58dd583d417d40fd6f9d40bd65bd401d3fdd6cdd3f9d3f7d565d3f5d561d3f3d3efd)))) else (if k < 396 then (if k < 394 then (0x241e239e465e6b1e225e5c1e21fe217e215e213e211e1e9e20fe20de20be209e207e205e201e1ffe1fde1fbe1f9e5b5d) else (if k < 395 then (0x275e5dbe26fe26de5d9e26be70be67de269e265e263e25fe25de25be255e253e5d5e251e483e477e473e471e24be243e) else (0x4b1e4afe6b5e6b3e4ade681e4abe2a1e29be67fe293e49de291e28fe28de49be27fe647e27be491e48fe48de717e277e))) else (if k < 398 then (if k < 397 then (0x2d5e2d3e2cfe2cde2cbe2c9e2c7e2c5e2c3e2bbe725e4bfe2b5e2b3e4bde4bbe4b9e4b7e2ade6b7e2a9e2a7e2a5e4b3e) else (0x693e4efe601e6bfe31de31be30be309e4e3e305e303e2ffe64de4dfe4d1e6ede2fbe2f7e2ede2dfe2dde2dbe2d9e2d7e)) else (if k < 399 then (0x347e6c3e511e343e507e60de60be335e333e331e607e32fe4fbe695e32be727e4f9e703e4f5e329e70de64fe71be327e) else (0x389e387e37fe37de537e377e52fe529e527e375e373e36fe369e367e365e697e521e51fe363e51de35be353e351e513e)))))
private def routeAt400x413 (k : Nat) : Nat := (if k < 406 then (if k < 403 then (if k < 401 then (0x625e3d1e3cfe551e3cde3cbe54be3c9e53de61fe3c3e3bde53be3b7e3b5e6f1e3a1e39fe39de399e397e395e393e38de) else (if k < 402 then (0x42be59de421e419e411e6a7e40be407e633e401e6d1e3f9e569e3f7e565e3f3e3ebe3e9e3e7e3e5e6c9e3d3e553e627e) else (0x217f215f213f211f1e9f20ff20df20bf209f207f205f203f201f1fff1fdf445f1e7f1e5f443e439e63fe5afe433e42de))) else (if k < 404 then (0x45df45bf459f231f1edf6adf22ff667f665f5bdf5bbf663f21df44ff661f44df21bf44bf643f1ebf219f449f641f447f) else (if k < 405 then (0x5d1f46df5cff679f6ebf247f6d7f46bf5cdf6d5f6d3f5cbf677f675f673f5c7f5c5f66ff66df66bf45ff235f233f6aff) else (0x2bdf2b5f4bdf2b1f2abf2a9f4b3f2a1f29bf299f5e1f4a1f293f287f27ff48bf277f273f5d7f26bf269f261f5d3f67bf)))) else (if k < 409 then (if k < 407 then (0x5e5f2e7f1f3f1f1f2e5f4c3f2e3f4c1f731f2dff2ddf2d9f2d7f2d5f2d3f2d1f2cff2cdf2cbf2c9f2c7f2c3f1eff2bff) else (if k < 408 then (0x6bdf5f5f4dbf6fff64bf4d9f687f4d7f1f7f1f5f6bbf5f3f5f1f4d5f4d3f2fdf649f5eff4c9f5ebf6b9f683f5e7f4c7f) else (0x517f351f345f343f33ff501f32ff32bf6c1f691f6dff315f5fdf313f6ddf6dbf311f707f68df68bf5fbf30ff4e7f689f))) else (if k < 411 then (if k < 410 then (0x3a7f617f655f3a5f3a3f39ff39df39bf397f393f391f38ff38df389f385f383f381f377f535f531f36df363f35ff35df) else (0x623f6c7f3c7f549f6f3f547f6c5f3c5f545f621f69ff543f3b3f61bf70ff659f3aff3adf3abf539f657f733f3a9f619f)) else (if k < 412 then (0x637f413f407f401f6f7f3e3f3e1f3dff55ff55df6a5f3ddf55bf6a3f62bf3dbf629f559f3d9f6a1f6cbf715f6f5f6e3f) else (0x73e073c073a0738073607340443f43ff43bf42df427f425f595f421f587f417f)))))
private def routeAt387x413 (k : Nat) : Nat := (if k < 400 then (routeAt387x400 k) else (routeAt400x413 k))
private def routeAt361x413 (k : Nat) : Nat := (if k < 387 then (routeAt361x387 k) else (routeAt387x413 k))
private def routeAt309x413 (k : Nat) : Nat := (if k < 361 then (routeAt309x361 k) else (routeAt361x413 k))
private def routeAt206x413 (k : Nat) : Nat := (if k < 309 then (routeAt206x309 k) else (routeAt309x413 k))
private def routeAt0x413 (k : Nat) : Nat := (if k < 206 then (routeAt0x206 k) else (routeAt206x413 k))
private def route (k : Nat) : Nat := (routeAt0x413 k)
private def entry (i : Nat) : Guaranteed :=
  let k := ((route (i/24)) >>> (16*(i%24))) % 65536
  kind (k/32) (k%32)
private def routeOK (i : Nat) : Bool :=
  if i < 9904 then (entry i).mask == get i else true
private def scan (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => p lo
  | n+1 => scan p lo n && scan p (lo+2^n) n
private theorem fromScan (p : Nat → Bool) (lo n : Nat) (ok : scan p lo n = true) :
    span (fun i => p i = true) lo n := by
  induction n generalizing lo with
  | zero => exact ok
  | succ n ih =>
    change (scan p lo n && scan p (lo+2^n) n) = true at ok
    simp only [Bool.and_eq_true] at ok
    exact ⟨ih _ ok.1,ih _ ok.2⟩
private theorem pad (lo n : Nat) (h : 9904 ≤ lo) : span (fun i => routeOK i = true) lo n := by
  induction n generalizing lo with
  | zero => simp [span,routeOK,Nat.not_lt_of_ge h]
  | succ n ih => exact ⟨ih _ h,ih _ (Nat.le_trans h (Nat.le_add_right lo _))⟩
private theorem b0 : span (fun i => routeOK i = true) 0 5 := fromScan routeOK 0 5 (by decide +kernel)
private theorem b32 : span (fun i => routeOK i = true) 32 5 := fromScan routeOK 32 5 (by decide +kernel)
private theorem b64 : span (fun i => routeOK i = true) 64 5 := fromScan routeOK 64 5 (by decide +kernel)
private theorem b96 : span (fun i => routeOK i = true) 96 5 := fromScan routeOK 96 5 (by decide +kernel)
private theorem b128 : span (fun i => routeOK i = true) 128 5 := fromScan routeOK 128 5 (by decide +kernel)
private theorem b160 : span (fun i => routeOK i = true) 160 5 := fromScan routeOK 160 5 (by decide +kernel)
private theorem b192 : span (fun i => routeOK i = true) 192 5 := fromScan routeOK 192 5 (by decide +kernel)
private theorem b224 : span (fun i => routeOK i = true) 224 5 := fromScan routeOK 224 5 (by decide +kernel)
private theorem b256 : span (fun i => routeOK i = true) 256 5 := fromScan routeOK 256 5 (by decide +kernel)
private theorem b288 : span (fun i => routeOK i = true) 288 5 := fromScan routeOK 288 5 (by decide +kernel)
private theorem b320 : span (fun i => routeOK i = true) 320 5 := fromScan routeOK 320 5 (by decide +kernel)
private theorem b352 : span (fun i => routeOK i = true) 352 5 := fromScan routeOK 352 5 (by decide +kernel)
private theorem b384 : span (fun i => routeOK i = true) 384 5 := fromScan routeOK 384 5 (by decide +kernel)
private theorem b416 : span (fun i => routeOK i = true) 416 5 := fromScan routeOK 416 5 (by decide +kernel)
private theorem b448 : span (fun i => routeOK i = true) 448 5 := fromScan routeOK 448 5 (by decide +kernel)
private theorem b480 : span (fun i => routeOK i = true) 480 5 := fromScan routeOK 480 5 (by decide +kernel)
private theorem b512 : span (fun i => routeOK i = true) 512 5 := fromScan routeOK 512 5 (by decide +kernel)
private theorem b544 : span (fun i => routeOK i = true) 544 5 := fromScan routeOK 544 5 (by decide +kernel)
private theorem b576 : span (fun i => routeOK i = true) 576 5 := fromScan routeOK 576 5 (by decide +kernel)
private theorem b608 : span (fun i => routeOK i = true) 608 5 := fromScan routeOK 608 5 (by decide +kernel)
private theorem b640 : span (fun i => routeOK i = true) 640 5 := fromScan routeOK 640 5 (by decide +kernel)
private theorem b672 : span (fun i => routeOK i = true) 672 5 := fromScan routeOK 672 5 (by decide +kernel)
private theorem b704 : span (fun i => routeOK i = true) 704 5 := fromScan routeOK 704 5 (by decide +kernel)
private theorem b736 : span (fun i => routeOK i = true) 736 5 := fromScan routeOK 736 5 (by decide +kernel)
private theorem b768 : span (fun i => routeOK i = true) 768 5 := fromScan routeOK 768 5 (by decide +kernel)
private theorem b800 : span (fun i => routeOK i = true) 800 5 := fromScan routeOK 800 5 (by decide +kernel)
private theorem b832 : span (fun i => routeOK i = true) 832 5 := fromScan routeOK 832 5 (by decide +kernel)
private theorem b864 : span (fun i => routeOK i = true) 864 5 := fromScan routeOK 864 5 (by decide +kernel)
private theorem b896 : span (fun i => routeOK i = true) 896 5 := fromScan routeOK 896 5 (by decide +kernel)
private theorem b928 : span (fun i => routeOK i = true) 928 5 := fromScan routeOK 928 5 (by decide +kernel)
private theorem b960 : span (fun i => routeOK i = true) 960 5 := fromScan routeOK 960 5 (by decide +kernel)
private theorem b992 : span (fun i => routeOK i = true) 992 5 := fromScan routeOK 992 5 (by decide +kernel)
private theorem b1024 : span (fun i => routeOK i = true) 1024 5 := fromScan routeOK 1024 5 (by decide +kernel)
private theorem b1056 : span (fun i => routeOK i = true) 1056 5 := fromScan routeOK 1056 5 (by decide +kernel)
private theorem b1088 : span (fun i => routeOK i = true) 1088 5 := fromScan routeOK 1088 5 (by decide +kernel)
private theorem b1120 : span (fun i => routeOK i = true) 1120 5 := fromScan routeOK 1120 5 (by decide +kernel)
private theorem b1152 : span (fun i => routeOK i = true) 1152 5 := fromScan routeOK 1152 5 (by decide +kernel)
private theorem b1184 : span (fun i => routeOK i = true) 1184 5 := fromScan routeOK 1184 5 (by decide +kernel)
private theorem b1216 : span (fun i => routeOK i = true) 1216 5 := fromScan routeOK 1216 5 (by decide +kernel)
private theorem b1248 : span (fun i => routeOK i = true) 1248 5 := fromScan routeOK 1248 5 (by decide +kernel)
private theorem b1280 : span (fun i => routeOK i = true) 1280 5 := fromScan routeOK 1280 5 (by decide +kernel)
private theorem b1312 : span (fun i => routeOK i = true) 1312 5 := fromScan routeOK 1312 5 (by decide +kernel)
private theorem b1344 : span (fun i => routeOK i = true) 1344 5 := fromScan routeOK 1344 5 (by decide +kernel)
private theorem b1376 : span (fun i => routeOK i = true) 1376 5 := fromScan routeOK 1376 5 (by decide +kernel)
private theorem b1408 : span (fun i => routeOK i = true) 1408 5 := fromScan routeOK 1408 5 (by decide +kernel)
private theorem b1440 : span (fun i => routeOK i = true) 1440 5 := fromScan routeOK 1440 5 (by decide +kernel)
private theorem b1472 : span (fun i => routeOK i = true) 1472 5 := fromScan routeOK 1472 5 (by decide +kernel)
private theorem b1504 : span (fun i => routeOK i = true) 1504 5 := fromScan routeOK 1504 5 (by decide +kernel)
private theorem b1536 : span (fun i => routeOK i = true) 1536 5 := fromScan routeOK 1536 5 (by decide +kernel)
private theorem b1568 : span (fun i => routeOK i = true) 1568 5 := fromScan routeOK 1568 5 (by decide +kernel)
private theorem b1600 : span (fun i => routeOK i = true) 1600 5 := fromScan routeOK 1600 5 (by decide +kernel)
private theorem b1632 : span (fun i => routeOK i = true) 1632 5 := fromScan routeOK 1632 5 (by decide +kernel)
private theorem b1664 : span (fun i => routeOK i = true) 1664 5 := fromScan routeOK 1664 5 (by decide +kernel)
private theorem b1696 : span (fun i => routeOK i = true) 1696 5 := fromScan routeOK 1696 5 (by decide +kernel)
private theorem b1728 : span (fun i => routeOK i = true) 1728 5 := fromScan routeOK 1728 5 (by decide +kernel)
private theorem b1760 : span (fun i => routeOK i = true) 1760 5 := fromScan routeOK 1760 5 (by decide +kernel)
private theorem b1792 : span (fun i => routeOK i = true) 1792 5 := fromScan routeOK 1792 5 (by decide +kernel)
private theorem b1824 : span (fun i => routeOK i = true) 1824 5 := fromScan routeOK 1824 5 (by decide +kernel)
private theorem b1856 : span (fun i => routeOK i = true) 1856 5 := fromScan routeOK 1856 5 (by decide +kernel)
private theorem b1888 : span (fun i => routeOK i = true) 1888 5 := fromScan routeOK 1888 5 (by decide +kernel)
private theorem b1920 : span (fun i => routeOK i = true) 1920 5 := fromScan routeOK 1920 5 (by decide +kernel)
private theorem b1952 : span (fun i => routeOK i = true) 1952 5 := fromScan routeOK 1952 5 (by decide +kernel)
private theorem b1984 : span (fun i => routeOK i = true) 1984 5 := fromScan routeOK 1984 5 (by decide +kernel)
private theorem b2016 : span (fun i => routeOK i = true) 2016 5 := fromScan routeOK 2016 5 (by decide +kernel)
private theorem b2048 : span (fun i => routeOK i = true) 2048 5 := fromScan routeOK 2048 5 (by decide +kernel)
private theorem b2080 : span (fun i => routeOK i = true) 2080 5 := fromScan routeOK 2080 5 (by decide +kernel)
private theorem b2112 : span (fun i => routeOK i = true) 2112 5 := fromScan routeOK 2112 5 (by decide +kernel)
private theorem b2144 : span (fun i => routeOK i = true) 2144 5 := fromScan routeOK 2144 5 (by decide +kernel)
private theorem b2176 : span (fun i => routeOK i = true) 2176 5 := fromScan routeOK 2176 5 (by decide +kernel)
private theorem b2208 : span (fun i => routeOK i = true) 2208 5 := fromScan routeOK 2208 5 (by decide +kernel)
private theorem b2240 : span (fun i => routeOK i = true) 2240 5 := fromScan routeOK 2240 5 (by decide +kernel)
private theorem b2272 : span (fun i => routeOK i = true) 2272 5 := fromScan routeOK 2272 5 (by decide +kernel)
private theorem b2304 : span (fun i => routeOK i = true) 2304 5 := fromScan routeOK 2304 5 (by decide +kernel)
private theorem b2336 : span (fun i => routeOK i = true) 2336 5 := fromScan routeOK 2336 5 (by decide +kernel)
private theorem b2368 : span (fun i => routeOK i = true) 2368 5 := fromScan routeOK 2368 5 (by decide +kernel)
private theorem b2400 : span (fun i => routeOK i = true) 2400 5 := fromScan routeOK 2400 5 (by decide +kernel)
private theorem b2432 : span (fun i => routeOK i = true) 2432 5 := fromScan routeOK 2432 5 (by decide +kernel)
private theorem b2464 : span (fun i => routeOK i = true) 2464 5 := fromScan routeOK 2464 5 (by decide +kernel)
private theorem b2496 : span (fun i => routeOK i = true) 2496 5 := fromScan routeOK 2496 5 (by decide +kernel)
private theorem b2528 : span (fun i => routeOK i = true) 2528 5 := fromScan routeOK 2528 5 (by decide +kernel)
private theorem b2560 : span (fun i => routeOK i = true) 2560 5 := fromScan routeOK 2560 5 (by decide +kernel)
private theorem b2592 : span (fun i => routeOK i = true) 2592 5 := fromScan routeOK 2592 5 (by decide +kernel)
private theorem b2624 : span (fun i => routeOK i = true) 2624 5 := fromScan routeOK 2624 5 (by decide +kernel)
private theorem b2656 : span (fun i => routeOK i = true) 2656 5 := fromScan routeOK 2656 5 (by decide +kernel)
private theorem b2688 : span (fun i => routeOK i = true) 2688 5 := fromScan routeOK 2688 5 (by decide +kernel)
private theorem b2720 : span (fun i => routeOK i = true) 2720 5 := fromScan routeOK 2720 5 (by decide +kernel)
private theorem b2752 : span (fun i => routeOK i = true) 2752 5 := fromScan routeOK 2752 5 (by decide +kernel)
private theorem b2784 : span (fun i => routeOK i = true) 2784 5 := fromScan routeOK 2784 5 (by decide +kernel)
private theorem b2816 : span (fun i => routeOK i = true) 2816 5 := fromScan routeOK 2816 5 (by decide +kernel)
private theorem b2848 : span (fun i => routeOK i = true) 2848 5 := fromScan routeOK 2848 5 (by decide +kernel)
private theorem b2880 : span (fun i => routeOK i = true) 2880 5 := fromScan routeOK 2880 5 (by decide +kernel)
private theorem b2912 : span (fun i => routeOK i = true) 2912 5 := fromScan routeOK 2912 5 (by decide +kernel)
private theorem b2944 : span (fun i => routeOK i = true) 2944 5 := fromScan routeOK 2944 5 (by decide +kernel)
private theorem b2976 : span (fun i => routeOK i = true) 2976 5 := fromScan routeOK 2976 5 (by decide +kernel)
private theorem b3008 : span (fun i => routeOK i = true) 3008 5 := fromScan routeOK 3008 5 (by decide +kernel)
private theorem b3040 : span (fun i => routeOK i = true) 3040 5 := fromScan routeOK 3040 5 (by decide +kernel)
private theorem b3072 : span (fun i => routeOK i = true) 3072 5 := fromScan routeOK 3072 5 (by decide +kernel)
private theorem b3104 : span (fun i => routeOK i = true) 3104 5 := fromScan routeOK 3104 5 (by decide +kernel)
private theorem b3136 : span (fun i => routeOK i = true) 3136 5 := fromScan routeOK 3136 5 (by decide +kernel)
private theorem b3168 : span (fun i => routeOK i = true) 3168 5 := fromScan routeOK 3168 5 (by decide +kernel)
private theorem b3200 : span (fun i => routeOK i = true) 3200 5 := fromScan routeOK 3200 5 (by decide +kernel)
private theorem b3232 : span (fun i => routeOK i = true) 3232 5 := fromScan routeOK 3232 5 (by decide +kernel)
private theorem b3264 : span (fun i => routeOK i = true) 3264 5 := fromScan routeOK 3264 5 (by decide +kernel)
private theorem b3296 : span (fun i => routeOK i = true) 3296 5 := fromScan routeOK 3296 5 (by decide +kernel)
private theorem b3328 : span (fun i => routeOK i = true) 3328 5 := fromScan routeOK 3328 5 (by decide +kernel)
private theorem b3360 : span (fun i => routeOK i = true) 3360 5 := fromScan routeOK 3360 5 (by decide +kernel)
private theorem b3392 : span (fun i => routeOK i = true) 3392 5 := fromScan routeOK 3392 5 (by decide +kernel)
private theorem b3424 : span (fun i => routeOK i = true) 3424 5 := fromScan routeOK 3424 5 (by decide +kernel)
private theorem b3456 : span (fun i => routeOK i = true) 3456 5 := fromScan routeOK 3456 5 (by decide +kernel)
private theorem b3488 : span (fun i => routeOK i = true) 3488 5 := fromScan routeOK 3488 5 (by decide +kernel)
private theorem b3520 : span (fun i => routeOK i = true) 3520 5 := fromScan routeOK 3520 5 (by decide +kernel)
private theorem b3552 : span (fun i => routeOK i = true) 3552 5 := fromScan routeOK 3552 5 (by decide +kernel)
private theorem b3584 : span (fun i => routeOK i = true) 3584 5 := fromScan routeOK 3584 5 (by decide +kernel)
private theorem b3616 : span (fun i => routeOK i = true) 3616 5 := fromScan routeOK 3616 5 (by decide +kernel)
private theorem b3648 : span (fun i => routeOK i = true) 3648 5 := fromScan routeOK 3648 5 (by decide +kernel)
private theorem b3680 : span (fun i => routeOK i = true) 3680 5 := fromScan routeOK 3680 5 (by decide +kernel)
private theorem b3712 : span (fun i => routeOK i = true) 3712 5 := fromScan routeOK 3712 5 (by decide +kernel)
private theorem b3744 : span (fun i => routeOK i = true) 3744 5 := fromScan routeOK 3744 5 (by decide +kernel)
private theorem b3776 : span (fun i => routeOK i = true) 3776 5 := fromScan routeOK 3776 5 (by decide +kernel)
private theorem b3808 : span (fun i => routeOK i = true) 3808 5 := fromScan routeOK 3808 5 (by decide +kernel)
private theorem b3840 : span (fun i => routeOK i = true) 3840 5 := fromScan routeOK 3840 5 (by decide +kernel)
private theorem b3872 : span (fun i => routeOK i = true) 3872 5 := fromScan routeOK 3872 5 (by decide +kernel)
private theorem b3904 : span (fun i => routeOK i = true) 3904 5 := fromScan routeOK 3904 5 (by decide +kernel)
private theorem b3936 : span (fun i => routeOK i = true) 3936 5 := fromScan routeOK 3936 5 (by decide +kernel)
private theorem b3968 : span (fun i => routeOK i = true) 3968 5 := fromScan routeOK 3968 5 (by decide +kernel)
private theorem b4000 : span (fun i => routeOK i = true) 4000 5 := fromScan routeOK 4000 5 (by decide +kernel)
private theorem b4032 : span (fun i => routeOK i = true) 4032 5 := fromScan routeOK 4032 5 (by decide +kernel)
private theorem b4064 : span (fun i => routeOK i = true) 4064 5 := fromScan routeOK 4064 5 (by decide +kernel)
private theorem b4096 : span (fun i => routeOK i = true) 4096 5 := fromScan routeOK 4096 5 (by decide +kernel)
private theorem b4128 : span (fun i => routeOK i = true) 4128 5 := fromScan routeOK 4128 5 (by decide +kernel)
private theorem b4160 : span (fun i => routeOK i = true) 4160 5 := fromScan routeOK 4160 5 (by decide +kernel)
private theorem b4192 : span (fun i => routeOK i = true) 4192 5 := fromScan routeOK 4192 5 (by decide +kernel)
private theorem b4224 : span (fun i => routeOK i = true) 4224 5 := fromScan routeOK 4224 5 (by decide +kernel)
private theorem b4256 : span (fun i => routeOK i = true) 4256 5 := fromScan routeOK 4256 5 (by decide +kernel)
private theorem b4288 : span (fun i => routeOK i = true) 4288 5 := fromScan routeOK 4288 5 (by decide +kernel)
private theorem b4320 : span (fun i => routeOK i = true) 4320 5 := fromScan routeOK 4320 5 (by decide +kernel)
private theorem b4352 : span (fun i => routeOK i = true) 4352 5 := fromScan routeOK 4352 5 (by decide +kernel)
private theorem b4384 : span (fun i => routeOK i = true) 4384 5 := fromScan routeOK 4384 5 (by decide +kernel)
private theorem b4416 : span (fun i => routeOK i = true) 4416 5 := fromScan routeOK 4416 5 (by decide +kernel)
private theorem b4448 : span (fun i => routeOK i = true) 4448 5 := fromScan routeOK 4448 5 (by decide +kernel)
private theorem b4480 : span (fun i => routeOK i = true) 4480 5 := fromScan routeOK 4480 5 (by decide +kernel)
private theorem b4512 : span (fun i => routeOK i = true) 4512 5 := fromScan routeOK 4512 5 (by decide +kernel)
private theorem b4544 : span (fun i => routeOK i = true) 4544 5 := fromScan routeOK 4544 5 (by decide +kernel)
private theorem b4576 : span (fun i => routeOK i = true) 4576 5 := fromScan routeOK 4576 5 (by decide +kernel)
private theorem b4608 : span (fun i => routeOK i = true) 4608 5 := fromScan routeOK 4608 5 (by decide +kernel)
private theorem b4640 : span (fun i => routeOK i = true) 4640 5 := fromScan routeOK 4640 5 (by decide +kernel)
private theorem b4672 : span (fun i => routeOK i = true) 4672 5 := fromScan routeOK 4672 5 (by decide +kernel)
private theorem b4704 : span (fun i => routeOK i = true) 4704 5 := fromScan routeOK 4704 5 (by decide +kernel)
private theorem b4736 : span (fun i => routeOK i = true) 4736 5 := fromScan routeOK 4736 5 (by decide +kernel)
private theorem b4768 : span (fun i => routeOK i = true) 4768 5 := fromScan routeOK 4768 5 (by decide +kernel)
private theorem b4800 : span (fun i => routeOK i = true) 4800 5 := fromScan routeOK 4800 5 (by decide +kernel)
private theorem b4832 : span (fun i => routeOK i = true) 4832 5 := fromScan routeOK 4832 5 (by decide +kernel)
private theorem b4864 : span (fun i => routeOK i = true) 4864 5 := fromScan routeOK 4864 5 (by decide +kernel)
private theorem b4896 : span (fun i => routeOK i = true) 4896 5 := fromScan routeOK 4896 5 (by decide +kernel)
private theorem b4928 : span (fun i => routeOK i = true) 4928 5 := fromScan routeOK 4928 5 (by decide +kernel)
private theorem b4960 : span (fun i => routeOK i = true) 4960 5 := fromScan routeOK 4960 5 (by decide +kernel)
private theorem b4992 : span (fun i => routeOK i = true) 4992 5 := fromScan routeOK 4992 5 (by decide +kernel)
private theorem b5024 : span (fun i => routeOK i = true) 5024 5 := fromScan routeOK 5024 5 (by decide +kernel)
private theorem b5056 : span (fun i => routeOK i = true) 5056 5 := fromScan routeOK 5056 5 (by decide +kernel)
private theorem b5088 : span (fun i => routeOK i = true) 5088 5 := fromScan routeOK 5088 5 (by decide +kernel)
private theorem b5120 : span (fun i => routeOK i = true) 5120 5 := fromScan routeOK 5120 5 (by decide +kernel)
private theorem b5152 : span (fun i => routeOK i = true) 5152 5 := fromScan routeOK 5152 5 (by decide +kernel)
private theorem b5184 : span (fun i => routeOK i = true) 5184 5 := fromScan routeOK 5184 5 (by decide +kernel)
private theorem b5216 : span (fun i => routeOK i = true) 5216 5 := fromScan routeOK 5216 5 (by decide +kernel)
private theorem b5248 : span (fun i => routeOK i = true) 5248 5 := fromScan routeOK 5248 5 (by decide +kernel)
private theorem b5280 : span (fun i => routeOK i = true) 5280 5 := fromScan routeOK 5280 5 (by decide +kernel)
private theorem b5312 : span (fun i => routeOK i = true) 5312 5 := fromScan routeOK 5312 5 (by decide +kernel)
private theorem b5344 : span (fun i => routeOK i = true) 5344 5 := fromScan routeOK 5344 5 (by decide +kernel)
private theorem b5376 : span (fun i => routeOK i = true) 5376 5 := fromScan routeOK 5376 5 (by decide +kernel)
private theorem b5408 : span (fun i => routeOK i = true) 5408 5 := fromScan routeOK 5408 5 (by decide +kernel)
private theorem b5440 : span (fun i => routeOK i = true) 5440 5 := fromScan routeOK 5440 5 (by decide +kernel)
private theorem b5472 : span (fun i => routeOK i = true) 5472 5 := fromScan routeOK 5472 5 (by decide +kernel)
private theorem b5504 : span (fun i => routeOK i = true) 5504 5 := fromScan routeOK 5504 5 (by decide +kernel)
private theorem b5536 : span (fun i => routeOK i = true) 5536 5 := fromScan routeOK 5536 5 (by decide +kernel)
private theorem b5568 : span (fun i => routeOK i = true) 5568 5 := fromScan routeOK 5568 5 (by decide +kernel)
private theorem b5600 : span (fun i => routeOK i = true) 5600 5 := fromScan routeOK 5600 5 (by decide +kernel)
private theorem b5632 : span (fun i => routeOK i = true) 5632 5 := fromScan routeOK 5632 5 (by decide +kernel)
private theorem b5664 : span (fun i => routeOK i = true) 5664 5 := fromScan routeOK 5664 5 (by decide +kernel)
private theorem b5696 : span (fun i => routeOK i = true) 5696 5 := fromScan routeOK 5696 5 (by decide +kernel)
private theorem b5728 : span (fun i => routeOK i = true) 5728 5 := fromScan routeOK 5728 5 (by decide +kernel)
private theorem b5760 : span (fun i => routeOK i = true) 5760 5 := fromScan routeOK 5760 5 (by decide +kernel)
private theorem b5792 : span (fun i => routeOK i = true) 5792 5 := fromScan routeOK 5792 5 (by decide +kernel)
private theorem b5824 : span (fun i => routeOK i = true) 5824 5 := fromScan routeOK 5824 5 (by decide +kernel)
private theorem b5856 : span (fun i => routeOK i = true) 5856 5 := fromScan routeOK 5856 5 (by decide +kernel)
private theorem b5888 : span (fun i => routeOK i = true) 5888 5 := fromScan routeOK 5888 5 (by decide +kernel)
private theorem b5920 : span (fun i => routeOK i = true) 5920 5 := fromScan routeOK 5920 5 (by decide +kernel)
private theorem b5952 : span (fun i => routeOK i = true) 5952 5 := fromScan routeOK 5952 5 (by decide +kernel)
private theorem b5984 : span (fun i => routeOK i = true) 5984 5 := fromScan routeOK 5984 5 (by decide +kernel)
private theorem b6016 : span (fun i => routeOK i = true) 6016 5 := fromScan routeOK 6016 5 (by decide +kernel)
private theorem b6048 : span (fun i => routeOK i = true) 6048 5 := fromScan routeOK 6048 5 (by decide +kernel)
private theorem b6080 : span (fun i => routeOK i = true) 6080 5 := fromScan routeOK 6080 5 (by decide +kernel)
private theorem b6112 : span (fun i => routeOK i = true) 6112 5 := fromScan routeOK 6112 5 (by decide +kernel)
private theorem b6144 : span (fun i => routeOK i = true) 6144 5 := fromScan routeOK 6144 5 (by decide +kernel)
private theorem b6176 : span (fun i => routeOK i = true) 6176 5 := fromScan routeOK 6176 5 (by decide +kernel)
private theorem b6208 : span (fun i => routeOK i = true) 6208 5 := fromScan routeOK 6208 5 (by decide +kernel)
private theorem b6240 : span (fun i => routeOK i = true) 6240 5 := fromScan routeOK 6240 5 (by decide +kernel)
private theorem b6272 : span (fun i => routeOK i = true) 6272 5 := fromScan routeOK 6272 5 (by decide +kernel)
private theorem b6304 : span (fun i => routeOK i = true) 6304 5 := fromScan routeOK 6304 5 (by decide +kernel)
private theorem b6336 : span (fun i => routeOK i = true) 6336 5 := fromScan routeOK 6336 5 (by decide +kernel)
private theorem b6368 : span (fun i => routeOK i = true) 6368 5 := fromScan routeOK 6368 5 (by decide +kernel)
private theorem b6400 : span (fun i => routeOK i = true) 6400 5 := fromScan routeOK 6400 5 (by decide +kernel)
private theorem b6432 : span (fun i => routeOK i = true) 6432 5 := fromScan routeOK 6432 5 (by decide +kernel)
private theorem b6464 : span (fun i => routeOK i = true) 6464 5 := fromScan routeOK 6464 5 (by decide +kernel)
private theorem b6496 : span (fun i => routeOK i = true) 6496 5 := fromScan routeOK 6496 5 (by decide +kernel)
private theorem b6528 : span (fun i => routeOK i = true) 6528 5 := fromScan routeOK 6528 5 (by decide +kernel)
private theorem b6560 : span (fun i => routeOK i = true) 6560 5 := fromScan routeOK 6560 5 (by decide +kernel)
private theorem b6592 : span (fun i => routeOK i = true) 6592 5 := fromScan routeOK 6592 5 (by decide +kernel)
private theorem b6624 : span (fun i => routeOK i = true) 6624 5 := fromScan routeOK 6624 5 (by decide +kernel)
private theorem b6656 : span (fun i => routeOK i = true) 6656 5 := fromScan routeOK 6656 5 (by decide +kernel)
private theorem b6688 : span (fun i => routeOK i = true) 6688 5 := fromScan routeOK 6688 5 (by decide +kernel)
private theorem b6720 : span (fun i => routeOK i = true) 6720 5 := fromScan routeOK 6720 5 (by decide +kernel)
private theorem b6752 : span (fun i => routeOK i = true) 6752 5 := fromScan routeOK 6752 5 (by decide +kernel)
private theorem b6784 : span (fun i => routeOK i = true) 6784 5 := fromScan routeOK 6784 5 (by decide +kernel)
private theorem b6816 : span (fun i => routeOK i = true) 6816 5 := fromScan routeOK 6816 5 (by decide +kernel)
private theorem b6848 : span (fun i => routeOK i = true) 6848 5 := fromScan routeOK 6848 5 (by decide +kernel)
private theorem b6880 : span (fun i => routeOK i = true) 6880 5 := fromScan routeOK 6880 5 (by decide +kernel)
private theorem b6912 : span (fun i => routeOK i = true) 6912 5 := fromScan routeOK 6912 5 (by decide +kernel)
private theorem b6944 : span (fun i => routeOK i = true) 6944 5 := fromScan routeOK 6944 5 (by decide +kernel)
private theorem b6976 : span (fun i => routeOK i = true) 6976 5 := fromScan routeOK 6976 5 (by decide +kernel)
private theorem b7008 : span (fun i => routeOK i = true) 7008 5 := fromScan routeOK 7008 5 (by decide +kernel)
private theorem b7040 : span (fun i => routeOK i = true) 7040 5 := fromScan routeOK 7040 5 (by decide +kernel)
private theorem b7072 : span (fun i => routeOK i = true) 7072 5 := fromScan routeOK 7072 5 (by decide +kernel)
private theorem b7104 : span (fun i => routeOK i = true) 7104 5 := fromScan routeOK 7104 5 (by decide +kernel)
private theorem b7136 : span (fun i => routeOK i = true) 7136 5 := fromScan routeOK 7136 5 (by decide +kernel)
private theorem b7168 : span (fun i => routeOK i = true) 7168 5 := fromScan routeOK 7168 5 (by decide +kernel)
private theorem b7200 : span (fun i => routeOK i = true) 7200 5 := fromScan routeOK 7200 5 (by decide +kernel)
private theorem b7232 : span (fun i => routeOK i = true) 7232 5 := fromScan routeOK 7232 5 (by decide +kernel)
private theorem b7264 : span (fun i => routeOK i = true) 7264 5 := fromScan routeOK 7264 5 (by decide +kernel)
private theorem b7296 : span (fun i => routeOK i = true) 7296 5 := fromScan routeOK 7296 5 (by decide +kernel)
private theorem b7328 : span (fun i => routeOK i = true) 7328 5 := fromScan routeOK 7328 5 (by decide +kernel)
private theorem b7360 : span (fun i => routeOK i = true) 7360 5 := fromScan routeOK 7360 5 (by decide +kernel)
private theorem b7392 : span (fun i => routeOK i = true) 7392 5 := fromScan routeOK 7392 5 (by decide +kernel)
private theorem b7424 : span (fun i => routeOK i = true) 7424 5 := fromScan routeOK 7424 5 (by decide +kernel)
private theorem b7456 : span (fun i => routeOK i = true) 7456 5 := fromScan routeOK 7456 5 (by decide +kernel)
private theorem b7488 : span (fun i => routeOK i = true) 7488 5 := fromScan routeOK 7488 5 (by decide +kernel)
private theorem b7520 : span (fun i => routeOK i = true) 7520 5 := fromScan routeOK 7520 5 (by decide +kernel)
private theorem b7552 : span (fun i => routeOK i = true) 7552 5 := fromScan routeOK 7552 5 (by decide +kernel)
private theorem b7584 : span (fun i => routeOK i = true) 7584 5 := fromScan routeOK 7584 5 (by decide +kernel)
private theorem b7616 : span (fun i => routeOK i = true) 7616 5 := fromScan routeOK 7616 5 (by decide +kernel)
private theorem b7648 : span (fun i => routeOK i = true) 7648 5 := fromScan routeOK 7648 5 (by decide +kernel)
private theorem b7680 : span (fun i => routeOK i = true) 7680 5 := fromScan routeOK 7680 5 (by decide +kernel)
private theorem b7712 : span (fun i => routeOK i = true) 7712 5 := fromScan routeOK 7712 5 (by decide +kernel)
private theorem b7744 : span (fun i => routeOK i = true) 7744 5 := fromScan routeOK 7744 5 (by decide +kernel)
private theorem b7776 : span (fun i => routeOK i = true) 7776 5 := fromScan routeOK 7776 5 (by decide +kernel)
private theorem b7808 : span (fun i => routeOK i = true) 7808 5 := fromScan routeOK 7808 5 (by decide +kernel)
private theorem b7840 : span (fun i => routeOK i = true) 7840 5 := fromScan routeOK 7840 5 (by decide +kernel)
private theorem b7872 : span (fun i => routeOK i = true) 7872 5 := fromScan routeOK 7872 5 (by decide +kernel)
private theorem b7904 : span (fun i => routeOK i = true) 7904 5 := fromScan routeOK 7904 5 (by decide +kernel)
private theorem b7936 : span (fun i => routeOK i = true) 7936 5 := fromScan routeOK 7936 5 (by decide +kernel)
private theorem b7968 : span (fun i => routeOK i = true) 7968 5 := fromScan routeOK 7968 5 (by decide +kernel)
private theorem b8000 : span (fun i => routeOK i = true) 8000 5 := fromScan routeOK 8000 5 (by decide +kernel)
private theorem b8032 : span (fun i => routeOK i = true) 8032 5 := fromScan routeOK 8032 5 (by decide +kernel)
private theorem b8064 : span (fun i => routeOK i = true) 8064 5 := fromScan routeOK 8064 5 (by decide +kernel)
private theorem b8096 : span (fun i => routeOK i = true) 8096 5 := fromScan routeOK 8096 5 (by decide +kernel)
private theorem b8128 : span (fun i => routeOK i = true) 8128 5 := fromScan routeOK 8128 5 (by decide +kernel)
private theorem b8160 : span (fun i => routeOK i = true) 8160 5 := fromScan routeOK 8160 5 (by decide +kernel)
private theorem b8192 : span (fun i => routeOK i = true) 8192 5 := fromScan routeOK 8192 5 (by decide +kernel)
private theorem b8224 : span (fun i => routeOK i = true) 8224 5 := fromScan routeOK 8224 5 (by decide +kernel)
private theorem b8256 : span (fun i => routeOK i = true) 8256 5 := fromScan routeOK 8256 5 (by decide +kernel)
private theorem b8288 : span (fun i => routeOK i = true) 8288 5 := fromScan routeOK 8288 5 (by decide +kernel)
private theorem b8320 : span (fun i => routeOK i = true) 8320 5 := fromScan routeOK 8320 5 (by decide +kernel)
private theorem b8352 : span (fun i => routeOK i = true) 8352 5 := fromScan routeOK 8352 5 (by decide +kernel)
private theorem b8384 : span (fun i => routeOK i = true) 8384 5 := fromScan routeOK 8384 5 (by decide +kernel)
private theorem b8416 : span (fun i => routeOK i = true) 8416 5 := fromScan routeOK 8416 5 (by decide +kernel)
private theorem b8448 : span (fun i => routeOK i = true) 8448 5 := fromScan routeOK 8448 5 (by decide +kernel)
private theorem b8480 : span (fun i => routeOK i = true) 8480 5 := fromScan routeOK 8480 5 (by decide +kernel)
private theorem b8512 : span (fun i => routeOK i = true) 8512 5 := fromScan routeOK 8512 5 (by decide +kernel)
private theorem b8544 : span (fun i => routeOK i = true) 8544 5 := fromScan routeOK 8544 5 (by decide +kernel)
private theorem b8576 : span (fun i => routeOK i = true) 8576 5 := fromScan routeOK 8576 5 (by decide +kernel)
private theorem b8608 : span (fun i => routeOK i = true) 8608 5 := fromScan routeOK 8608 5 (by decide +kernel)
private theorem b8640 : span (fun i => routeOK i = true) 8640 5 := fromScan routeOK 8640 5 (by decide +kernel)
private theorem b8672 : span (fun i => routeOK i = true) 8672 5 := fromScan routeOK 8672 5 (by decide +kernel)
private theorem b8704 : span (fun i => routeOK i = true) 8704 5 := fromScan routeOK 8704 5 (by decide +kernel)
private theorem b8736 : span (fun i => routeOK i = true) 8736 5 := fromScan routeOK 8736 5 (by decide +kernel)
private theorem b8768 : span (fun i => routeOK i = true) 8768 5 := fromScan routeOK 8768 5 (by decide +kernel)
private theorem b8800 : span (fun i => routeOK i = true) 8800 5 := fromScan routeOK 8800 5 (by decide +kernel)
private theorem b8832 : span (fun i => routeOK i = true) 8832 5 := fromScan routeOK 8832 5 (by decide +kernel)
private theorem b8864 : span (fun i => routeOK i = true) 8864 5 := fromScan routeOK 8864 5 (by decide +kernel)
private theorem b8896 : span (fun i => routeOK i = true) 8896 5 := fromScan routeOK 8896 5 (by decide +kernel)
private theorem b8928 : span (fun i => routeOK i = true) 8928 5 := fromScan routeOK 8928 5 (by decide +kernel)
private theorem b8960 : span (fun i => routeOK i = true) 8960 5 := fromScan routeOK 8960 5 (by decide +kernel)
private theorem b8992 : span (fun i => routeOK i = true) 8992 5 := fromScan routeOK 8992 5 (by decide +kernel)
private theorem b9024 : span (fun i => routeOK i = true) 9024 5 := fromScan routeOK 9024 5 (by decide +kernel)
private theorem b9056 : span (fun i => routeOK i = true) 9056 5 := fromScan routeOK 9056 5 (by decide +kernel)
private theorem b9088 : span (fun i => routeOK i = true) 9088 5 := fromScan routeOK 9088 5 (by decide +kernel)
private theorem b9120 : span (fun i => routeOK i = true) 9120 5 := fromScan routeOK 9120 5 (by decide +kernel)
private theorem b9152 : span (fun i => routeOK i = true) 9152 5 := fromScan routeOK 9152 5 (by decide +kernel)
private theorem b9184 : span (fun i => routeOK i = true) 9184 5 := fromScan routeOK 9184 5 (by decide +kernel)
private theorem b9216 : span (fun i => routeOK i = true) 9216 5 := fromScan routeOK 9216 5 (by decide +kernel)
private theorem b9248 : span (fun i => routeOK i = true) 9248 5 := fromScan routeOK 9248 5 (by decide +kernel)
private theorem b9280 : span (fun i => routeOK i = true) 9280 5 := fromScan routeOK 9280 5 (by decide +kernel)
private theorem b9312 : span (fun i => routeOK i = true) 9312 5 := fromScan routeOK 9312 5 (by decide +kernel)
private theorem b9344 : span (fun i => routeOK i = true) 9344 5 := fromScan routeOK 9344 5 (by decide +kernel)
private theorem b9376 : span (fun i => routeOK i = true) 9376 5 := fromScan routeOK 9376 5 (by decide +kernel)
private theorem b9408 : span (fun i => routeOK i = true) 9408 5 := fromScan routeOK 9408 5 (by decide +kernel)
private theorem b9440 : span (fun i => routeOK i = true) 9440 5 := fromScan routeOK 9440 5 (by decide +kernel)
private theorem b9472 : span (fun i => routeOK i = true) 9472 5 := fromScan routeOK 9472 5 (by decide +kernel)
private theorem b9504 : span (fun i => routeOK i = true) 9504 5 := fromScan routeOK 9504 5 (by decide +kernel)
private theorem b9536 : span (fun i => routeOK i = true) 9536 5 := fromScan routeOK 9536 5 (by decide +kernel)
private theorem b9568 : span (fun i => routeOK i = true) 9568 5 := fromScan routeOK 9568 5 (by decide +kernel)
private theorem b9600 : span (fun i => routeOK i = true) 9600 5 := fromScan routeOK 9600 5 (by decide +kernel)
private theorem b9632 : span (fun i => routeOK i = true) 9632 5 := fromScan routeOK 9632 5 (by decide +kernel)
private theorem b9664 : span (fun i => routeOK i = true) 9664 5 := fromScan routeOK 9664 5 (by decide +kernel)
private theorem b9696 : span (fun i => routeOK i = true) 9696 5 := fromScan routeOK 9696 5 (by decide +kernel)
private theorem b9728 : span (fun i => routeOK i = true) 9728 5 := fromScan routeOK 9728 5 (by decide +kernel)
private theorem b9760 : span (fun i => routeOK i = true) 9760 5 := fromScan routeOK 9760 5 (by decide +kernel)
private theorem b9792 : span (fun i => routeOK i = true) 9792 5 := fromScan routeOK 9792 5 (by decide +kernel)
private theorem b9824 : span (fun i => routeOK i = true) 9824 5 := fromScan routeOK 9824 5 (by decide +kernel)
private theorem b9856 : span (fun i => routeOK i = true) 9856 5 := fromScan routeOK 9856 5 (by decide +kernel)
private theorem b9888 : span (fun i => routeOK i = true) 9888 5 := fromScan routeOK 9888 5 (by decide +kernel)
private theorem routes_checked : span (fun i => routeOK i = true) 0 14 := ⟨⟨⟨⟨⟨⟨⟨⟨⟨b0,b32⟩,⟨b64,b96⟩⟩,⟨⟨b128,b160⟩,⟨b192,b224⟩⟩⟩,⟨⟨⟨b256,b288⟩,⟨b320,b352⟩⟩,⟨⟨b384,b416⟩,⟨b448,b480⟩⟩⟩⟩,⟨⟨⟨⟨b512,b544⟩,⟨b576,b608⟩⟩,⟨⟨b640,b672⟩,⟨b704,b736⟩⟩⟩,⟨⟨⟨b768,b800⟩,⟨b832,b864⟩⟩,⟨⟨b896,b928⟩,⟨b960,b992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨b1024,b1056⟩,⟨b1088,b1120⟩⟩,⟨⟨b1152,b1184⟩,⟨b1216,b1248⟩⟩⟩,⟨⟨⟨b1280,b1312⟩,⟨b1344,b1376⟩⟩,⟨⟨b1408,b1440⟩,⟨b1472,b1504⟩⟩⟩⟩,⟨⟨⟨⟨b1536,b1568⟩,⟨b1600,b1632⟩⟩,⟨⟨b1664,b1696⟩,⟨b1728,b1760⟩⟩⟩,⟨⟨⟨b1792,b1824⟩,⟨b1856,b1888⟩⟩,⟨⟨b1920,b1952⟩,⟨b1984,b2016⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨b2048,b2080⟩,⟨b2112,b2144⟩⟩,⟨⟨b2176,b2208⟩,⟨b2240,b2272⟩⟩⟩,⟨⟨⟨b2304,b2336⟩,⟨b2368,b2400⟩⟩,⟨⟨b2432,b2464⟩,⟨b2496,b2528⟩⟩⟩⟩,⟨⟨⟨⟨b2560,b2592⟩,⟨b2624,b2656⟩⟩,⟨⟨b2688,b2720⟩,⟨b2752,b2784⟩⟩⟩,⟨⟨⟨b2816,b2848⟩,⟨b2880,b2912⟩⟩,⟨⟨b2944,b2976⟩,⟨b3008,b3040⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨b3072,b3104⟩,⟨b3136,b3168⟩⟩,⟨⟨b3200,b3232⟩,⟨b3264,b3296⟩⟩⟩,⟨⟨⟨b3328,b3360⟩,⟨b3392,b3424⟩⟩,⟨⟨b3456,b3488⟩,⟨b3520,b3552⟩⟩⟩⟩,⟨⟨⟨⟨b3584,b3616⟩,⟨b3648,b3680⟩⟩,⟨⟨b3712,b3744⟩,⟨b3776,b3808⟩⟩⟩,⟨⟨⟨b3840,b3872⟩,⟨b3904,b3936⟩⟩,⟨⟨b3968,b4000⟩,⟨b4032,b4064⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨b4096,b4128⟩,⟨b4160,b4192⟩⟩,⟨⟨b4224,b4256⟩,⟨b4288,b4320⟩⟩⟩,⟨⟨⟨b4352,b4384⟩,⟨b4416,b4448⟩⟩,⟨⟨b4480,b4512⟩,⟨b4544,b4576⟩⟩⟩⟩,⟨⟨⟨⟨b4608,b4640⟩,⟨b4672,b4704⟩⟩,⟨⟨b4736,b4768⟩,⟨b4800,b4832⟩⟩⟩,⟨⟨⟨b4864,b4896⟩,⟨b4928,b4960⟩⟩,⟨⟨b4992,b5024⟩,⟨b5056,b5088⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨b5120,b5152⟩,⟨b5184,b5216⟩⟩,⟨⟨b5248,b5280⟩,⟨b5312,b5344⟩⟩⟩,⟨⟨⟨b5376,b5408⟩,⟨b5440,b5472⟩⟩,⟨⟨b5504,b5536⟩,⟨b5568,b5600⟩⟩⟩⟩,⟨⟨⟨⟨b5632,b5664⟩,⟨b5696,b5728⟩⟩,⟨⟨b5760,b5792⟩,⟨b5824,b5856⟩⟩⟩,⟨⟨⟨b5888,b5920⟩,⟨b5952,b5984⟩⟩,⟨⟨b6016,b6048⟩,⟨b6080,b6112⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨b6144,b6176⟩,⟨b6208,b6240⟩⟩,⟨⟨b6272,b6304⟩,⟨b6336,b6368⟩⟩⟩,⟨⟨⟨b6400,b6432⟩,⟨b6464,b6496⟩⟩,⟨⟨b6528,b6560⟩,⟨b6592,b6624⟩⟩⟩⟩,⟨⟨⟨⟨b6656,b6688⟩,⟨b6720,b6752⟩⟩,⟨⟨b6784,b6816⟩,⟨b6848,b6880⟩⟩⟩,⟨⟨⟨b6912,b6944⟩,⟨b6976,b7008⟩⟩,⟨⟨b7040,b7072⟩,⟨b7104,b7136⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨b7168,b7200⟩,⟨b7232,b7264⟩⟩,⟨⟨b7296,b7328⟩,⟨b7360,b7392⟩⟩⟩,⟨⟨⟨b7424,b7456⟩,⟨b7488,b7520⟩⟩,⟨⟨b7552,b7584⟩,⟨b7616,b7648⟩⟩⟩⟩,⟨⟨⟨⟨b7680,b7712⟩,⟨b7744,b7776⟩⟩,⟨⟨b7808,b7840⟩,⟨b7872,b7904⟩⟩⟩,⟨⟨⟨b7936,b7968⟩,⟨b8000,b8032⟩⟩,⟨⟨b8064,b8096⟩,⟨b8128,b8160⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨⟨b8192,b8224⟩,⟨b8256,b8288⟩⟩,⟨⟨b8320,b8352⟩,⟨b8384,b8416⟩⟩⟩,⟨⟨⟨b8448,b8480⟩,⟨b8512,b8544⟩⟩,⟨⟨b8576,b8608⟩,⟨b8640,b8672⟩⟩⟩⟩,⟨⟨⟨⟨b8704,b8736⟩,⟨b8768,b8800⟩⟩,⟨⟨b8832,b8864⟩,⟨b8896,b8928⟩⟩⟩,⟨⟨⟨b8960,b8992⟩,⟨b9024,b9056⟩⟩,⟨⟨b9088,b9120⟩,⟨b9152,b9184⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨b9216,b9248⟩,⟨b9280,b9312⟩⟩,⟨⟨b9344,b9376⟩,⟨b9408,b9440⟩⟩⟩,⟨⟨⟨b9472,b9504⟩,⟨b9536,b9568⟩⟩,⟨⟨b9600,b9632⟩,⟨b9664,b9696⟩⟩⟩⟩,⟨⟨⟨⟨b9728,b9760⟩,⟨b9792,b9824⟩⟩,⟨⟨b9856,b9888⟩,(pad 9920 6 (by decide))⟩⟩,(pad 9984 8 (by decide))⟩⟩⟩,(pad 10240 11 (by decide))⟩,(pad 12288 12 (by decide))⟩⟩
theorem initial_before (s : Finset Cell) (hd : Determines grid s) (hs : s.card ≤ 80) (hn : Normal s) : ∀ i < 9904, sudoku16_xor_clause_model (clueModel s) i := by
  intro i hi
  have fact := of_span _ 14 0 i routes_checked (Nat.zero_le _) (by omega)
  have eq : (entry i).mask = get i := by simpa [routeOK,hi] using fact
  change Holds (clueModel s) (get i)
  rw [← eq]
  exact (entry i).valid s hd hs hn
end Sudoku81.Ordinary
namespace Sudoku81
theorem needs_eighty_one (s : Finset Cell) (hd : Determines grid s) : 81 ≤ s.card := by
  by_contra few
  obtain ⟨t,ht,small,normal⟩ := normalize hd (by omega)
  have ready := Ordinary.initial_before t ht small normal
  have valid13404 := sudoku16_xor_deduction_9904_13403 (clueModel t) ready
  have valid16904 := sudoku16_xor_deduction_13404_16903 (clueModel t) valid13404
  have valid19377 := sudoku16_xor_deduction_16904_19376 (clueModel t) valid16904
  have valid21776 := sudoku16_xor_deduction_19377_21775 (clueModel t) valid19377
  have valid24399 := sudoku16_xor_deduction_21776_24398 (clueModel t) valid21776
  have valid27251 := sudoku16_xor_deduction_24399_27250 (clueModel t) valid24399
  have valid29752 := sudoku16_xor_deduction_27251_29751 (clueModel t) valid27251
  have valid31862 := sudoku16_xor_deduction_29752_31861 (clueModel t) valid29752
  obtain ⟨i,_,flag,_⟩ := valid31862 31861 (by decide)
  have empty : Plain.get 31861 = 0 := by decide +kernel
  simp [empty] at flag
end Sudoku81

theorem solution :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    valid grid ∧ ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card ≤ 80 →
      ∃ other, valid other ∧ other ≠ grid ∧ ∀ p ∈ s, other p = grid p := by
  change Sudoku81.Valid Sudoku81.grid ∧ ∀ s : Finset Sudoku81.Cell, s.card ≤ 80 →
    ∃ other, Sudoku81.Valid other ∧ other ≠ Sudoku81.grid ∧ ∀ p ∈ s, other p = Sudoku81.grid p
  refine ⟨Sudoku81.grid_valid, ?_⟩
  intro s small
  classical
  by_contra absent
  have determines : Sudoku81.Determines Sudoku81.grid s := by
    intro other hv same
    by_contra ne
    exact absent ⟨other,hv,ne,same⟩
  have bound := Sudoku81.needs_eighty_one s determines
  omega

#print axioms solution
