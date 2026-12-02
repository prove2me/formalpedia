-- Prove2me | solution 1 for sudoku16_xor_84_cell_transversals_of_the_short_changes_have_twenty_orbit_representatives
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T12:24:10.45705+00:00
-- url     : https://prove2.me/submissions/43c3bb86-6bdb-4fe9-b93b-063251a78f3c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_07.hex_82.Thm_sudoku16_xor_all_71_normalized_84_clue_cases_hold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
-- Sudoku81Scan
section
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
end

-- Sudoku81Geometry
section
namespace Sudoku81
abbrev Q := Fin 4
abbrev Cell := Q × Q × Q × Q
def xor4 (x y : Q) : Q := ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
end Sudoku81
end

-- Sudoku81Panels
section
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
def moveCell (u v : Q ≃ Q) : Cell ≃ Cell where
  toFun := fun (a,b,c,d) => (a,u b,v c,d)
  invFun := fun (a,b,c,d) => (a,u.symm b,v.symm c,d)
  left_inv := by rintro ⟨a,b,c,d⟩; simp
  right_inv := by rintro ⟨a,b,c,d⟩; simp
end Sudoku81
end

-- Sudoku81Masks
section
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
end

-- Sudoku81Shapes
section
namespace Sudoku81
def witnesses : List (Nat × Nat) := [(51, 458142945), (204, 458154420), (1285, 460108230), (1632, 460492260), (2448, 462254820), (2570, 466006380), (13056, 508277220), (20560, 961450980), (24582, 659468760), (32235, 916244835), (32445, 768768135), (36873, 3629035815), (41120, 2471377380), (48510, 3526199160), (48855, 2620810185), (52224, 1260302820), (55230, 3378722460), (56295, 2022125010), (59355, 2272842285), (60285, 1674157110)]
def shapes : List Nat := [5251, 5254, 5258, 5266, 5282, 5314, 5506, 5762, 6181, 6182, 6188, 6196, 6244, 6308, 6436, 6692, 7204, 7298, 9241, 9242, 9244, 9272, 9304, 9368, 9496, 9752, 10307, 10309, 10313, 10321, 10337, 10433, 10561, 10817, 11288, 11329, 13336, 13442, 14372, 14401, 16681, 16682, 16684, 16696, 16744, 16808, 17027, 17029, 17033, 17041, 17057, 17089, 17192, 17281, 17704, 18049, 18728, 19073, 20776, 21121, 21634, 22564, 24872, 25217, 25624, 26689, 33091, 33094, 33098, 33106, 33122, 33218, 33301, 33302, 33308, 33332, 33364, 33428, 33556, 33602, 34114, 34324, 35138, 35348, 37186, 37396, 38018, 38948, 41282, 41492, 42008, 43073, 49448, 49474, 49684, 49793]
def hitsPanels (m : Nat) := witnesses.all fun e => m &&& e.1 != 0
def shapeTest (m : Nat) := !hitsPanels m || shapes.contains m
theorem checked_shapes : visitSmall 16 0 shapeTest = true := by decide +kernel
theorem shapes_five (m : Nat) (hm : m ∈ shapes) : m.bitIndices.length = 5 := by
  have check : shapes.all (fun t => t.bitIndices.length == 5) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp check _ hm)
end Sudoku81
end

-- Sudoku81Moves
section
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
theorem moves_valid (t : Move) (ht : t ∈ moves) : t.Valid := by
  have ok : moves.all (fun u => decide u.Valid) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok t ht)
theorem moves_cover (m : Nat) (hm : m ∈ shapes) : ∃ t ∈ moves, t.mask = m := by
  have ok : shapes.all (fun k => moves.any (fun t => t.mask == k)) = true := by decide +kernel
  simpa using List.any_eq_true.mp (List.all_eq_true.mp ok m hm)
end Sudoku81
end

-- NumericIncidence
section
namespace Xor84Incidence
open Sudoku81
def digit (x k : Nat) : Q := ⟨(x >>> k)%4,Nat.mod_lt _ (by decide)⟩
def cell (x : Nat) : Cell := (digit x 6,digit x 4,digit x 2,digit x 0)
def idx (p : Cell) := 64*p.1.val+16*p.2.1.val+4*p.2.2.1.val+p.2.2.2.val
def shift (p t : Cell) : Cell := (xor4 p.1 t.1,xor4 p.2.1 t.2.1,
  xor4 p.2.2.1 t.2.2.1,xor4 p.2.2.2 t.2.2.2)
theorem roundtrip : ∀ p : Cell, cell (idx p)=p := by decide +kernel
end Xor84Incidence
end

-- ShortPanelIncidence
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
abbrev shortMasks : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
def Hits (s : Finset Cell) : Prop := ∀ m ∈ shortMasks, ∀ t : Cell,
  ∃ p ∈ s, m.testBit (idx (shift p t)) = true
private structure Row where
  panel : Nat
  mask : Nat
  offset : Cell
private def rows : Bool → List Row
  | false => [⟨51,0x30000000000000003,(0,0,0,0)⟩,⟨204,0x30000000000000003,(0,0,0,2)⟩,⟨1285,0x500000000000000000000000000000005,(0,0,0,0)⟩,⟨1632,0x9000000000000000000000000000000000000000000000009,(1,0,0,1)⟩,⟨2448,0x9000000000000000000000000000000000000000000000009,(1,0,0,0)⟩,⟨2570,0x500000000000000000000000000000005,(0,0,0,1)⟩,⟨13056,0x30000000000000003,(2,0,0,0)⟩,⟨20560,0x500000000000000000000000000000005,(1,0,0,0)⟩,⟨24582,0x9000000000000000000000000000000000000000000000009,(0,0,0,1)⟩,⟨32235,0xb000000000000000e000000000000000d0000000000000007,(0,0,0,1)⟩,⟨32445,0xd000000000000000b000000000000000e0000000000000007,(0,0,0,2)⟩,⟨36873,0x9000000000000000000000000000000000000000000000009,(0,0,0,0)⟩,⟨41120,0x500000000000000000000000000000005,(1,0,0,1)⟩,⟨48510,0xd000000000000000b000000000000000e0000000000000007,(0,0,0,3)⟩,⟨48855,0xb000000000000000e000000000000000d0000000000000007,(0,0,0,0)⟩,⟨52224,0x30000000000000003,(2,0,0,2)⟩,⟨55230,0xb000000000000000e000000000000000d0000000000000007,(0,0,0,3)⟩,⟨56295,0xd000000000000000b000000000000000e0000000000000007,(0,0,0,0)⟩,⟨59355,0xd000000000000000b000000000000000e0000000000000007,(0,0,0,1)⟩,⟨60285,0xb000000000000000e000000000000000d0000000000000007,(0,0,0,2)⟩]
  | true => [⟨51,0x110011,(0,0,0,0)⟩,⟨204,0x110011,(0,0,2,0)⟩,⟨1285,0x10100000101,(0,0,0,0)⟩,⟨1632,0x1001000000001001,(0,1,1,0)⟩,⟨2448,0x1001000000001001,(0,1,0,0)⟩,⟨2570,0x10100000101,(0,0,1,0)⟩,⟨13056,0x110011,(0,2,0,0)⟩,⟨20560,0x10100000101,(0,1,0,0)⟩,⟨24582,0x1001000000001001,(0,0,1,0)⟩,⟨32235,0x1011111011010111,(0,0,1,0)⟩,⟨32445,0x1101101111100111,(0,0,2,0)⟩,⟨36873,0x1001000000001001,(0,0,0,0)⟩,⟨41120,0x10100000101,(0,1,1,0)⟩,⟨48510,0x1101101111100111,(0,0,3,0)⟩,⟨48855,0x1011111011010111,(0,0,0,0)⟩,⟨52224,0x110011,(0,2,2,0)⟩,⟨55230,0x1011111011010111,(0,0,3,0)⟩,⟨56295,0x1101101111100111,(0,0,0,0)⟩,⟨59355,0x1101101111100111,(0,0,1,0)⟩,⟨60285,0x1011111011010111,(0,0,2,0)⟩]
private def Correct (b : Bool) (r : Row) : Prop := r.mask ∈ shortMasks ∧
  ∀ p : Cell, r.mask.testBit (idx (shift p r.offset)) = true →
    panelKey b p = (0,0) ∧ r.panel.testBit (pairIndex (panelKey (!b) p)) = true
private instance (b : Bool) (r : Row) : Decidable (Correct b r) := by unfold Correct; infer_instance
private theorem row_sound (b : Bool) (r : Row) (hr : r ∈ rows b) : Correct b r := by
  have check : ∀ d : Bool, (rows d).all (fun t => decide (Correct d t)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (check b) r hr)
private theorem row_present (b : Bool) (e : Nat × Nat) (he : e ∈ witnesses) :
    ∃ r ∈ rows b, r.panel = e.1 := by
  have check : ∀ d : Bool, witnesses.all (fun e => (rows d).any (fun r => r.panel == e.1)) = true := by decide +kernel
  obtain ⟨r, hr, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp (check b) e he)
  exact ⟨r, hr, beq_iff_eq.mp hw⟩
private theorem assoc (p t u : Cell) : shift p (shift t u) = shift (shift p t) u := by
  have h : ∀ a b c : Q, xor4 a (xor4 b c) = xor4 (xor4 a b) c := by decide +kernel
  simp [shift,h]
private theorem recover (d : Bool) (k : Pair) (p : Cell)
    (h : panelKey d (shift p (slot d k (0,0))) = (0,0)) :
    slot d k (panelKey (!d) (shift p (slot d k (0,0)))) = p := by
  have zero : ∀ a : Q, xor4 a 0 = a := by decide +kernel
  have eq : ∀ a b : Q, xor4 a b = 0 ↔ a = b := by decide +kernel
  rcases k with ⟨j,l⟩
  rcases p with ⟨a,b,c,e⟩
  cases d <;> simp_all [panelKey,slot,shift,zero,eq]
theorem panel_hits_of_short {s : Finset Cell} (hits : Hits s) (b : Bool) (k : Pair) :
    hitsPanels (panelMask (selected s b k)).val = true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨r,hr,hw⟩ := row_present b e he
  obtain ⟨listed,loc⟩ := row_sound b r hr
  obtain ⟨p,hp,bit⟩ := hits r.mask listed (shift (slot b k (0,0)) r.offset)
  rw [assoc] at bit
  obtain ⟨key,inside⟩ := loc _ bit
  let j := panelKey (!b) (shift p (slot b k (0,0)))
  have selected_bit : j ∈ selected s b k := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change slot b k (panelKey (!b) (shift p (slot b k (0,0)))) ∈ s
    rwa [recover b k p key]
  have clue := (panelMask_bit _ j).mpr selected_bit
  have local_bit : e.1.testBit (pairIndex j) = true := by simpa only [←hw] using inside
  apply bne_iff_ne.mpr
  intro empty
  have marked : ((panelMask (selected s b k)).val &&& e.1).testBit (pairIndex j) = true := by
    rw [Nat.testBit_and,clue,local_bit]; rfl
  simp [empty] at marked
theorem shape_or_six_of_short {s : Finset Cell} (hits : Hits s) (b : Bool) (k : Pair) :
    (panelMask (selected s b k)).val ∈ shapes ∨ 6 ≤ (selected s b k).card := by
  by_cases large : 6 ≤ (selected s b k).card
  · exact Or.inr large
  left
  let m := panelMask (selected s b k)
  have weight : 0 + m.val.bitIndices.length ≤ 5 := by dsimp [m]; rw [panelMask_pop]; omega
  have checked := visitSmall_sound 16 0 shapeTest checked_shapes m.val m.isLt weight
  simpa [shapeTest,m,panel_hits_of_short hits] using checked
theorem five_of_short {s : Finset Cell} (hits : Hits s) (b : Bool) (k : Pair) :
    5 ≤ (selected s b k).card := by
  rcases shape_or_six_of_short hits b k with h | h
  · have eq := shapes_five _ h
    rw [panelMask_pop] at eq
    omega
  · omega
end Xor84ShortPanel
end

-- Xor84NumberedCuts
section
namespace Xor84NumberedCuts
def prototype (k : Nat) : Nat := (if k<14 then (if k<7 then (if k<3 then (if k<1 then 0x30000000000000003 else (if k<2 then 0x500000000000000000000000000000005 else 0x9000000000000000000000000000000000000000000000009)) else (if k<5 then (if k<4 then 0x110011 else 0x10100000101) else (if k<6 then 0x1001000000001001 else 0x2100120000000000120021))) else (if k<10 then (if k<8 then 0x41001400000000000000000000000000140041 else (if k<9 then 0x810018000000000000000000000000000000000000000000180081 else 0x201000001020000010200000201)) else (if k<12 then (if k<11 then 0x4010000010400000000000000000000010400000401 else 0x80100000108000000000000000000000000000000000000010800000801) else (if k<13 then 0x20010000000010021002000000002001 else 0x400100000000100400000000000000001004000000004001)))) else (if k<21 then (if k<17 then (if k<15 then 0x8001000000001008000000000000000000000000000000001008000000008001 else (if k<16 then 0xb000000000000000e000000000000000d0000000000000007 else 0xd000000000000000b000000000000000e0000000000000007)) else (if k<19 then (if k<18 then 0x3100320000000000230013 else 0x301000003020000020300000103) else (if k<20 then 0x30010000000030022003000000001003 else 0x51005400000000000000000000000000450015))) else (if k<24 then (if k<22 then 0x5010000050400000000000000000000040500000105 else (if k<23 then 0x500100000000500400000000000000004005000000001005 else 0x910098000000000000000000000000000000000000000000890019)) else (if k<26 then (if k<25 then 0x90100000908000000000000000000000000000000000000080900000109 else 0x9001000000009008000000000000000000000000000000008009000000001009) else (if k<27 then 0x1011111011010111 else 0x1101101111100111)))))
def sites (k : Nat) : List Nat := (if k<14 then (if k<7 then (if k<3 then (if k<1 then [0, 1, 64, 65] else (if k<2 then [0, 2, 128, 130] else [0, 3, 192, 195])) else (if k<5 then (if k<4 then [0, 4, 16, 20] else [0, 8, 32, 40]) else (if k<6 then [0, 12, 48, 60] else [0, 5, 17, 20, 65, 68, 80, 85]))) else (if k<10 then (if k<8 then [0, 6, 18, 20, 130, 132, 144, 150] else (if k<9 then [0, 7, 19, 20, 195, 196, 208, 215] else [0, 9, 33, 40, 65, 72, 96, 105])) else (if k<12 then (if k<11 then [0, 10, 34, 40, 130, 136, 160, 170] else [0, 11, 35, 40, 195, 200, 224, 235]) else (if k<13 then [0, 13, 49, 60, 65, 76, 112, 125] else [0, 14, 50, 60, 130, 140, 176, 190])))) else (if k<21 then (if k<17 then (if k<15 then [0, 15, 51, 60, 195, 204, 240, 255] else (if k<16 then [0, 1, 2, 64, 66, 67, 129, 130, 131, 192, 193, 195] else [0, 1, 2, 65, 66, 67, 128, 129, 131, 192, 194, 195])) else (if k<19 then (if k<18 then [0, 1, 4, 16, 17, 21, 65, 68, 69, 80, 84, 85] else [0, 1, 8, 32, 33, 41, 65, 72, 73, 96, 104, 105]) else (if k<20 then [0, 1, 12, 48, 49, 61, 65, 76, 77, 112, 124, 125] else [0, 2, 4, 16, 18, 22, 130, 132, 134, 144, 148, 150]))) else (if k<24 then (if k<22 then [0, 2, 8, 32, 34, 42, 130, 136, 138, 160, 168, 170] else (if k<23 then [0, 2, 12, 48, 50, 62, 130, 140, 142, 176, 188, 190] else [0, 3, 4, 16, 19, 23, 195, 196, 199, 208, 212, 215])) else (if k<26 then (if k<25 then [0, 3, 8, 32, 35, 43, 195, 200, 203, 224, 232, 235] else [0, 3, 12, 48, 51, 63, 195, 204, 207, 240, 252, 255]) else (if k<27 then [0, 4, 8, 16, 24, 28, 36, 40, 44, 48, 52, 60] else [0, 4, 8, 20, 24, 28, 32, 36, 44, 48, 56, 60])))))
end Xor84NumberedCuts
end

-- Xor84NumberedCutSources
section
namespace Xor84NumberedCuts
def sourceMasks : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
def packSites : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| packSites xs
private theorem mem_of_bit (xs : List Nat) (i : Nat) (h : (packSites xs).testBit i = true) : i∈xs := by
  induction xs with
  | nil => simp [packSites] at h
  | cons x xs ih =>
    simp only [packSites,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with eq | tail
    · simp [eq]
    · exact List.mem_cons_of_mem _ (ih tail)
private theorem data_checked : (List.range 28).all (fun j =>
    decide (prototype j ∈ sourceMasks) && (prototype j == packSites (sites j)))=true := by decide +kernel
theorem listedSource {j : Nat} (hj : j < 28) : prototype j ∈ sourceMasks := by
  have flag:=List.all_eq_true.mp data_checked j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at flag
  exact flag.1
theorem sourcePoint {j i : Nat} (hj : j < 28) (hb : (prototype j).testBit i=true) : i∈sites j := by
  have flag:=List.all_eq_true.mp data_checked j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at flag
  rw [flag.2] at hb
  exact mem_of_bit _ _ hb
end Xor84NumberedCuts
end

-- ShortRelabellingGeometry
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def code (k : Nat) : Nat := ([228,180,216,120,156,108] : List Nat)[k%6]!
def action (k : Fin 13) (p : Cell) : Cell :=
  if k.val < 6 then (p.1,fromCode (code k) p.2.1,fromCode (code k) p.2.2.1,p.2.2.2)
  else if k.val < 12 then (fromCode (code k) p.1,p.2.1,p.2.2.1,fromCode (code k) p.2.2.2)
  else (p.2.2.1,p.2.2.2,p.1,p.2.1)
def undo (k : Fin 13) : Fin 13 := ([0,1,2,4,3,5,0,7,8,10,9,11,12] : List (Fin 13))[k.val]!
private theorem inverse0 (p : Cell) : action 0 (action (undo 0) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 228 (fromCode 228 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse1 (p : Cell) : action 1 (action (undo 1) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 180 (fromCode 180 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse2 (p : Cell) : action 2 (action (undo 2) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 216 (fromCode 216 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse3 (p : Cell) : action 3 (action (undo 3) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 120 (fromCode 156 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse4 (p : Cell) : action 4 (action (undo 4) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 156 (fromCode 120 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse5 (p : Cell) : action 5 (action (undo 5) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, x=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 108 (fromCode 108 (x))=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse6 (p : Cell) : action 6 (action (undo 6) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 228 (x)=x := by decide +kernel
  have inner : ∀ x : Q, fromCode 228 (x)=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse7 (p : Cell) : action 7 (action (undo 7) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 180 (fromCode 180 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse8 (p : Cell) : action 8 (action (undo 8) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 216 (fromCode 216 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse9 (p : Cell) : action 9 (action (undo 9) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 120 (fromCode 156 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse10 (p : Cell) : action 10 (action (undo 10) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 156 (fromCode 120 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse11 (p : Cell) : action 11 (action (undo 11) p)=p := by
  rcases p with ⟨a,b,c,d⟩
  have out : ∀ x : Q, fromCode 108 (fromCode 108 (x))=x := by decide +kernel
  have inner : ∀ x : Q, x=x := by decide +kernel
  exact Prod.ext (out a) (Prod.ext (inner b) (Prod.ext (inner c) (out d)))
private theorem inverse12 (p : Cell) : action 12 (action (undo 12) p)=p := by rfl
theorem inverse (k : Fin 13) : ∀ p : Cell, action k (action (undo k) p)=p := by
  fin_cases k
  exact inverse0
  exact inverse1
  exact inverse2
  exact inverse3
  exact inverse4
  exact inverse5
  exact inverse6
  exact inverse7
  exact inverse8
  exact inverse9
  exact inverse10
  exact inverse11
  exact inverse12
theorem linear (k : Fin 13) (p t : Cell) :
    action k (shift p t) = shift (action k p) (action k t) := by
  have lin : ∀ i : Fin 13, ∀ a b : Q,
      fromCode (code i) (xor4 a b) = xor4 (fromCode (code i) a) (fromCode (code i) b) := by decide +kernel
  by_cases a : k.val < 6
  · simp [action,a,shift,lin]
  by_cases b : k.val < 12 <;> simp [action,a,b,shift,lin]
theorem associativity (p t u : Cell) : shift p (shift t u) = shift (shift p t) u := by
  have a : ∀ x y z : Q, xor4 x (xor4 y z) = xor4 (xor4 x y) z := by decide +kernel
  simp [shift,a]
theorem undoShift (p q : Cell) : shift (shift p q) q = p := by
  have h : ∀ a b : Q, xor4 (xor4 a b) b=a := by decide +kernel
  simp [shift,h]
structure Transfer where
  target : Nat
  sourceIndex : Nat
  offset : Cell
deriving Inhabited
def validTable (k : Fin 13) (rows : List Transfer) :=
  (rows.all fun r => decide (r.sourceIndex < 28) &&
    (Xor84NumberedCuts.sites r.sourceIndex).all fun i => r.target.testBit (idx (action k (shift (cell i) r.offset)))) &&
  Xor84NumberedCuts.sourceMasks.all (fun m => rows.any (fun r => r.target == m))
end Xor84ShortPanel
end

-- ShortRelabellingRow0
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table0 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,7,(2,1,1,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,8,(3,1,1,3)⟩,⟨0x201000001020000010200000201,9,(1,2,2,1)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,11,(3,2,2,3)⟩,⟨0x20010000000010021002000000002001,12,(1,3,3,1)⟩,⟨0x400100000000100400000000000000001004000000004001,13,(2,3,3,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,17,(1,1,1,0)⟩,⟨0x301000003020000020300000103,18,(1,2,2,0)⟩,⟨0x30010000000030022003000000001003,19,(1,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,20,(2,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,22,(2,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,23,(3,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,24,(3,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check0 : validTable 0 table0 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow1
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table1 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,5,(0,3,3,0)⟩,⟨0x1001000000001001,4,(0,2,2,0)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,7,(2,1,1,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,8,(3,1,1,3)⟩,⟨0x201000001020000010200000201,12,(1,3,3,1)⟩,⟨0x4010000010400000000000000000000010400000401,13,(2,3,3,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,14,(3,3,3,3)⟩,⟨0x20010000000010021002000000002001,9,(1,2,2,1)⟩,⟨0x400100000000100400000000000000001004000000004001,10,(2,2,2,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,11,(3,2,2,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,17,(1,1,1,0)⟩,⟨0x301000003020000020300000103,19,(1,3,3,0)⟩,⟨0x30010000000030022003000000001003,18,(1,2,2,0)⟩,⟨0x51005400000000000000000000000000450015,20,(2,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,22,(2,3,3,0)⟩,⟨0x500100000000500400000000000000004005000000001005,21,(2,2,2,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,23,(3,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,25,(3,3,3,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,24,(3,2,2,0)⟩,⟨0x1011111011010111,27,(0,3,3,0)⟩,⟨0x1101101111100111,26,(0,3,0,0)⟩]
theorem check1 : validTable 1 table1 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow2
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table2 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,4,(0,2,2,0)⟩,⟨0x10100000101,3,(0,1,1,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,9,(1,2,2,1)⟩,⟨0x41001400000000000000000000000000140041,10,(2,2,2,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,11,(3,2,2,3)⟩,⟨0x201000001020000010200000201,6,(1,1,1,1)⟩,⟨0x4010000010400000000000000000000010400000401,7,(2,1,1,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,8,(3,1,1,3)⟩,⟨0x20010000000010021002000000002001,12,(1,3,3,1)⟩,⟨0x400100000000100400000000000000001004000000004001,13,(2,3,3,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,18,(1,2,2,0)⟩,⟨0x301000003020000020300000103,17,(1,1,1,0)⟩,⟨0x30010000000030022003000000001003,19,(1,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,21,(2,2,2,0)⟩,⟨0x5010000050400000000000000000000040500000105,20,(2,1,1,0)⟩,⟨0x500100000000500400000000000000004005000000001005,22,(2,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,24,(3,2,2,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,23,(3,1,1,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,0)⟩,⟨0x1011111011010111,27,(0,3,2,0)⟩,⟨0x1101101111100111,26,(0,3,1,0)⟩]
theorem check2 : validTable 2 table2 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow3
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table3 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,5,(0,3,3,0)⟩,⟨0x10100000101,3,(0,1,1,0)⟩,⟨0x1001000000001001,4,(0,2,2,0)⟩,⟨0x2100120000000000120021,12,(1,3,3,1)⟩,⟨0x41001400000000000000000000000000140041,13,(2,3,3,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,14,(3,3,3,3)⟩,⟨0x201000001020000010200000201,6,(1,1,1,1)⟩,⟨0x4010000010400000000000000000000010400000401,7,(2,1,1,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,8,(3,1,1,3)⟩,⟨0x20010000000010021002000000002001,9,(1,2,2,1)⟩,⟨0x400100000000100400000000000000001004000000004001,10,(2,2,2,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,11,(3,2,2,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,19,(1,3,3,0)⟩,⟨0x301000003020000020300000103,17,(1,1,1,0)⟩,⟨0x30010000000030022003000000001003,18,(1,2,2,0)⟩,⟨0x51005400000000000000000000000000450015,22,(2,3,3,0)⟩,⟨0x5010000050400000000000000000000040500000105,20,(2,1,1,0)⟩,⟨0x500100000000500400000000000000004005000000001005,21,(2,2,2,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,25,(3,3,3,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,23,(3,1,1,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,24,(3,2,2,0)⟩,⟨0x1011111011010111,26,(0,3,0,0)⟩,⟨0x1101101111100111,27,(0,3,3,0)⟩]
theorem check3 : validTable 3 table3 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow4
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table4 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,4,(0,2,2,0)⟩,⟨0x10100000101,5,(0,3,3,0)⟩,⟨0x1001000000001001,3,(0,1,1,0)⟩,⟨0x2100120000000000120021,9,(1,2,2,1)⟩,⟨0x41001400000000000000000000000000140041,10,(2,2,2,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,11,(3,2,2,3)⟩,⟨0x201000001020000010200000201,12,(1,3,3,1)⟩,⟨0x4010000010400000000000000000000010400000401,13,(2,3,3,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,14,(3,3,3,3)⟩,⟨0x20010000000010021002000000002001,6,(1,1,1,1)⟩,⟨0x400100000000100400000000000000001004000000004001,7,(2,1,1,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,8,(3,1,1,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,18,(1,2,2,0)⟩,⟨0x301000003020000020300000103,19,(1,3,3,0)⟩,⟨0x30010000000030022003000000001003,17,(1,1,1,0)⟩,⟨0x51005400000000000000000000000000450015,21,(2,2,2,0)⟩,⟨0x5010000050400000000000000000000040500000105,22,(2,3,3,0)⟩,⟨0x500100000000500400000000000000004005000000001005,20,(2,1,1,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,24,(3,2,2,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,25,(3,3,3,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,23,(3,1,1,0)⟩,⟨0x1011111011010111,26,(0,3,3,0)⟩,⟨0x1101101111100111,27,(0,3,0,0)⟩]
theorem check4 : validTable 4 table4 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow5
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table5 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,5,(0,3,3,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,3,(0,1,1,0)⟩,⟨0x2100120000000000120021,12,(1,3,3,1)⟩,⟨0x41001400000000000000000000000000140041,13,(2,3,3,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,14,(3,3,3,3)⟩,⟨0x201000001020000010200000201,9,(1,2,2,1)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,11,(3,2,2,3)⟩,⟨0x20010000000010021002000000002001,6,(1,1,1,1)⟩,⟨0x400100000000100400000000000000001004000000004001,7,(2,1,1,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,8,(3,1,1,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,19,(1,3,3,0)⟩,⟨0x301000003020000020300000103,18,(1,2,2,0)⟩,⟨0x30010000000030022003000000001003,17,(1,1,1,0)⟩,⟨0x51005400000000000000000000000000450015,22,(2,3,3,0)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,20,(2,1,1,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,25,(3,3,3,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,24,(3,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,23,(3,1,1,0)⟩,⟨0x1011111011010111,27,(0,3,0,0)⟩,⟨0x1101101111100111,26,(0,3,3,0)⟩]
theorem check5 : validTable 5 table5 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow6
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table6 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,7,(2,1,1,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,8,(3,1,1,3)⟩,⟨0x201000001020000010200000201,9,(1,2,2,1)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,11,(3,2,2,3)⟩,⟨0x20010000000010021002000000002001,12,(1,3,3,1)⟩,⟨0x400100000000100400000000000000001004000000004001,13,(2,3,3,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,1)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,2)⟩,⟨0x3100320000000000230013,17,(1,1,1,0)⟩,⟨0x301000003020000020300000103,18,(1,2,2,0)⟩,⟨0x30010000000030022003000000001003,19,(1,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,20,(2,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,22,(2,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,23,(3,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,24,(3,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check6 : validTable 6 table6 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow7
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table7 : List Transfer := [⟨0x30000000000000003,0,(1,0,0,1)⟩,⟨0x500000000000000000000000000000005,2,(3,0,0,3)⟩,⟨0x9000000000000000000000000000000000000000000000009,1,(2,0,0,2)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,8,(3,1,1,3)⟩,⟨0x810018000000000000000000000000000000000000000000180081,7,(2,1,1,2)⟩,⟨0x201000001020000010200000201,9,(1,2,2,1)⟩,⟨0x4010000010400000000000000000000010400000401,11,(3,2,2,3)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,10,(2,2,2,2)⟩,⟨0x20010000000010021002000000002001,12,(1,3,3,1)⟩,⟨0x400100000000100400000000000000001004000000004001,14,(3,3,3,3)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,13,(2,3,3,2)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,16,(3,0,0,3)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,15,(3,0,0,0)⟩,⟨0x3100320000000000230013,17,(1,1,1,0)⟩,⟨0x301000003020000020300000103,18,(1,2,2,0)⟩,⟨0x30010000000030022003000000001003,19,(1,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,23,(3,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,24,(3,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,25,(3,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,20,(2,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,21,(2,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,22,(2,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check7 : validTable 7 table7 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow8
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table8 : List Transfer := [⟨0x30000000000000003,1,(2,0,0,2)⟩,⟨0x500000000000000000000000000000005,0,(1,0,0,1)⟩,⟨0x9000000000000000000000000000000000000000000000009,2,(3,0,0,3)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,7,(2,1,1,2)⟩,⟨0x41001400000000000000000000000000140041,6,(1,1,1,1)⟩,⟨0x810018000000000000000000000000000000000000000000180081,8,(3,1,1,3)⟩,⟨0x201000001020000010200000201,10,(2,2,2,2)⟩,⟨0x4010000010400000000000000000000010400000401,9,(1,2,2,1)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,11,(3,2,2,3)⟩,⟨0x20010000000010021002000000002001,13,(2,3,3,2)⟩,⟨0x400100000000100400000000000000001004000000004001,12,(1,3,3,1)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,16,(3,0,0,2)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,15,(3,0,0,1)⟩,⟨0x3100320000000000230013,20,(2,1,1,0)⟩,⟨0x301000003020000020300000103,21,(2,2,2,0)⟩,⟨0x30010000000030022003000000001003,22,(2,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,17,(1,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,18,(1,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,19,(1,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,23,(3,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,24,(3,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check8 : validTable 8 table8 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow9
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table9 : List Transfer := [⟨0x30000000000000003,2,(3,0,0,3)⟩,⟨0x500000000000000000000000000000005,0,(1,0,0,1)⟩,⟨0x9000000000000000000000000000000000000000000000009,1,(2,0,0,2)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,8,(3,1,1,3)⟩,⟨0x41001400000000000000000000000000140041,6,(1,1,1,1)⟩,⟨0x810018000000000000000000000000000000000000000000180081,7,(2,1,1,2)⟩,⟨0x201000001020000010200000201,11,(3,2,2,3)⟩,⟨0x4010000010400000000000000000000010400000401,9,(1,2,2,1)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,10,(2,2,2,2)⟩,⟨0x20010000000010021002000000002001,14,(3,3,3,3)⟩,⟨0x400100000000100400000000000000001004000000004001,12,(1,3,3,1)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,13,(2,3,3,2)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,0)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,3)⟩,⟨0x3100320000000000230013,23,(3,1,1,0)⟩,⟨0x301000003020000020300000103,24,(3,2,2,0)⟩,⟨0x30010000000030022003000000001003,25,(3,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,17,(1,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,18,(1,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,19,(1,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,20,(2,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,21,(2,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,22,(2,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check9 : validTable 9 table9 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow10
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table10 : List Transfer := [⟨0x30000000000000003,1,(2,0,0,2)⟩,⟨0x500000000000000000000000000000005,2,(3,0,0,3)⟩,⟨0x9000000000000000000000000000000000000000000000009,0,(1,0,0,1)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,7,(2,1,1,2)⟩,⟨0x41001400000000000000000000000000140041,8,(3,1,1,3)⟩,⟨0x810018000000000000000000000000000000000000000000180081,6,(1,1,1,1)⟩,⟨0x201000001020000010200000201,10,(2,2,2,2)⟩,⟨0x4010000010400000000000000000000010400000401,11,(3,2,2,3)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,9,(1,2,2,1)⟩,⟨0x20010000000010021002000000002001,13,(2,3,3,2)⟩,⟨0x400100000000100400000000000000001004000000004001,14,(3,3,3,3)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,12,(1,3,3,1)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,15,(3,0,0,3)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,16,(3,0,0,0)⟩,⟨0x3100320000000000230013,20,(2,1,1,0)⟩,⟨0x301000003020000020300000103,21,(2,2,2,0)⟩,⟨0x30010000000030022003000000001003,22,(2,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,23,(3,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,24,(3,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,25,(3,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,17,(1,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,18,(1,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,19,(1,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check10 : validTable 10 table10 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow11
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table11 : List Transfer := [⟨0x30000000000000003,2,(3,0,0,3)⟩,⟨0x500000000000000000000000000000005,1,(2,0,0,2)⟩,⟨0x9000000000000000000000000000000000000000000000009,0,(1,0,0,1)⟩,⟨0x110011,3,(0,1,1,0)⟩,⟨0x10100000101,4,(0,2,2,0)⟩,⟨0x1001000000001001,5,(0,3,3,0)⟩,⟨0x2100120000000000120021,8,(3,1,1,3)⟩,⟨0x41001400000000000000000000000000140041,7,(2,1,1,2)⟩,⟨0x810018000000000000000000000000000000000000000000180081,6,(1,1,1,1)⟩,⟨0x201000001020000010200000201,11,(3,2,2,3)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,9,(1,2,2,1)⟩,⟨0x20010000000010021002000000002001,14,(3,3,3,3)⟩,⟨0x400100000000100400000000000000001004000000004001,13,(2,3,3,2)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,12,(1,3,3,1)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,16,(3,0,0,0)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,15,(3,0,0,3)⟩,⟨0x3100320000000000230013,23,(3,1,1,0)⟩,⟨0x301000003020000020300000103,24,(3,2,2,0)⟩,⟨0x30010000000030022003000000001003,25,(3,3,3,0)⟩,⟨0x51005400000000000000000000000000450015,20,(2,1,1,0)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,0)⟩,⟨0x500100000000500400000000000000004005000000001005,22,(2,3,3,0)⟩,⟨0x910098000000000000000000000000000000000000000000890019,17,(1,1,1,0)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,18,(1,2,2,0)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,19,(1,3,3,0)⟩,⟨0x1011111011010111,26,(0,3,1,0)⟩,⟨0x1101101111100111,27,(0,3,2,0)⟩]
theorem check11 : validTable 11 table11 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabellingRow12
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
def table12 : List Transfer := [⟨0x30000000000000003,3,(0,1,1,0)⟩,⟨0x500000000000000000000000000000005,4,(0,2,2,0)⟩,⟨0x9000000000000000000000000000000000000000000000009,5,(0,3,3,0)⟩,⟨0x110011,0,(1,0,0,1)⟩,⟨0x10100000101,1,(2,0,0,2)⟩,⟨0x1001000000001001,2,(3,0,0,3)⟩,⟨0x2100120000000000120021,6,(1,1,1,1)⟩,⟨0x41001400000000000000000000000000140041,9,(1,2,2,1)⟩,⟨0x810018000000000000000000000000000000000000000000180081,12,(1,3,3,1)⟩,⟨0x201000001020000010200000201,7,(2,1,1,2)⟩,⟨0x4010000010400000000000000000000010400000401,10,(2,2,2,2)⟩,⟨0x80100000108000000000000000000000000000000000000010800000801,13,(2,3,3,2)⟩,⟨0x20010000000010021002000000002001,8,(3,1,1,3)⟩,⟨0x400100000000100400000000000000001004000000004001,11,(3,2,2,3)⟩,⟨0x8001000000001008000000000000000000000000000000001008000000008001,14,(3,3,3,3)⟩,⟨0xb000000000000000e000000000000000d0000000000000007,27,(0,3,3,0)⟩,⟨0xd000000000000000b000000000000000e0000000000000007,26,(0,3,3,0)⟩,⟨0x3100320000000000230013,17,(1,1,1,1)⟩,⟨0x301000003020000020300000103,20,(2,1,1,2)⟩,⟨0x30010000000030022003000000001003,23,(3,1,1,3)⟩,⟨0x51005400000000000000000000000000450015,18,(1,2,2,1)⟩,⟨0x5010000050400000000000000000000040500000105,21,(2,2,2,2)⟩,⟨0x500100000000500400000000000000004005000000001005,24,(3,2,2,3)⟩,⟨0x910098000000000000000000000000000000000000000000890019,19,(1,3,3,1)⟩,⟨0x90100000908000000000000000000000000000000000000080900000109,22,(2,3,3,2)⟩,⟨0x9001000000009008000000000000000000000000000000008009000000001009,25,(3,3,3,3)⟩,⟨0x1011111011010111,16,(3,0,0,3)⟩,⟨0x1101101111100111,15,(3,0,0,3)⟩]
theorem check12 : validTable 12 table12 = true := by decide +kernel
end Xor84ShortPanel
end

-- ShortRelabelling
section
namespace Xor84ShortPanel
open Sudoku81 Xor84Incidence
private def table (k : Fin 13) : List Transfer := ([table0,table1,table2,table3,table4,table5,table6,table7,table8,table9,table10,table11,table12])[k.val]!
private theorem checked (k : Fin 13) : validTable k (table k) = true := by
  fin_cases k
  exact check0
  exact check1
  exact check2
  exact check3
  exact check4
  exact check5
  exact check6
  exact check7
  exact check8
  exact check9
  exact check10
  exact check11
  exact check12
theorem hits_after_relabelling {s : Finset Cell} (hits : Hits s) (k : Fin 13) (offset : Cell)
    (f : Cell ↪ Cell) (coordinates : ∀ p, f p = shift (action k p) offset) : Hits (s.map f) := by
  intro m hm t
  have valid := checked k
  unfold validTable at valid
  simp only [Bool.and_eq_true] at valid
  obtain ⟨proof,coverage⟩ := valid
  obtain ⟨r,hr,rt⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage m hm)
  have name : r.target = m := beq_iff_eq.mp rt
  have pair:=List.all_eq_true.mp proof r hr
  simp only [Bool.and_eq_true] at pair
  obtain ⟨source,points⟩ := pair
  let pre := action (undo k) (shift offset t)
  have bound : r.sourceIndex<28 := of_decide_eq_true source
  obtain ⟨p,hp,mark⟩ := hits (Xor84NumberedCuts.prototype r.sourceIndex) (Xor84NumberedCuts.listedSource bound) (shift pre r.offset)
  let x := shift p (shift pre r.offset)
  have member : idx x ∈ Xor84NumberedCuts.sites r.sourceIndex := Xor84NumberedCuts.sourcePoint bound mark
  have good := List.all_eq_true.mp points (idx x) member
  rw [roundtrip] at good
  have back : shift x r.offset = shift p pre := by
    change shift (shift p (shift pre r.offset)) r.offset = shift p pre
    rw [associativity,undoShift]
  rw [back,linear] at good
  change r.target.testBit (idx (shift (action k p) (action k (action (undo k) (shift offset t))))) = true at good
  rw [inverse,name] at good
  refine ⟨f p,Finset.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  rw [coordinates,←associativity]
  exact good
end Xor84ShortPanel
end

-- NormalizePanel
section
namespace Sudoku81
theorem outer_counts_unchanged (s : Finset Cell) (u v : Q ≃ Q) (k : Pair) :
    (selected (s.map (moveCell u v).toEmbedding) true k).card = (selected s true k).card := by
  have sets : selected (s.map (moveCell u v).toEmbedding) true k =
      (selected s true k).map (u.prodCongr v).toEmbedding := by
    ext t
    rcases t with ⟨b,c⟩
    simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map_equiv]
    rfl
  rw [sets,Finset.card_map]
end Sudoku81
end

-- ShortMove
section
namespace Xor84ShortGlobal
open Sudoku81 Xor84Incidence Xor84ShortPanel
def Mapped (s t : Finset Cell) : Prop := ∃ f g h j u v : Q ≃ Q,
  (∀ a d, u (xor4 a d) = xor4 (f a) (j d)) ∧
  (∀ b c, v (xor4 b c) = xor4 (g b) (h c)) ∧
  ∀ p : Cell, p∈s ↔ (f p.1,g p.2.1,h p.2.2.1,j p.2.2.2)∈t
def outer (u v : Q ≃ Q) : Cell ≃ Cell where
  toFun := fun (a,b,c,d)=>(u a,b,c,v d)
  invFun := fun (a,b,c,d)=>(u.symm a,b,c,v.symm d)
  left_inv := by rintro ⟨a,b,c,d⟩; simp
  right_inv := by rintro ⟨a,b,c,d⟩; simp
theorem outer_mapped (s : Finset Cell) (u v w : Q ≃ Q)
    (law : ∀ a d, w (xor4 a d)=xor4 (u a) (v d)) : Mapped s (s.map (outer u v).toEmbedding) := by
  refine ⟨u,Equiv.refl _,Equiv.refl _,v,w,Equiv.refl _,law,fun _ _=>rfl,?_⟩
  intro p
  change p∈s ↔ (outer u v) p∈s.map (outer u v).toEmbedding
  simp
theorem inner_mapped (s : Finset Cell) (u v w : Q ≃ Q)
    (law : ∀ b c, w (xor4 b c)=xor4 (u b) (v c)) : Mapped s (s.map (moveCell u v).toEmbedding) := by
  refine ⟨Equiv.refl _,u,v,Equiv.refl _,Equiv.refl _,w,fun _ _=>rfl,law,?_⟩
  intro p
  change p∈s ↔ (moveCell u v) p∈s.map (moveCell u v).toEmbedding
  simp
private theorem twice : ∀ a b : Q, xor4 (xor4 a b) b=a := by decide +kernel
private theorem selfzero : ∀ a : Q, xor4 a a=0 := by decide +kernel
private theorem zeror : ∀ a : Q, xor4 a 0=a := by decide +kernel
private theorem zerol : ∀ a : Q, xor4 0 a=a := by decide +kernel
private theorem balance : ∀ a b c d : Q, xor4 a b=xor4 c d → xor4 a c=xor4 d b := by decide +kernel
private theorem options : ∀ a b c : Q, a≠0 → b≠0 → c≠0 → a≠b → a≠c → b≠c →
    ∃ k : Fin 6, fromCode (code k) 1=a ∧ fromCode (code k) 2=b ∧ fromCode (code k) 3=c := by decide +kernel
theorem common_linear (u v w : Q ≃ Q) (law : ∀ a d, w (xor4 a d)=xor4 (u a) (v d)) :
    ∃ k : Fin 6, ∀ x : Q, u x=xor4 (fromCode (code k) x) (u 0) ∧ v x=xor4 (fromCode (code k) x) (v 0) := by
  let F : Q → Q := fun x=>xor4 (u x) (u 0)
  have f0 : F 0=0 := selfzero _
  have inj : Function.Injective F := by
    intro a b eq
    apply u.injective
    have same := congrArg (fun q=>xor4 q (u 0)) eq
    simpa only [F,twice] using same
  have nz (x : Q) (ne : x≠0) : F x≠0 := fun eq=>ne (inj (eq.trans f0.symm))
  have diff (x y : Q) (ne : x≠y) : F x≠F y := fun eq=>ne (inj eq)
  obtain ⟨k,h1,h2,h3⟩:=options (F 1) (F 2) (F 3) (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide))
    (diff _ _ (by decide)) (diff _ _ (by decide)) (diff _ _ (by decide))
  have fixed : ∀ m : Fin 6, fromCode (code m) 0=0 := by decide +kernel
  have eqF (x : Q) : fromCode (code k) x=F x := by
    fin_cases x
    · exact (fixed k).trans f0.symm
    · exact h1
    · exact h2
    · exact h3
  refine ⟨k,fun x=>?_⟩
  have eq : xor4 (u x) (v 0)=xor4 (u 0) (v x) := by
    rw [←law,←law,zeror,zerol]
  have both : F x=xor4 (v x) (v 0) := balance _ _ _ _ eq
  constructor
  · rw [eqF]; exact (twice _ _).symm
  · rw [eqF,both,twice]
theorem hits_outer (s : Finset Cell) (hits : Hits s) (u v w : Q ≃ Q)
    (law : ∀ a d, w (xor4 a d)=xor4 (u a) (v d)) : Hits (s.map (outer u v).toEmbedding) := by
  obtain ⟨i,h⟩:=common_linear u v w law
  let act : Fin 13 := ⟨6+i.val,by have := i.isLt; omega⟩
  have lo : ¬act.val<6 := by dsimp [act]; omega
  have hi : act.val<12 := by have := i.isLt; dsimp [act]; omega
  have c : code act=code i := by
    dsimp [act,code]
    rw [show (6+i.val)%6=i.val%6 by omega]
  apply hits_after_relabelling hits act (u 0,0,0,v 0)
  rintro ⟨a,b,c',d⟩
  change (u a,b,c',v d)=shift (action act (a,b,c',d)) (u 0,0,0,v 0)
  simp only [action,if_neg lo,if_pos hi,shift,zeror,c]
  exact Prod.ext (h a).1 (Prod.ext rfl (Prod.ext rfl (h d).2))
end Xor84ShortGlobal
end

-- Xor84GlobalCatalogue
section
namespace Xor84Global
open Sudoku81
theorem decomposeWeights {α : Type} [Fintype α] [DecidableEq α] (n : Nat) :
    ∀ w : α → Nat, ∑ i, w i = n →
      ∃ xs : List α, xs.length = n ∧ ∀ i, xs.count i = w i := by
  classical
  induction n with
  | zero =>
    intro w hw
    refine ⟨[],rfl,?_⟩
    intro i
    have h : w i ≤ ∑ j, w j :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (w j)) (Finset.mem_univ i)
    simp [hw] at h
    simp [h]
  | succ n ih =>
    intro w hw
    obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
      by_contra! h
      have empty : ∑ i, w i = 0 := Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (h j))
      omega
    let tail := fun j => if j=i then w j-1 else w j
    have decomp (j) : w j = tail j + if j=i then 1 else 0 := by
      by_cases hj : j=i
      · subst j; simp [tail]; omega
      · simp [tail,hj]
    have sum : ∑ j, tail j = n := by
      conv at hw => lhs; arg 2; ext j; rw [decomp j]
      rw [Finset.sum_add_distrib] at hw
      have one : (∑ j : α, if j=i then (1:Nat) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ h; simp [h]
        · simp
      omega
    obtain ⟨xs,hn,hc⟩ := ih tail sum
    refine ⟨i::xs,by simp [hn],?_⟩
    intro j
    by_cases hj : i=j
    · subst j; simp [hc,tail]; omega
    · simp [hj,hc,tail,Ne.symm hj]
def pair (i : Nat) : Pair :=
  (⟨(i/4)%4,Nat.mod_lt _ (by decide)⟩,⟨i%4,Nat.mod_lt _ (by decide)⟩)
private def word (i : Nat) : Nat := (if i < 48 then (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0xe4e4e4 else (if i < 2 then 0xb1b1e4 else 0x4e4ee4)) else (if i < 4 then 0x1b1be4 else (if i < 5 then 0xb1e4b1 else 0xe4b1b1))) else (if i < 9 then (if i < 7 then 0x1b4eb1 else (if i < 8 then 0x4e1bb1 else 0x4ee44e)) else (if i < 10 then 0x1bb14e else (if i < 11 then 0xe44e4e else 0xb11b4e)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x1be41b else (if i < 14 then 0x4eb11b else 0xb14e1b)) else (if i < 16 then 0xe41b1b else (if i < 17 then 0xb4b4b4 else 0xe1e1b4))) else (if i < 21 then (if i < 19 then 0x1e1eb4 else (if i < 20 then 0x4b4bb4 else 0xe1b4e1)) else (if i < 22 then 0xb4e1e1 else (if i < 23 then 0x4b1ee1 else 0x1e4be1))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then 0x1eb41e else (if i < 26 then 0x4be11e else 0xb41e1e)) else (if i < 28 then 0xe14b1e else (if i < 29 then 0x4bb44b else 0x1ee14b))) else (if i < 33 then (if i < 31 then 0xe11e4b else (if i < 32 then 0xb44b4b else 0xd8d8d8)) else (if i < 34 then 0x8d8dd8 else (if i < 35 then 0x7272d8 else 0x2727d8)))) else (if i < 42 then (if i < 39 then (if i < 37 then 0x8dd88d else (if i < 38 then 0xd88d8d else 0x27728d)) else (if i < 40 then 0x72278d else (if i < 41 then 0x72d872 else 0x278d72))) else (if i < 45 then (if i < 43 then 0xd87272 else (if i < 44 then 0x8d2772 else 0x27d827)) else (if i < 46 then 0x728d27 else (if i < 47 then 0x8d7227 else 0xd82727)))))) else (if i < 72 then (if i < 60 then (if i < 54 then (if i < 51 then (if i < 49 then 0x787878 else (if i < 50 then 0x2d2d78 else 0xd2d278)) else (if i < 52 then 0x878778 else (if i < 53 then 0x2d782d else 0x782d2d))) else (if i < 57 then (if i < 55 then 0x87d22d else (if i < 56 then 0xd2872d else 0xd278d2)) else (if i < 58 then 0x872dd2 else (if i < 59 then 0x78d2d2 else 0x2d87d2)))) else (if i < 66 then (if i < 63 then (if i < 61 then 0x877887 else (if i < 62 then 0xd22d87 else 0x2dd287)) else (if i < 64 then 0x788787 else (if i < 65 then 0x9c9c9c else 0xc9c99c))) else (if i < 69 then (if i < 67 then 0x36369c else (if i < 68 then 0x63639c else 0xc99cc9)) else (if i < 70 then 0x9cc9c9 else (if i < 71 then 0x6336c9 else 0x3663c9))))) else (if i < 84 then (if i < 78 then (if i < 75 then (if i < 73 then 0x369c36 else (if i < 74 then 0x63c936 else 0x9c3636)) else (if i < 76 then 0xc96336 else (if i < 77 then 0x639c63 else 0x36c963))) else (if i < 81 then (if i < 79 then 0xc93663 else (if i < 80 then 0x9c6363 else 0x6c6c6c)) else (if i < 82 then 0x39396c else (if i < 83 then 0xc6c66c else 0x93936c)))) else (if i < 90 then (if i < 87 then (if i < 85 then 0x396c39 else (if i < 86 then 0x6c3939 else 0x93c639)) else (if i < 88 then 0xc69339 else (if i < 89 then 0xc66cc6 else 0x9339c6))) else (if i < 93 then (if i < 91 then 0x6cc6c6 else (if i < 92 then 0x3993c6 else 0x936c93)) else (if i < 94 then 0xc63993 else (if i < 95 then 0x39c693 else 0x6c9393)))))))
private def marksWord (i : Nat) : Nat := (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x3210 else 0x4210) else (if i < 3 then 0x6210 else 0x7210)) else (if i < 6 then (if i < 5 then 0x2210 else 0x5410) else (if i < 7 then 0x6410 else 0x8410))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x9410 else 0xa410) else (if i < 11 then 0xb410 else 0x4410)) else (if i < 14 then (if i < 13 then 0x7610 else 0x8610) else (if i < 15 then 0x9610 else 0xa610)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0xb610 else 0x6610) else (if i < 19 then 0x9810 else 0xb810)) else (if i < 22 then (if i < 21 then 0xc810 else 0xd810) else (if i < 23 then 0xe810 else 0xf810))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x8810 else 0xba10) else (if i < 27 then 0xea10 else 0xfa10)) else (if i < 30 then (if i < 29 then 0xaa10 else 0x4110) else (if i < 31 then 0x5110 else 0x6110))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x8110 else 0x9110) else (if i < 35 then 0xa110 else 0xb110)) else (if i < 38 then (if i < 37 then 0x1110 else 0xc840) else (if i < 39 then 0xd840 else 0x8840))) else (if i < 44 then (if i < 42 then (if i < 41 then 0xd940 else 0xe940) else (if i < 43 then 0x9940 else 0xea40)) else (if i < 46 then (if i < 45 then 0xfa40 else 0xaa40) else (if i < 47 then 0x9440 else 0xa440)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0xb440 else 0x4440) else (if i < 51 then 0xfa50 else 0xaa50)) else (if i < 54 then (if i < 53 then 0xeb50 else 0xbb50) else (if i < 55 then 0xb550 else 0x5550))) else (if i < 60 then (if i < 58 then (if i < 57 then 0xdb60 else 0xbb60) else (if i < 59 then 0x6660 else 0x1100)) else (if i < 62 then (if i < 61 then 0x4400 else 0x5500) else (if i < 63 then 0x6600 else 0x0))))))
private def anchorWord (i : Nat) : Nat := (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x4 else 0x5) else (if i < 3 then 0x4 else 0x4)) else (if i < 6 then (if i < 5 then 0x4 else 0x2) else (if i < 7 then 0x5 else 0x5))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x2 else 0x2) else (if i < 11 then 0x5 else 0x5)) else (if i < 14 then (if i < 13 then 0x8 else 0x5) else (if i < 15 then 0x4 else 0x4)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x5 else 0x4) else (if i < 19 then 0x2 else 0x2)) else (if i < 22 then (if i < 21 then 0x5 else 0x4) else (if i < 23 then 0x2 else 0x2))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x5 else 0x2) else (if i < 27 then 0x4 else 0x4)) else (if i < 30 then (if i < 29 then 0x4 else 0x5) else (if i < 31 then 0x4 else 0x4))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x5 else 0x4) else (if i < 35 then 0x4 else 0x5)) else (if i < 38 then (if i < 37 then 0x8 else 0x1) else (if i < 39 then 0x1 else 0x1))) else (if i < 44 then (if i < 42 then (if i < 41 then 0x2 else 0x2) else (if i < 43 then 0x1 else 0x1)) else (if i < 46 then (if i < 45 then 0x1 else 0x1) else (if i < 47 then 0x1 else 0x1)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x2 else 0x2) else (if i < 51 then 0x1 else 0x1)) else (if i < 54 then (if i < 53 then 0x2 else 0x1) else (if i < 55 then 0x1 else 0x2))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x1 else 0x1) else (if i < 59 then 0x1 else 0x8)) else (if i < 62 then (if i < 61 then 0x2 else 0x2) else (if i < 63 then 0x1 else 0x1))))))
private def pickWord (i : Nat) : Nat := (if i < 128 then (if i < 64 then (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xddaf55ba6d8b4ea36e97a4d8a4e8b741b70b884918c886403f80 else 0x8c8c446023091880c6060030817c0be45d02f0111108cbb01201) else (if i < 3 then 0x8e0c1062830c17d0ba85f82f21890c0863430a11017680465221 else 0x758bec5fa2f31828c7462a30d1818c4c63630b1ed80808445231)) else (if i < 6 then (if i < 5 then 0xc025e12e093a8bca6052e293b861c30a0b09e00858c285e03884 else 0xcd56c16d55854d8ae6ead7584471538ebd005848d8c685d03b85) else (if i < 7 then 0xdaad4a79977d4e5ddb6b5777444437c01c74c28898c085f23d06 else 0xb6572af557754a9ced179b77c4f882219c54c38818c485f03d16))) else (if i < 12 then (if i < 10 then (if i < 9 then 0xc125c92f4938862c1691811e20be25d130893b8868bc861038a4 else 0xd9af26ea137b4453396be40c08e6deaeed757148a8bf06003d26) else (if i < 11 then 0xcc55a2b64b8347057a81cb45a4da2db6b3758148e8ba86303ba5 else 0xb4d6a2f917734fa0382914cc58a9cf2ef62b794828be86203d46)) else (if i < 14 then (if i < 13 then 0x2da3121831e30b9a60d2f69388baa5f530a93a8798c3061238b4 else 0x72522dbe60c18e45ec96a137a4d55f32ed557047e8c506023d36) else (if i < 15 then 0x70d7d4116cc48d45da2b937724e55d4a760b7847d8c106223d56 else 0xf583869c945b4b4d662b66b824b656d57355804758c706323bb5)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x8c8c446023091880c6060030817c0be45d02f0111108cbb01201 else 0x88846421210108c044021010007c83e01e00e801180882401d80) else (if i < 19 then 0xd903481641320d003042400a00c004001220800000800440232 else 0x6886c02600b0061068814412208086041020901008000460222)) else (if i < 22 then (if i < 21 then 0x248144082039028012008003801880c005005800480201d00f01 else 0x288924472241124094047024011808c44b022800408245e00e81) else (if i < 23 then 0x4089e44d227114001e00e0068030022006223000c08401f00f91 else 0x3c82040e206903c0a004d0270144098006023100808601f20f81))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x5c02c01500a004c00c91200c003809a008023800910282001081 else 0x580ae05402a8119326058029003409c007024000510482101001) else (if i < 27 then 0x6c03401622b9064038013023244009e00a024800d10306201181 else 0x680b605722b10700b20064c9803c0a0009025000610682301101)) else (if i < 30 then (if i < 29 then 0x19a2641220c105882e41502a003481c4482239005804ca021091 else 0x4c88cd98229105c8ac45402a803881a4472241009802ca121011) else (if i < 31 then 0x648384466c9906c0b401702b004081e449225100d8034a321111 else 0x7083241322334680b601602b803c82044a2249006886ca221191))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x8e0c1062830c17d0ba85f82f21890c0863430a11017680465221 else 0xd903481641320d003042400a00c004001220800000800440232) else (if i < 35 then 0x8a043023810407e03c81f40ea08d04282241020118c880401da0 else 0x5884c43620d009082843420c0049020830410211088c4000202)) else (if i < 38 then (if i < 37 then 0x5d02a81640a203909084d403a04d02480608c2008140801010a1 else 0x6d02d05a40bc04109484f404a06502685c403040c144801231a1) else (if i < 39 then 0x590a885742aa13508e84e4042018330853429200414280201021 else 0x690af05b42b403d092850405207108c199409a00494680301121))) else (if i < 44 then (if i < 42 then (if i < 41 then 0x2601100a803c01a00a806405a029010809403a00603a80140f21 else 0x4209b04f827413100d051403204101c80f406a00d0be80240fc1) else (if i < 43 then 0x2a08f0498244119096846822a02508e84a42421050bc80182ea1 else 0x3e01d010806c04508c84c403403d09a85042721090bf00340fa1)) else (if i < 46 then (if i < 45 then 0x1aa2501330c403601104e823c05a02a85780a2006841002650c1 else 0x6600d59c829984201304f825406d0ae85a40b200d8c700165141) else (if i < 47 then 0x4cdb1046ac9403a00f04d824405e0a885682aa0098c3001a5041 else 0x720266d9803543e015050824c0690ac85b40ba0058c5003651c1)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x758bec5fa2f31828c7462a30d1818c4c63630b1ed80808445231 else 0x6886c02600b0061068814412208086041020901008000460222) else (if i < 51 then 0x5884c43620d009082843420c0049020830410211088c4000202 else 0x7983f41f60eb086845423a105085846c22610309180884403db0)) else (if i < 54 then (if i < 53 then 0x2189cc4d603b05582ec1660a3049826a0628c3081804081210b1 else 0x298a0c4f604b05a8b6c1a60bd04d5b2c1c6031489806081031b1) else (if i < 55 then 0x2589ec50605305e8b4c5b62b5018b38c59609a88d80208303131 else 0x1d89ac4e60430518acc5762ab16188c593569308580248203031))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x2289b40ea23d04a80d11310c50558ad417a0a3082803002450d1 else 0x268a140fa25501a33341ca29885d8b6c5a60b308e80684145151) else (if i < 59 then 0x2a89f410a24d04c5b9419a0344598b4c5b60bb08a802843451d1 else 0x1e89d40da2450628a62c68c950518af456a2ab08680484185051)) else (if i < 62 then (if i < 61 then 0x1580d406605b02281340aa03d021814c09603b07580340160f31 else 0x1a898c1160330368a144fa275139820c0f606b07d806c4260fd1) else (if i < 63 then 0x198a2c4c603503a81f410a06d03589ec50627317e804c4360fb1 else 0x2d88cc46a22b01e895449a24511d892c4a6243179802c41a2eb1)))))) else (if i < 96 then (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then 0xc025e12e093a8bca6052e293b861c30a0b09e00858c285e03884 else 0x248144082039028012008003801880c005005800480201d00f01) else (if i < 67 then 0x5d02a81640a203909084d403a04d02480608c2008140801010a1 else 0x2189cc4d603b05582ec1660a3049826a0628c3081804081210b1)) else (if i < 70 then (if i < 69 then 0xbc86042e213b0c005e02e013a085cc2a5e0b8806183080b01e00 else 0x282121080838424a145082839404a0211d08f0518a0c10500584) else (if i < 71 then 0x39490a4d503a85d42aa1650a2808340a01090a94d42480600c28 else 0x55c2ee1670a3821c9ce4d703b881c04181290b94982680620c38))) else (if i < 76 then (if i < 74 then (if i < 73 then 0x99c4c826012801ec0f114113801dc28a07293a05180e807013b8 else 0xa4a52028013043e31f6aa00a0835c2ca08297005981a80801714) else (if i < 75 then 0xb0056029093286855a00fb43c439caaa0a297805d81084901814 else 0xac85812921330b4a3428f8c3d821caea09298005581c84a01794)) else (if i < 78 then (if i < 77 then 0x1ea0f214193849984ca260928051c0ea07093b01d828807213a8 else 0x3e51f5aa08a0ca48521280130059c1aa08097103582c80821704) else (if i < 79 then 0x6875a10fac3c8b0256029013205dc10a4909810398aa80a21784 else 0xb483438f943d4ac8580292933855c1ca4a09790218ae80921804)))) else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 0xcd56c16d55854d8ae6ead7584471538ebd005848d8c685d03b85 else 0x288924472241124094047024011808c44b022800408245e00e81) else (if i < 83 then 0x6d02d05a40bc04109484f404a06502685c403040c144801231a1 else 0x298a0c4f604b05a8b6c1a60bd04d5b2c1c6031489806081031b1)) else (if i < 86 then (if i < 85 then 0x282121080838424a145082839404a0211d08f0518a0c10500584 else 0xcd86c430976b0d8066830b76a08d5c6ef700e847183880b03e80) else (if i < 87 then 0x6dd2d797bed3a41d94ec9747ba0c3c4ea3760846582684622e3a else 0x295a0ac9547aa5a736a979ed2a895061e3560944d5b280602e2a))) else (if i < 92 then (if i < 90 then (if i < 89 then 0xb105292b413083ac95115117a06951eead403945e81280803844 else 0xb1d52fa61b5b03a3156ef74a885e792eb0b64146981e807036ba) else (if i < 91 then 0xc80582ac556306c56600ab65446d514ef3405146d81484a039ba else 0xb07e80295d4b4d403628e8c7595a720ef6004945a8a084903b15)) else (if i < 94 then (if i < 93 then 0x2aa1d2551b7b0a5a58c2b613083d534ead603842582f00823854 else 0x2a59d5af54a8da5758aa61b5a02552f7f0964043d834807236aa) else (if i < 95 then 0x6c7ea14eac749d00582a97d4a4415ad7b620484418ad04923b05 else 0xcc2b63ca96554b07e402c75620295b6eb360504298b680a239aa))))) else (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 0xdaad4a79977d4e5ddb6b5777444437c01c74c28898c085f23d06 else 0x4089e44d227114001e00e0068030022006223000c08401f00f91) else (if i < 99 then 0x590a885742aa13508e84e4042018330853429200414280201021 else 0x2589ec50605305e8b4c5b62b5018b38c59609a88d80208303131)) else (if i < 102 then (if i < 101 then 0x39490a4d503a85d42aa1650a2808340a01090a94d42480600c28 else 0x6dd2d797bed3a41d94ec9747ba0c3c4ea3760846582684622e3a) else (if i < 103 then 0xd585d279616d4e635f6b6b75207cb7402275028718b085101f00 else 0x3831a1900c78634b1c5902c7967c33e5830e10618b0c18c00886))) else (if i < 108 then (if i < 106 then (if i < 105 then 0xa62508294132436c11116117203cb5480f74a285a81080d01744 else 0xd185326933634423136b676b0840b6d6c974b286d89c80e01abb) else (if i < 107 then 0xb1fccb69bd5d05cfe0ec9b444438b5f68a76aa86988e84f016da else 0xa4f52a78014d0e402e7d08c6d834b7319076ba85e89a85001cbb)) else (if i < 110 then (if i < 109 then 0x26a1125731830a685742c693243c35b51a743a82982a84e237d4 else 0x4259b5b90cb98e00537a9334a040372c17be6a84182e84d23ccb) else (if i < 111 then 0x5875ca4dac449a54ccb69934203435d256bc4293d8a884f23529 else 0xd982c390964d4a4f58ff4614c43836ac1b74729258ac85023b55)))) else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 0xb6572af557754a9ced179b77c4f882219c54c38818c485f03d16 else 0x3c82040e206903c0a004d0270144098006023100808601f20f81) else (if i < 115 then 0x690af05b42b403d092850405207108c199409a00494680301121 else 0x1d89ac4e60430518acc5762ab16188c593569308580248203031)) else (if i < 118 then (if i < 117 then 0x55c2ee1670a3821c9ce4d703b881c04181290b94982680620c38 else 0x295a0ac9547aa5a736a979ed2a895061e3560944d5b280602e2a) else (if i < 119 then 0x3831a1900c78634b1c5902c7967c33e5830e10618b0c18c00886 else 0xbe5735b697530bacea839416c4e883e1a255038618b885103f10))) else (if i < 124 then (if i < 122 then (if i < 121 then 0xae05302c4933422c9311711820b621e59a543b85589480e037c4 else 0xa6770429134b0363216f92cb88e50205979e6b85d8a080d03cdb) else (if i < 123 then 0xb17d23b4414d458f6c810b64c4d501c59b547395989285003b45 else 0x99ed2e69b3430b9cac78d8c459bac9a5969c4395189e84f03539)) else (if i < 126 then (if i < 125 then 0x22a1b21631730a185352961334a981e18f54a382182d00d21754 else 0x265215b656b18a6ce882913624da5a018954b383983684e21aab) else (if i < 127 then 0x5c7f2410ac6c8a5cd23b8214c0e6b1a19056bb8358af05021cab else 0xc15ae3c99445499ed8be99d5c0be51c18a56ab81d8b484f216ca))))))) else (if i < 192 then (if i < 160 then (if i < 144 then (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then 0xc125c92f4938862c1691811e20be25d130893b8868bc861038a4 else 0x5c02c01500a004c00c91200c003809a008023800910282001081) else (if i < 131 then 0x2601100a803c01a00a806405a029010809403a00603a80140f21 else 0x2289b40ea23d04a80d11310c50558ad417a0a3082803002450d1)) else (if i < 134 then (if i < 133 then 0x99c4c826012801ec0f114113801dc28a07293a05180e807013b8 else 0xb105292b413083ac95115117a06951eead403945e81280803844) else (if i < 135 then 0xa62508294132436c11116117203cb5480f74a285a81080d01744 else 0xae05302c4933422c9311711820b621e59a543b85589480e037c4))) else (if i < 140 then (if i < 138 then (if i < 137 then 0xbe05d030813b486cbc961138a0c105c82f413806281681801e20 else 0x3849a2081238809302920110895c42c21510a084c40c81200c08) else (if i < 139 then 0x29210909483a40623a90148f252621110a883c41a20a806485a4 else 0x55ead617b0a3c82c031024d0d922c9b60eb23d84a80d01300c58)) else (if i < 142 then (if i < 141 then 0x1da28b07313a451e0e907113b499a4c926112801e80f01401388 else 0x6971edad483985ec1290813840b125282b413003a895015017a4) else (if i < 143 then 0x3cd5490f6ca2c5ac1090d11740a6050829493203681101601724 else 0xb601e69a5c3b455e9490e137c0ae05312c413382289301701824)))) else (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 0xd9af26ea137b4453396be40c08e6deaeed757148a8bf06003d26 else 0x580ae05402a8119326058029003409c007024000510482101001) else (if i < 147 then 0x4209b04f827413100d051403204101c80f406a00d0be80240fc1 else 0x268a140fa25501a33341ca29885d8b6c5a60b308e80684145151)) else (if i < 150 then (if i < 149 then 0xa4a52028013043e31f6aa00a0835c2ca08297005981a80801714 else 0xb1d52fa61b5b03a3156ef74a885e792eb0b64146981e807036ba) else (if i < 151 then 0xd185326933634423136b676b0840b6d6c974b286d89c80e01abb else 0xa6770429134b0363216f92cb88e50205979e6b85d8a080d03cdb))) else (if i < 156 then (if i < 154 then (if i < 153 then 0x3849a2081238809302920110895c42c21510a084c40c81200c08 else 0xd5af342e336b47e3456ba41008e4b6ceef75500728a281803f20) else (if i < 155 then 0x6dfaefd67cd3e0d3c76e2b40a442d9368ab67da6680d05302e5a else 0x3932098d4c7a67d3069df8c1263632118e8c7c61a3188064c8a6)) else (if i < 158 then (if i < 157 then 0x25a2f208338503d334fad68388a5858d2b613042a81d055037b4 else 0x5971adae124193532cfae32409a44d26661b4003e89f05403509) else (if i < 159 then 0x40df298d6cbc84132eff9a0688e08532697d4804281b05703c9b else 0xda8206d65c4b439336ff56a709a6768c2c75494268a105603b35))))) else (if i < 176 then (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then 0xcc55a2b64b8347057a81cb45a4da2db6b3758148e8ba86303ba5 else 0x6c03401622b9064038013023244009e00a024800d10306201181) else (if i < 163 then 0x2a08f0498244119096846822a02508e84a42421050bc80182ea1 else 0x2a89f410a24d04c5b9419a0344598b4c5b60bb08a802843451d1)) else (if i < 166 then (if i < 165 then 0xb0056029093286855a00fb43c439caaa0a297805d81084901814 else 0xc80582ac556306c56600ab65446d514ef3405146d81484a039ba) else (if i < 167 then 0xb1fccb69bd5d05cfe0ec9b444438b5f68a76aa86988e84f016da else 0xb17d23b4414d458f6c810b64c4d501c59b547395989285003b45))) else (if i < 172 then (if i < 170 then (if i < 169 then 0x29210909483a40623a90148f252621110a883c41a20a806485a4 else 0x6dfaefd67cd3e0d3c76e2b40a442d9368ab67da6680d05302e5a) else (if i < 171 then 0xcdae06f6816d08c5ee823b6ea4d9060ef3016807281685c01ea0 else 0x285922901678a885462c34e0c458f2e7db14d0a4c58c85900e0a)) else (if i < 174 then (if i < 173 then 0x29a2ab4e337d03c55b41a7c3a4a6a5742c613282681105721834 else 0x6d79cdb54a719405ed0167c4a4d10537ac554844289305623b25) else (if i < 175 then 0x28dde28e6caad245606d77e424a474cb6c155803e80f05a0168a else 0xcd2946db5e534285e6d5b7e524b17d8ff2016002a89505b0198a)))) else (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 0xb4d6a2f917734fa0382914cc58a9cf2ef62b794828be86203d46 else 0x680b605722b10700b20064c9803c0a0009025000610682301101) else (if i < 179 then 0x3e01d010806c04508c84c403403d09a85042721090bf00340fa1 else 0x1e89d40da2450628a62c68c950518af456a2ab08680484185051)) else (if i < 182 then (if i < 181 then 0xac85812921330b4a3428f8c3d821caea09298005581c84a01794 else 0xb07e80295d4b4d403628e8c7595a720ef6004945a8a084903b15) else (if i < 183 then 0xa4f52a78014d0e402e7d08c6d834b7319076ba85e89a85001cbb else 0x99ed2e69b3430b9cac78d8c459bac9a5969c4395189e84f03539))) else (if i < 188 then (if i < 186 then (if i < 185 then 0x55ead617b0a3c82c031024d0d922c9b60eb23d84a80d01300c58 else 0x3932098d4c7a67d3069df8c1263632118e8c7c61a3188064c8a6) else (if i < 187 then 0x285922901678a885462c34e0c458f2e7db14d0a4c58c85900e0a else 0xbcd6c6f96d534ea04429f4d058b9cf203501694628a285c03f40)) else (if i < 190 then (if i < 189 then 0x21a2d20d31750a9a1e28f4ca3ca1853429693302281b01621734 else 0x5d7a0db980698e5b202cd4cbd8a6cf00295d490368a101723c8b) else (if i < 191 then 0x24d6c2d06cb48d8d922904cb58a5cd2a74016043a81d01b03a8b else 0xc05926975e434bcd142ce4cabd99ed27ac1f5901e89f01a0369a)))))) else (if i < 224 then (if i < 208 then (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then 0x2da3121831e30b9a60d2f69388baa5f530a93a8798c3061238b4 else 0x19a2641220c105882e41502a003481c4482239005804ca021091) else (if i < 195 then 0x1aa2501330c403601104e823c05a02a85780a2006841002650c1 else 0x1580d406605b02281340aa03d021814c09603b07580340160f31)) else (if i < 198 then (if i < 197 then 0x1ea0f214193849984ca260928051c0ea07093b01d828807213a8 else 0x2aa1d2551b7b0a5a58c2b613083d534ead603842582f00823854) else (if i < 199 then 0x26a1125731830a685742c693243c35b51a743a82982a84e237d4 else 0x22a1b21631730a185352961334a981e18f54a382182d00d21754))) else (if i < 204 then (if i < 202 then (if i < 201 then 0x1da28b07313a451e0e907113b499a4c926112801e80f01401388 else 0x25a2f208338503d334fad68388a5858d2b613042a81d055037b4) else (if i < 203 then 0x29a2ab4e337d03c55b41a7c3a4a6a5742c613282681105721834 else 0x21a2d20d31750a9a1e28f4ca3ca1853429693302281b01621734)) else (if i < 206 then (if i < 205 then 0x79ac3261338b0ba85f430a13a4b9860c2f613842d83101821e30 else 0x5a04da03109934c1c6483239858c2e6151aa0c1982661220c18) else (if i < 207 then 0x6a412026d0c95a42ab5790a2c3641124e923c81a82501320c48 else 0x75a0350168f3521a14d09683b422a1350aa83d41580d506685b4)))) else (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 0x72522dbe60c18e45ec96a137a4d55f32ed557047e8c506023d36 else 0x4c88cd98229105c8ac45402a803881a4472241009802ca121011) else (if i < 211 then 0x6600d59c829984201304f825406d0ae85a40b200d8c700165141 else 0x1a898c1160330368a144fa275139820c0f606b07d806c4260fd1)) else (if i < 214 then (if i < 213 then 0x3e51f5aa08a0ca48521280130059c1aa08097103582c80821704 else 0x2a59d5af54a8da5758aa61b5a02552f7f0964043d834807236aa) else (if i < 215 then 0x4259b5b90cb98e00537a9334a040372c17be6a84182e84d23ccb else 0x265215b656b18a6ce882913624da5a018954b383983684e21aab))) else (if i < 220 then (if i < 218 then (if i < 217 then 0x6971edad483985ec1290813840b125282b413003a895015017a4 else 0x5971adae124193532cfae32409a44d26661b4003e89f05403509) else (if i < 219 then 0x6d79cdb54a719405ed0167c4a4d10537ac554844289305623b25 else 0x5d7a0db980698e5b202cd4cbd8a6cf00295d490368a101723c8b)) else (if i < 222 then (if i < 221 then 0x5a04da03109934c1c6483239858c2e6151aa0c1982661220c18 else 0x8a53f5ba61018e606a96e136a4d95f21af555044583905823f30) else (if i < 223 then 0xdbbed9fac13641b1cd8d6c7b642b1b58eac7d63180d5866c8b6 else 0x8e586de2940b45d7b6bd65cd2e265212ca967ca1a8b301322e4a))))) else (if i < 240 then (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then 0x70d7d4116cc48d45da2b937724e55d4a760b7847d8c106223d56 else 0x648384466c9906c0b401702b004081e449225100d8034a321111) else (if i < 227 then 0x4cdb1046ac9403a00f04d824405e0a885682aa0098c3001a5041 else 0x198a2c4c603503a81f410a06d03589ec50627317e804c4360fb1)) else (if i < 230 then (if i < 229 then 0x6875a10fac3c8b0256029013205dc10a4909810398aa80a21784 else 0x6c7ea14eac749d00582a97d4a4415ad7b620484418ad04923b05) else (if i < 231 then 0x5875ca4dac449a54ccb69934203435d256bc4293d8a884f23529 else 0x5c7f2410ac6c8a5cd23b8214c0e6b1a19056bb8358af05021cab))) else (if i < 236 then (if i < 234 then (if i < 233 then 0x3cd5490f6ca2c5ac1090d11740a6050829493203681101601724 else 0x40df298d6cbc84132eff9a0688e08532697d4804281b05703c9b) else (if i < 235 then 0x28dde28e6caad245606d77e424a474cb6c155803e80f05a0168a else 0x24d6c2d06cb48d8d922904cb58a5cd2a74016043a81d01b03a8b)) else (if i < 238 then (if i < 237 then 0x6a412026d0c95a42ab5790a2c3641124e923c81a82501320c48 else 0xdbbed9fac13641b1cd8d6c7b642b1b58eac7d63180d5866c8b6) else (if i < 239 then 0x88d7541f6d048d85de2b94d524e485ca750b684458b105c23f50 else 0x8cdc46836e0d424d146d03679a5c7ac39b1ed0e198a66d920e1a)))) else (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 0xf583869c945b4b4d662b66b824b656d57355804758c706323bb5 else 0x7083241322334680b601602b803c82044a2249006886ca221191) else (if i < 243 then 0x720266d9803543e015050824c0690ac85b40ba0058c5003651c1 else 0x2d88cc46a22b01e895449a24511d892c4a6243179802c41a2eb1)) else (if i < 246 then (if i < 245 then 0xb483438f943d4ac8580292933855c1ca4a09790218ae80921804 else 0xcc2b63ca96554b07e402c75620295b6eb360504298b680a239aa) else (if i < 247 then 0xd982c390964d4a4f58ff4614c43836ac1b74729258ac85023b55 else 0xc15ae3c99445499ed8be99d5c0be51c18a56ab81d8b484f216ca))) else (if i < 252 then (if i < 250 then (if i < 249 then 0xb601e69a5c3b455e9490e137c0ae05312c413382289301701824 else 0xda8206d65c4b439336ff56a709a6768c2c75494268a105603b35) else (if i < 251 then 0xcd2946db5e534285e6d5b7e524b17d8ff2016002a89505b0198a else 0xc05926975e434bcd142ce4cabd99ed27ac1f5901e89f01a0369a)) else (if i < 254 then (if i < 253 then 0x75a0350168f3521a14d09683b422a1350aa83d41580d506685b4 else 0x8e586de2940b45d7b6bd65cd2e265212ca967ca1a8b301322e4a) else (if i < 255 then 0x8cdc46836e0d424d146d03679a5c7ac39b1ed0e198a66d920e1a else 0xdd8466e396eb4c05e6976a16c0c15ecc330b6902d8b901c21eb0))))))))
def marks (c : Fin 64) : List Pair :=
  [pair (marksWord c %16),pair ((marksWord c >>> 4)%16),
   pair ((marksWord c >>> 8)%16),pair ((marksWord c >>>12)%16)]
def anchor (c : Fin 64) : Pair := pair (anchorWord c)
theorem anchor_free : ∀ c : Fin 64, (marks c).count (anchor c)=0 := by decide +kernel
private def row (m : Fin 96) := fromCode (word m %256)
private def col (m : Fin 96) := fromCode ((word m >>>8)%256)
private def digit (m : Fin 96) := fromCode ((word m >>>16)%256)
def act (m : Fin 96) (j : Pair) : Pair := (row m j.1,col m j.2)
private def legal (m : Fin 96) : Prop :=
  Function.Bijective (row m) ∧ Function.Bijective (col m) ∧ Function.Bijective (digit m) ∧
  ∀ a d, digit m (xor4 a d)=xor4 (row m a) (col m d)
private instance (m : Fin 96) : Decidable (legal m) := by
  unfold legal Function.Bijective Function.Injective Function.Surjective
  infer_instance
private theorem good0 : legal 0 := by decide +kernel
private theorem good1 : legal 1 := by decide +kernel
private theorem good2 : legal 2 := by decide +kernel
private theorem good3 : legal 3 := by decide +kernel
private theorem good4 : legal 4 := by decide +kernel
private theorem good5 : legal 5 := by decide +kernel
private theorem good6 : legal 6 := by decide +kernel
private theorem good7 : legal 7 := by decide +kernel
private theorem good8 : legal 8 := by decide +kernel
private theorem good9 : legal 9 := by decide +kernel
private theorem good10 : legal 10 := by decide +kernel
private theorem good11 : legal 11 := by decide +kernel
private theorem good12 : legal 12 := by decide +kernel
private theorem good13 : legal 13 := by decide +kernel
private theorem good14 : legal 14 := by decide +kernel
private theorem good15 : legal 15 := by decide +kernel
private theorem good16 : legal 16 := by decide +kernel
private theorem good17 : legal 17 := by decide +kernel
private theorem good18 : legal 18 := by decide +kernel
private theorem good19 : legal 19 := by decide +kernel
private theorem good20 : legal 20 := by decide +kernel
private theorem good21 : legal 21 := by decide +kernel
private theorem good22 : legal 22 := by decide +kernel
private theorem good23 : legal 23 := by decide +kernel
private theorem good24 : legal 24 := by decide +kernel
private theorem good25 : legal 25 := by decide +kernel
private theorem good26 : legal 26 := by decide +kernel
private theorem good27 : legal 27 := by decide +kernel
private theorem good28 : legal 28 := by decide +kernel
private theorem good29 : legal 29 := by decide +kernel
private theorem good30 : legal 30 := by decide +kernel
private theorem good31 : legal 31 := by decide +kernel
private theorem good32 : legal 32 := by decide +kernel
private theorem good33 : legal 33 := by decide +kernel
private theorem good34 : legal 34 := by decide +kernel
private theorem good35 : legal 35 := by decide +kernel
private theorem good36 : legal 36 := by decide +kernel
private theorem good37 : legal 37 := by decide +kernel
private theorem good38 : legal 38 := by decide +kernel
private theorem good39 : legal 39 := by decide +kernel
private theorem good40 : legal 40 := by decide +kernel
private theorem good41 : legal 41 := by decide +kernel
private theorem good42 : legal 42 := by decide +kernel
private theorem good43 : legal 43 := by decide +kernel
private theorem good44 : legal 44 := by decide +kernel
private theorem good45 : legal 45 := by decide +kernel
private theorem good46 : legal 46 := by decide +kernel
private theorem good47 : legal 47 := by decide +kernel
private theorem good48 : legal 48 := by decide +kernel
private theorem good49 : legal 49 := by decide +kernel
private theorem good50 : legal 50 := by decide +kernel
private theorem good51 : legal 51 := by decide +kernel
private theorem good52 : legal 52 := by decide +kernel
private theorem good53 : legal 53 := by decide +kernel
private theorem good54 : legal 54 := by decide +kernel
private theorem good55 : legal 55 := by decide +kernel
private theorem good56 : legal 56 := by decide +kernel
private theorem good57 : legal 57 := by decide +kernel
private theorem good58 : legal 58 := by decide +kernel
private theorem good59 : legal 59 := by decide +kernel
private theorem good60 : legal 60 := by decide +kernel
private theorem good61 : legal 61 := by decide +kernel
private theorem good62 : legal 62 := by decide +kernel
private theorem good63 : legal 63 := by decide +kernel
private theorem good64 : legal 64 := by decide +kernel
private theorem good65 : legal 65 := by decide +kernel
private theorem good66 : legal 66 := by decide +kernel
private theorem good67 : legal 67 := by decide +kernel
private theorem good68 : legal 68 := by decide +kernel
private theorem good69 : legal 69 := by decide +kernel
private theorem good70 : legal 70 := by decide +kernel
private theorem good71 : legal 71 := by decide +kernel
private theorem good72 : legal 72 := by decide +kernel
private theorem good73 : legal 73 := by decide +kernel
private theorem good74 : legal 74 := by decide +kernel
private theorem good75 : legal 75 := by decide +kernel
private theorem good76 : legal 76 := by decide +kernel
private theorem good77 : legal 77 := by decide +kernel
private theorem good78 : legal 78 := by decide +kernel
private theorem good79 : legal 79 := by decide +kernel
private theorem good80 : legal 80 := by decide +kernel
private theorem good81 : legal 81 := by decide +kernel
private theorem good82 : legal 82 := by decide +kernel
private theorem good83 : legal 83 := by decide +kernel
private theorem good84 : legal 84 := by decide +kernel
private theorem good85 : legal 85 := by decide +kernel
private theorem good86 : legal 86 := by decide +kernel
private theorem good87 : legal 87 := by decide +kernel
private theorem good88 : legal 88 := by decide +kernel
private theorem good89 : legal 89 := by decide +kernel
private theorem good90 : legal 90 := by decide +kernel
private theorem good91 : legal 91 := by decide +kernel
private theorem good92 : legal 92 := by decide +kernel
private theorem good93 : legal 93 := by decide +kernel
private theorem good94 : legal 94 := by decide +kernel
private theorem good95 : legal 95 := by decide +kernel
theorem move_good : ∀ m : Fin 96, legal m := by
  intro m
  fin_cases m
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
  · exact good38
  · exact good39
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
  · exact good45
  · exact good46
  · exact good47
  · exact good48
  · exact good49
  · exact good50
  · exact good51
  · exact good52
  · exact good53
  · exact good54
  · exact good55
  · exact good56
  · exact good57
  · exact good58
  · exact good59
  · exact good60
  · exact good61
  · exact good62
  · exact good63
  · exact good64
  · exact good65
  · exact good66
  · exact good67
  · exact good68
  · exact good69
  · exact good70
  · exact good71
  · exact good72
  · exact good73
  · exact good74
  · exact good75
  · exact good76
  · exact good77
  · exact good78
  · exact good79
  · exact good80
  · exact good81
  · exact good82
  · exact good83
  · exact good84
  · exact good85
  · exact good86
  · exact good87
  · exact good88
  · exact good89
  · exact good90
  · exact good91
  · exact good92
  · exact good93
  · exact good94
  · exact good95
private def lookup (b c d : Pair) : Nat :=
  let k := pairIndex b+16*pairIndex c+256*pairIndex d
  (pickWord (k/16) >>> (13*(k%16)))%8192
def whichMove (b c d : Pair) : Fin 96 :=
  ⟨(lookup b c d%128)%96,Nat.mod_lt _ (by decide)⟩
def whichCase (b c d : Pair) : Fin 64 :=
  ⟨(lookup b c d/128)%64,Nat.mod_lt _ (by decide)⟩
def matchCase (b c d : Pair) : Prop :=
  (([(0,0),b,c,d] : List Pair).map (act (whichMove b c d))).Perm (marks (whichCase b c d))
private instance (b c d : Pair) : Decidable (matchCase b c d) := by
  unfold matchCase
  infer_instance
end Xor84Global
end

-- Xor84GlobalCases
section
namespace Xor84Global
open Sudoku81
def Normalized (c : Fin 64) (t : Finset Cell) : Prop :=
  (∀ j, (selected t true j).card=5+(marks c).count j) ∧
  (∀ b d : Q, ((anchor c).1,b,d,(anchor c).2)∈t ↔ canonical.testBit (pairIndex (b,d))=true)
def InOrbit (sizes : Pair → Nat) (c : Fin 64) : Prop :=
  ∃ a : Pair, ∃ m : Fin 96, ∀ j, sizes j = 5+(marks c).count (act m (xor4 j.1 a.1,xor4 j.2 a.2))
end Xor84Global
end

-- Xor84GlobalOpposite
section
namespace Xor84Global
open Sudoku81
private def transposeCell : Cell ≃ Cell where
  toFun := fun (a,b,c,d)=>(c,d,a,b)
  invFun := fun (a,b,c,d)=>(c,d,a,b)
  left_inv := by rintro ⟨a,b,c,d⟩; rfl
  right_inv := by rintro ⟨a,b,c,d⟩; rfl
private theorem counts_across (s : Finset Cell) (j : Pair) :
    (selected (s.map transposeCell.toEmbedding) true j).card=(selected s false (Prod.swap j)).card := by
  have h : selected (s.map transposeCell.toEmbedding) true j =
      (selected s false (Prod.swap j)).map (Equiv.prodComm _ _).toEmbedding := by
    ext p
    rcases j with ⟨a,d⟩
    rcases p with ⟨b,c⟩
    simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map_equiv]
    rfl
  rw [h,Finset.card_map]
def transposeClues (s : Finset Cell) := s.map transposeCell.toEmbedding
theorem transposeClues_card (s : Finset Cell) : (transposeClues s).card = s.card :=
  Finset.card_map _
theorem transposeClues_panel (s : Finset Cell) (j : Pair) :
    (selected (transposeClues s) true j).card=(selected s false j.swap).card :=
  counts_across s j
def oppositeSizes (s : Finset Cell) (j : Pair) := (selected s false (Prod.swap j)).card
/-- The first 60 weight classes need no opposite filter. Three surviving
    classes may use those three or class 56. Class 56 only needs itself. -/
def stage (c : Fin 64) : Nat := if c=56 then 2 else if c=12 ∨ c=13 ∨ c=40 then 1 else 0
end Xor84Global
end

-- Xor84GlobalEight
section
namespace Xor84Global
open Sudoku81
def hardMask (i : Fin 8) : Nat := (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0x1482 else 0x1824) else (if i.val < 3 then 0x2418 else 0x2841)) else (if i.val < 6 then (if i.val < 5 then 0x4128 else 0x4281) else (if i.val < 7 then 0x8142 else 0x8214)))
private def packedPoints (i : Fin 8) : Nat := (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0xca71 else 0xcb52) else (if i.val < 3 then 0xda43 else 0xdb60)) else (if i.val < 6 then (if i.val < 5 then 0xe853 else 0xe970) else (if i.val < 7 then 0xf861 else 0xf942)))
private def hardPoints (i : Fin 8) : List Pair :=
  [pair (packedPoints i %16),pair ((packedPoints i >>>4)%16),
    pair ((packedPoints i >>>8)%16),pair ((packedPoints i >>>12)%16)]
private def physical (a : Pair) (m : Fin 96) (j : Pair) : Pair :=
  act m (xor4 j.2 a.1,xor4 j.1 a.2)
private def hint (m : Fin 96) : Nat := (if m.val < 48 then (if m.val < 24 then (if m.val < 12 then (if m.val < 6 then (if m.val < 3 then (if m.val < 1 then 0xc6aab154e395 else (if m.val < 2 then 0x39554eab1c6a else 0xab1c6a39554e)) else (if m.val < 4 then 0x54e395c6aab1 else (if m.val < 5 then 0xab1c6a39554e else 0x54e395c6aab1))) else (if m.val < 9 then (if m.val < 7 then 0xc6aab154e395 else (if m.val < 8 then 0x39554eab1c6a else 0x54e395c6aab1)) else (if m.val < 10 then 0xab1c6a39554e else (if m.val < 11 then 0x39554eab1c6a else 0xc6aab154e395)))) else (if m.val < 18 then (if m.val < 15 then (if m.val < 13 then 0x39554eab1c6a else (if m.val < 14 then 0xc6aab154e395 else 0x54e395c6aab1)) else (if m.val < 16 then 0xab1c6a39554e else (if m.val < 17 then 0xec481f7e013b else 0x7e013bec481f))) else (if m.val < 21 then (if m.val < 19 then 0x81fec413b7e0 else (if m.val < 20 then 0x13b7e081fec4 else 0x81fec413b7e0)) else (if m.val < 22 then 0x13b7e081fec4 else (if m.val < 23 then 0xec481f7e013b else 0x7e013bec481f))))) else (if m.val < 36 then (if m.val < 30 then (if m.val < 27 then (if m.val < 25 then 0x13b7e081fec4 else (if m.val < 26 then 0x81fec413b7e0 else 0x7e013bec481f)) else (if m.val < 28 then 0xec481f7e013b else (if m.val < 29 then 0x7e013bec481f else 0xec481f7e013b))) else (if m.val < 33 then (if m.val < 31 then 0x13b7e081fec4 else (if m.val < 32 then 0x81fec413b7e0 else 0xec481f7e013b)) else (if m.val < 34 then 0x13b7e081fec4 else (if m.val < 35 then 0x7e013bec481f else 0x81fec413b7e0)))) else (if m.val < 42 then (if m.val < 39 then (if m.val < 37 then 0x7e013bec481f else (if m.val < 38 then 0x81fec413b7e0 else 0xec481f7e013b)) else (if m.val < 40 then 0x13b7e081fec4 else (if m.val < 41 then 0x81fec413b7e0 else 0x7e013bec481f))) else (if m.val < 45 then (if m.val < 43 then 0x13b7e081fec4 else (if m.val < 44 then 0xec481f7e013b else 0x13b7e081fec4)) else (if m.val < 46 then 0xec481f7e013b else (if m.val < 47 then 0x81fec413b7e0 else 0x7e013bec481f)))))) else (if m.val < 72 then (if m.val < 60 then (if m.val < 54 then (if m.val < 51 then (if m.val < 49 then 0xc6aab154e395 else (if m.val < 50 then 0x54e395c6aab1 else 0x39554eab1c6a)) else (if m.val < 52 then 0xab1c6a39554e else (if m.val < 53 then 0x39554eab1c6a else 0xab1c6a39554e))) else (if m.val < 57 then (if m.val < 55 then 0xc6aab154e395 else (if m.val < 56 then 0x54e395c6aab1 else 0xab1c6a39554e)) else (if m.val < 58 then 0x39554eab1c6a else (if m.val < 59 then 0x54e395c6aab1 else 0xc6aab154e395)))) else (if m.val < 66 then (if m.val < 63 then (if m.val < 61 then 0x54e395c6aab1 else (if m.val < 62 then 0xc6aab154e395 else 0xab1c6a39554e)) else (if m.val < 64 then 0x39554eab1c6a else (if m.val < 65 then 0xc6aab154e395 else 0xab1c6a39554e))) else (if m.val < 69 then (if m.val < 67 then 0x54e395c6aab1 else (if m.val < 68 then 0x39554eab1c6a else 0x54e395c6aab1)) else (if m.val < 70 then 0x39554eab1c6a else (if m.val < 71 then 0xc6aab154e395 else 0xab1c6a39554e))))) else (if m.val < 84 then (if m.val < 78 then (if m.val < 75 then (if m.val < 73 then 0x39554eab1c6a else (if m.val < 74 then 0x54e395c6aab1 else 0xab1c6a39554e)) else (if m.val < 76 then 0xc6aab154e395 else (if m.val < 77 then 0xab1c6a39554e else 0xc6aab154e395))) else (if m.val < 81 then (if m.val < 79 then 0x39554eab1c6a else (if m.val < 80 then 0x54e395c6aab1 else 0xec481f7e013b)) else (if m.val < 82 then 0x81fec413b7e0 else (if m.val < 83 then 0x13b7e081fec4 else 0x7e013bec481f)))) else (if m.val < 90 then (if m.val < 87 then (if m.val < 85 then 0x13b7e081fec4 else (if m.val < 86 then 0x7e013bec481f else 0xec481f7e013b)) else (if m.val < 88 then 0x81fec413b7e0 else (if m.val < 89 then 0x7e013bec481f else 0x13b7e081fec4))) else (if m.val < 93 then (if m.val < 91 then 0x81fec413b7e0 else (if m.val < 92 then 0xec481f7e013b else 0x81fec413b7e0)) else (if m.val < 94 then 0xec481f7e013b else (if m.val < 95 then 0x7e013bec481f else 0x13b7e081fec4)))))))
private def choose (a : Pair) (m : Fin 96) : Fin 8 :=
  ⟨(hint m >>> (3*pairIndex a))%8,Nat.mod_lt _ (by decide)⟩
private def represents (a : Pair) (m : Fin 96) : Prop :=
  ((hardPoints (choose a m)).map (physical a m)).Perm (marks 56)
private instance (a : Pair) (m : Fin 96) : Decidable (represents a m) := by
  unfold represents; infer_instance
private theorem represents0 : ∀ a : Pair, represents a 0 := by decide +kernel
private theorem represents1 : ∀ a : Pair, represents a 1 := by decide +kernel
private theorem represents2 : ∀ a : Pair, represents a 2 := by decide +kernel
private theorem represents3 : ∀ a : Pair, represents a 3 := by decide +kernel
private theorem represents4 : ∀ a : Pair, represents a 4 := by decide +kernel
private theorem represents5 : ∀ a : Pair, represents a 5 := by decide +kernel
private theorem represents6 : ∀ a : Pair, represents a 6 := by decide +kernel
private theorem represents7 : ∀ a : Pair, represents a 7 := by decide +kernel
private theorem represents8 : ∀ a : Pair, represents a 8 := by decide +kernel
private theorem represents9 : ∀ a : Pair, represents a 9 := by decide +kernel
private theorem represents10 : ∀ a : Pair, represents a 10 := by decide +kernel
private theorem represents11 : ∀ a : Pair, represents a 11 := by decide +kernel
private theorem represents12 : ∀ a : Pair, represents a 12 := by decide +kernel
private theorem represents13 : ∀ a : Pair, represents a 13 := by decide +kernel
private theorem represents14 : ∀ a : Pair, represents a 14 := by decide +kernel
private theorem represents15 : ∀ a : Pair, represents a 15 := by decide +kernel
private theorem represents16 : ∀ a : Pair, represents a 16 := by decide +kernel
private theorem represents17 : ∀ a : Pair, represents a 17 := by decide +kernel
private theorem represents18 : ∀ a : Pair, represents a 18 := by decide +kernel
private theorem represents19 : ∀ a : Pair, represents a 19 := by decide +kernel
private theorem represents20 : ∀ a : Pair, represents a 20 := by decide +kernel
private theorem represents21 : ∀ a : Pair, represents a 21 := by decide +kernel
private theorem represents22 : ∀ a : Pair, represents a 22 := by decide +kernel
private theorem represents23 : ∀ a : Pair, represents a 23 := by decide +kernel
private theorem represents24 : ∀ a : Pair, represents a 24 := by decide +kernel
private theorem represents25 : ∀ a : Pair, represents a 25 := by decide +kernel
private theorem represents26 : ∀ a : Pair, represents a 26 := by decide +kernel
private theorem represents27 : ∀ a : Pair, represents a 27 := by decide +kernel
private theorem represents28 : ∀ a : Pair, represents a 28 := by decide +kernel
private theorem represents29 : ∀ a : Pair, represents a 29 := by decide +kernel
private theorem represents30 : ∀ a : Pair, represents a 30 := by decide +kernel
private theorem represents31 : ∀ a : Pair, represents a 31 := by decide +kernel
private theorem represents32 : ∀ a : Pair, represents a 32 := by decide +kernel
private theorem represents33 : ∀ a : Pair, represents a 33 := by decide +kernel
private theorem represents34 : ∀ a : Pair, represents a 34 := by decide +kernel
private theorem represents35 : ∀ a : Pair, represents a 35 := by decide +kernel
private theorem represents36 : ∀ a : Pair, represents a 36 := by decide +kernel
private theorem represents37 : ∀ a : Pair, represents a 37 := by decide +kernel
private theorem represents38 : ∀ a : Pair, represents a 38 := by decide +kernel
private theorem represents39 : ∀ a : Pair, represents a 39 := by decide +kernel
private theorem represents40 : ∀ a : Pair, represents a 40 := by decide +kernel
private theorem represents41 : ∀ a : Pair, represents a 41 := by decide +kernel
private theorem represents42 : ∀ a : Pair, represents a 42 := by decide +kernel
private theorem represents43 : ∀ a : Pair, represents a 43 := by decide +kernel
private theorem represents44 : ∀ a : Pair, represents a 44 := by decide +kernel
private theorem represents45 : ∀ a : Pair, represents a 45 := by decide +kernel
private theorem represents46 : ∀ a : Pair, represents a 46 := by decide +kernel
private theorem represents47 : ∀ a : Pair, represents a 47 := by decide +kernel
private theorem represents48 : ∀ a : Pair, represents a 48 := by decide +kernel
private theorem represents49 : ∀ a : Pair, represents a 49 := by decide +kernel
private theorem represents50 : ∀ a : Pair, represents a 50 := by decide +kernel
private theorem represents51 : ∀ a : Pair, represents a 51 := by decide +kernel
private theorem represents52 : ∀ a : Pair, represents a 52 := by decide +kernel
private theorem represents53 : ∀ a : Pair, represents a 53 := by decide +kernel
private theorem represents54 : ∀ a : Pair, represents a 54 := by decide +kernel
private theorem represents55 : ∀ a : Pair, represents a 55 := by decide +kernel
private theorem represents56 : ∀ a : Pair, represents a 56 := by decide +kernel
private theorem represents57 : ∀ a : Pair, represents a 57 := by decide +kernel
private theorem represents58 : ∀ a : Pair, represents a 58 := by decide +kernel
private theorem represents59 : ∀ a : Pair, represents a 59 := by decide +kernel
private theorem represents60 : ∀ a : Pair, represents a 60 := by decide +kernel
private theorem represents61 : ∀ a : Pair, represents a 61 := by decide +kernel
private theorem represents62 : ∀ a : Pair, represents a 62 := by decide +kernel
private theorem represents63 : ∀ a : Pair, represents a 63 := by decide +kernel
private theorem represents64 : ∀ a : Pair, represents a 64 := by decide +kernel
private theorem represents65 : ∀ a : Pair, represents a 65 := by decide +kernel
private theorem represents66 : ∀ a : Pair, represents a 66 := by decide +kernel
private theorem represents67 : ∀ a : Pair, represents a 67 := by decide +kernel
private theorem represents68 : ∀ a : Pair, represents a 68 := by decide +kernel
private theorem represents69 : ∀ a : Pair, represents a 69 := by decide +kernel
private theorem represents70 : ∀ a : Pair, represents a 70 := by decide +kernel
private theorem represents71 : ∀ a : Pair, represents a 71 := by decide +kernel
private theorem represents72 : ∀ a : Pair, represents a 72 := by decide +kernel
private theorem represents73 : ∀ a : Pair, represents a 73 := by decide +kernel
private theorem represents74 : ∀ a : Pair, represents a 74 := by decide +kernel
private theorem represents75 : ∀ a : Pair, represents a 75 := by decide +kernel
private theorem represents76 : ∀ a : Pair, represents a 76 := by decide +kernel
private theorem represents77 : ∀ a : Pair, represents a 77 := by decide +kernel
private theorem represents78 : ∀ a : Pair, represents a 78 := by decide +kernel
private theorem represents79 : ∀ a : Pair, represents a 79 := by decide +kernel
private theorem represents80 : ∀ a : Pair, represents a 80 := by decide +kernel
private theorem represents81 : ∀ a : Pair, represents a 81 := by decide +kernel
private theorem represents82 : ∀ a : Pair, represents a 82 := by decide +kernel
private theorem represents83 : ∀ a : Pair, represents a 83 := by decide +kernel
private theorem represents84 : ∀ a : Pair, represents a 84 := by decide +kernel
private theorem represents85 : ∀ a : Pair, represents a 85 := by decide +kernel
private theorem represents86 : ∀ a : Pair, represents a 86 := by decide +kernel
private theorem represents87 : ∀ a : Pair, represents a 87 := by decide +kernel
private theorem represents88 : ∀ a : Pair, represents a 88 := by decide +kernel
private theorem represents89 : ∀ a : Pair, represents a 89 := by decide +kernel
private theorem represents90 : ∀ a : Pair, represents a 90 := by decide +kernel
private theorem represents91 : ∀ a : Pair, represents a 91 := by decide +kernel
private theorem represents92 : ∀ a : Pair, represents a 92 := by decide +kernel
private theorem represents93 : ∀ a : Pair, represents a 93 := by decide +kernel
private theorem represents94 : ∀ a : Pair, represents a 94 := by decide +kernel
private theorem represents95 : ∀ a : Pair, represents a 95 := by decide +kernel
private theorem allRepresent (a : Pair) (m : Fin 96) : represents a m := by
  fin_cases m
  · exact represents0 a
  · exact represents1 a
  · exact represents2 a
  · exact represents3 a
  · exact represents4 a
  · exact represents5 a
  · exact represents6 a
  · exact represents7 a
  · exact represents8 a
  · exact represents9 a
  · exact represents10 a
  · exact represents11 a
  · exact represents12 a
  · exact represents13 a
  · exact represents14 a
  · exact represents15 a
  · exact represents16 a
  · exact represents17 a
  · exact represents18 a
  · exact represents19 a
  · exact represents20 a
  · exact represents21 a
  · exact represents22 a
  · exact represents23 a
  · exact represents24 a
  · exact represents25 a
  · exact represents26 a
  · exact represents27 a
  · exact represents28 a
  · exact represents29 a
  · exact represents30 a
  · exact represents31 a
  · exact represents32 a
  · exact represents33 a
  · exact represents34 a
  · exact represents35 a
  · exact represents36 a
  · exact represents37 a
  · exact represents38 a
  · exact represents39 a
  · exact represents40 a
  · exact represents41 a
  · exact represents42 a
  · exact represents43 a
  · exact represents44 a
  · exact represents45 a
  · exact represents46 a
  · exact represents47 a
  · exact represents48 a
  · exact represents49 a
  · exact represents50 a
  · exact represents51 a
  · exact represents52 a
  · exact represents53 a
  · exact represents54 a
  · exact represents55 a
  · exact represents56 a
  · exact represents57 a
  · exact represents58 a
  · exact represents59 a
  · exact represents60 a
  · exact represents61 a
  · exact represents62 a
  · exact represents63 a
  · exact represents64 a
  · exact represents65 a
  · exact represents66 a
  · exact represents67 a
  · exact represents68 a
  · exact represents69 a
  · exact represents70 a
  · exact represents71 a
  · exact represents72 a
  · exact represents73 a
  · exact represents74 a
  · exact represents75 a
  · exact represents76 a
  · exact represents77 a
  · exact represents78 a
  · exact represents79 a
  · exact represents80 a
  · exact represents81 a
  · exact represents82 a
  · exact represents83 a
  · exact represents84 a
  · exact represents85 a
  · exact represents86 a
  · exact represents87 a
  · exact represents88 a
  · exact represents89 a
  · exact represents90 a
  · exact represents91 a
  · exact represents92 a
  · exact represents93 a
  · exact represents94 a
  · exact represents95 a
private theorem physical_injective (a : Pair) (m : Fin 96) : Function.Injective (physical a m) := by
  have undo : ∀ i j : Q, xor4 (xor4 i j) j=i := by decide +kernel
  have law:=move_good m
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  have hj:=law.1.1 (congrArg Prod.fst eq)
  have hi:=law.2.1.1 (congrArg Prod.snd eq)
  exact Prod.ext (by simpa only [undo] using congrArg (fun x=>xor4 x a.2) hi)
    (by simpa only [undo] using congrArg (fun x=>xor4 x a.1) hj)
private theorem size_bits : ∀ i : Fin 8, ∀ j : Pair, 5+(hardPoints i).count j =
    (if (hardMask i).testBit (pairIndex j) then 6 else 5) := by decide +kernel
theorem eight_opposite_masks (s : Finset Cell) (h : InOrbit (oppositeSizes s) 56) :
    ∃ i : Fin 8, ∀ j, (selected s false j).card=if (hardMask i).testBit (pairIndex j) then 6 else 5 := by
  obtain ⟨a,m,counts⟩:=h
  refine ⟨choose a m,?_⟩
  intro j
  have perm:=allRepresent a m
  have old := counts j.swap
  change (selected s false j).card=5+(marks 56).count (physical a m j) at old
  rw [old,←(List.perm_iff_count.mp perm) (physical a m j),
    List.count_map_of_injective _ _ (physical_injective a m),size_bits]
end Xor84Global
end

-- Xor84ShortTraceModel
section
namespace Xor84ShortTrace
open Sudoku81 Xor84Global Xor84ShortPanel Xor84Incidence
/-- The two panel orientations of the same placement meet the short changes. -/
def Both (s : Finset Cell) : Prop := Hits s ∧ Hits (transposeClues s)
end Xor84ShortTrace
end

-- Xor84ShortTraceEquiv
section
namespace Xor84ShortTrace
open Sudoku81 Xor84Global Xor84ShortPanel Xor84Incidence
theorem both_of_hits {s : Finset Cell} (hits : Hits s) : Both s := by
  refine ⟨hits,?_⟩
  unfold transposeClues
  apply hits_after_relabelling hits 12 (0,0,0,0)
  rintro ⟨a,b,c,d⟩
  change (c,d,a,b)=(xor4 c 0,xor4 d 0,xor4 a 0,xor4 b 0)
  have zero : ∀ x : Q, xor4 x 0=x := by decide +kernel
  simp only [zero]
end Xor84ShortTrace
end

-- Xor84GlobalBlockerGeometry
section
namespace Xor84Global.Blockers
open Sudoku81
def originalMasks : List Nat := [0x8412214868a15294164884292384481338a4583484438348c12916c2121c2c21,0x81622c18192442c11428a249418268153984483484638348c21511c2a21c1c22,0x8562241819a44281142ca241c1822815388448358443a348c21119c2221c1c62,0x83244a185842348114a62841412882953848843684934348c21151c22a1c1c22,0x822552884852258164909852234c8429114aa44181a44a124a190926942132c4,0x4a41214a18a4a41118a66c10416983482588182584525282c112829636081865,0x412a4a41a81414a11468a61481c369082815852854828252c381109616282865,0x84522588282552816298945243840c2918a44a41114aa4124903122ca4929164,0x88522548182552822549812692c0483414a44a81214aa411c22132944619294a,0x812552488852258229844c2352189064124aa48141a44a11c43221942629194a,0xc8162548682112c12384481386589424816152294c12218c3448849212854932,0x9442243888654381112cc6816182285442933844152882492c18811642c15922,0x982446384843258116c228851168c214413892442582384924851c12c2198162,0xc621124c885261812849851236844834845261281c21129c3184489342498522,0x982442384843258116c228851168c214413893442582384924851c12c2198162,0x9442243888254381112cc6816182285442933844153882492c18811642c15922,0x8413438432484838218c2c21c41212c112a4c8124169a5446941115a1a848423,0x83441483423838482c21812c14c2c21114caa61421854924611848529a1414a3,0x112c8641618228584982282544389241c26112c8181665842494591283498423,0x168228451168c2184429832494822851c11661c8282516842858941243944923]
end Xor84Global.Blockers
end

-- Xor84GlobalResidualOrbit
section
namespace Xor84Global.Blockers
open Sudoku81
/-- This is exactly the residual alternative in the public short-transversal statement. -/
def InResidualOrbit (s : Finset Cell) : Prop :=
  ∃ mask ∈ originalMasks, ∃ flip : Bool, ∃ f g h j u v : Q ≃ Q,
    (∀ a d, u (xor4 a d)=xor4 (f a) (j d)) ∧
    (∀ b c, v (xor4 b c)=xor4 (g b) (h c)) ∧
    ∀ p∈s, mask.testBit (Xor84Incidence.idx (if flip then (h p.2.2.1,j p.2.2.2,f p.1,g p.2.1)
                                          else (f p.1,g p.2.1,h p.2.2.1,j p.2.2.2)))=true
end Xor84Global.Blockers
end

-- Xor84HittingSymmetry
section
namespace Xor84Hitting
open Sudoku81 Xor84Global Xor84Global.Blockers Xor84ShortPanel Xor84ShortTrace
def Counterexample (s : Finset Cell) : Prop := Hits s ∧ ¬InResidualOrbit s
theorem residual_pullback {s t : Finset Cell} (mapping : Xor84ShortGlobal.Mapped s t)
    (orbit : InResidualOrbit t) : InResidualOrbit s := by
  obtain ⟨f,g,h,j,u,v,law1,law2,transport⟩:=mapping
  obtain ⟨mask,listed,flip,F,G,H,J,U,V,first,second,covered⟩:=orbit
  refine ⟨mask,listed,flip,f.trans F,g.trans G,h.trans H,j.trans J,u.trans U,v.trans V,?_,?_,?_⟩
  · intro a d; simp only [Equiv.trans_apply,law1,first]
  · intro b c; simp only [Equiv.trans_apply,law2,second]
  · rintro ⟨a,b,c,d⟩ hp
    have present : (f a,g b,h c,j d)∈t := (transport (a,b,c,d)).mp hp
    have applied := covered (f a,g b,h c,j d) present
    simpa only [Equiv.trans_apply] using applied
theorem transpose_pullback (s : Finset Cell) (orbit : InResidualOrbit (transposeClues s)) :
    InResidualOrbit s := by
  obtain ⟨mask,listed,flip,f,g,h,j,u,v,first,second,covered⟩:=orbit
  have comm : ∀ a b : Q,xor4 a b=xor4 b a := by decide +kernel
  refine ⟨mask,listed,!flip,h,j,f,g,v,u,?_,?_,?_⟩
  · intro a d
    exact (congrArg v (comm a d)).trans ((second d a).trans (comm _ _))
  · intro b c
    exact (congrArg u (comm b c)).trans ((first c b).trans (comm _ _))
  · rintro ⟨a,b,c,d⟩ hp
    have inc : (c,d,a,b) ∈ transposeClues s := Finset.mem_map.mpr ⟨(a,b,c,d),hp,rfl⟩
    have applied := covered (c,d,a,b) inc
    cases flip <;> exact applied
theorem outer_preserves {s : Finset Cell} (bad : Counterexample s) (u v w : Q ≃ Q)
    (law : ∀ a d,w (xor4 a d)=xor4 (u a) (v d)) :
    Counterexample (s.map (Xor84ShortGlobal.outer u v).toEmbedding) :=
  ⟨Xor84ShortGlobal.hits_outer s bad.1 u v w law,
   fun term=>bad.2 (residual_pullback (Xor84ShortGlobal.outer_mapped s u v w law) term)⟩
theorem inner_preserves {s : Finset Cell} (bad : Counterexample s) (u v w : Q ≃ Q)
    (law : ∀ b c,w (xor4 b c)=xor4 (u b) (v c)) :
    Counterexample (s.map (moveCell u v).toEmbedding) := by
  refine ⟨?_,fun term=>bad.2 (residual_pullback (Xor84ShortGlobal.inner_mapped s u v w law) term)⟩
  obtain ⟨i,lin⟩:=Xor84ShortGlobal.common_linear u v w law
  let act : Fin 13:=⟨i.val,by have := i.isLt; omega⟩
  apply hits_after_relabelling bad.1 act (0,u 0,v 0,0)
  rintro ⟨a,b,c,d⟩
  change (a,u b,v c,d)=Xor84Incidence.shift (action act (a,b,c,d)) (0,u 0,v 0,0)
  have small : act.val<6 := i.isLt
  have z : ∀ x : Q, xor4 x 0=x := by decide +kernel
  simp only [action,if_pos small,Xor84Incidence.shift,z]
  exact Prod.ext rfl (Prod.ext (lin b).1 (Prod.ext (lin c).2 rfl))
end Xor84Hitting
end

-- Xor84GlobalPatterns
section
namespace Xor84Global
open Sudoku81
private theorem checked0_0 : ∀ d : Pair, matchCase (pair 0) (pair 0) d := by decide +kernel
private theorem checked0_1 : ∀ d : Pair, matchCase (pair 0) (pair 1) d := by decide +kernel
private theorem checked0_2 : ∀ d : Pair, matchCase (pair 0) (pair 2) d := by decide +kernel
private theorem checked0_3 : ∀ d : Pair, matchCase (pair 0) (pair 3) d := by decide +kernel
private theorem checked0_4 : ∀ d : Pair, matchCase (pair 0) (pair 4) d := by decide +kernel
private theorem checked0_5 : ∀ d : Pair, matchCase (pair 0) (pair 5) d := by decide +kernel
private theorem checked0_6 : ∀ d : Pair, matchCase (pair 0) (pair 6) d := by decide +kernel
private theorem checked0_7 : ∀ d : Pair, matchCase (pair 0) (pair 7) d := by decide +kernel
private theorem checked0_8 : ∀ d : Pair, matchCase (pair 0) (pair 8) d := by decide +kernel
private theorem checked0_9 : ∀ d : Pair, matchCase (pair 0) (pair 9) d := by decide +kernel
private theorem checked0_10 : ∀ d : Pair, matchCase (pair 0) (pair 10) d := by decide +kernel
private theorem checked0_11 : ∀ d : Pair, matchCase (pair 0) (pair 11) d := by decide +kernel
private theorem checked0_12 : ∀ d : Pair, matchCase (pair 0) (pair 12) d := by decide +kernel
private theorem checked0_13 : ∀ d : Pair, matchCase (pair 0) (pair 13) d := by decide +kernel
private theorem checked0_14 : ∀ d : Pair, matchCase (pair 0) (pair 14) d := by decide +kernel
private theorem checked0_15 : ∀ d : Pair, matchCase (pair 0) (pair 15) d := by decide +kernel
private theorem block0 (c d : Pair) : matchCase (pair 0) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked0_0 d
  · exact checked0_1 d
  · exact checked0_2 d
  · exact checked0_3 d
  · exact checked0_4 d
  · exact checked0_5 d
  · exact checked0_6 d
  · exact checked0_7 d
  · exact checked0_8 d
  · exact checked0_9 d
  · exact checked0_10 d
  · exact checked0_11 d
  · exact checked0_12 d
  · exact checked0_13 d
  · exact checked0_14 d
  · exact checked0_15 d
private theorem checked1_0 : ∀ d : Pair, matchCase (pair 1) (pair 0) d := by decide +kernel
private theorem checked1_1 : ∀ d : Pair, matchCase (pair 1) (pair 1) d := by decide +kernel
private theorem checked1_2 : ∀ d : Pair, matchCase (pair 1) (pair 2) d := by decide +kernel
private theorem checked1_3 : ∀ d : Pair, matchCase (pair 1) (pair 3) d := by decide +kernel
private theorem checked1_4 : ∀ d : Pair, matchCase (pair 1) (pair 4) d := by decide +kernel
private theorem checked1_5 : ∀ d : Pair, matchCase (pair 1) (pair 5) d := by decide +kernel
private theorem checked1_6 : ∀ d : Pair, matchCase (pair 1) (pair 6) d := by decide +kernel
private theorem checked1_7 : ∀ d : Pair, matchCase (pair 1) (pair 7) d := by decide +kernel
private theorem checked1_8 : ∀ d : Pair, matchCase (pair 1) (pair 8) d := by decide +kernel
private theorem checked1_9 : ∀ d : Pair, matchCase (pair 1) (pair 9) d := by decide +kernel
private theorem checked1_10 : ∀ d : Pair, matchCase (pair 1) (pair 10) d := by decide +kernel
private theorem checked1_11 : ∀ d : Pair, matchCase (pair 1) (pair 11) d := by decide +kernel
private theorem checked1_12 : ∀ d : Pair, matchCase (pair 1) (pair 12) d := by decide +kernel
private theorem checked1_13 : ∀ d : Pair, matchCase (pair 1) (pair 13) d := by decide +kernel
private theorem checked1_14 : ∀ d : Pair, matchCase (pair 1) (pair 14) d := by decide +kernel
private theorem checked1_15 : ∀ d : Pair, matchCase (pair 1) (pair 15) d := by decide +kernel
private theorem block1 (c d : Pair) : matchCase (pair 1) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked1_0 d
  · exact checked1_1 d
  · exact checked1_2 d
  · exact checked1_3 d
  · exact checked1_4 d
  · exact checked1_5 d
  · exact checked1_6 d
  · exact checked1_7 d
  · exact checked1_8 d
  · exact checked1_9 d
  · exact checked1_10 d
  · exact checked1_11 d
  · exact checked1_12 d
  · exact checked1_13 d
  · exact checked1_14 d
  · exact checked1_15 d
private theorem checked2_0 : ∀ d : Pair, matchCase (pair 2) (pair 0) d := by decide +kernel
private theorem checked2_1 : ∀ d : Pair, matchCase (pair 2) (pair 1) d := by decide +kernel
private theorem checked2_2 : ∀ d : Pair, matchCase (pair 2) (pair 2) d := by decide +kernel
private theorem checked2_3 : ∀ d : Pair, matchCase (pair 2) (pair 3) d := by decide +kernel
private theorem checked2_4 : ∀ d : Pair, matchCase (pair 2) (pair 4) d := by decide +kernel
private theorem checked2_5 : ∀ d : Pair, matchCase (pair 2) (pair 5) d := by decide +kernel
private theorem checked2_6 : ∀ d : Pair, matchCase (pair 2) (pair 6) d := by decide +kernel
private theorem checked2_7 : ∀ d : Pair, matchCase (pair 2) (pair 7) d := by decide +kernel
private theorem checked2_8 : ∀ d : Pair, matchCase (pair 2) (pair 8) d := by decide +kernel
private theorem checked2_9 : ∀ d : Pair, matchCase (pair 2) (pair 9) d := by decide +kernel
private theorem checked2_10 : ∀ d : Pair, matchCase (pair 2) (pair 10) d := by decide +kernel
private theorem checked2_11 : ∀ d : Pair, matchCase (pair 2) (pair 11) d := by decide +kernel
private theorem checked2_12 : ∀ d : Pair, matchCase (pair 2) (pair 12) d := by decide +kernel
private theorem checked2_13 : ∀ d : Pair, matchCase (pair 2) (pair 13) d := by decide +kernel
private theorem checked2_14 : ∀ d : Pair, matchCase (pair 2) (pair 14) d := by decide +kernel
private theorem checked2_15 : ∀ d : Pair, matchCase (pair 2) (pair 15) d := by decide +kernel
private theorem block2 (c d : Pair) : matchCase (pair 2) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked2_0 d
  · exact checked2_1 d
  · exact checked2_2 d
  · exact checked2_3 d
  · exact checked2_4 d
  · exact checked2_5 d
  · exact checked2_6 d
  · exact checked2_7 d
  · exact checked2_8 d
  · exact checked2_9 d
  · exact checked2_10 d
  · exact checked2_11 d
  · exact checked2_12 d
  · exact checked2_13 d
  · exact checked2_14 d
  · exact checked2_15 d
private theorem checked3_0 : ∀ d : Pair, matchCase (pair 3) (pair 0) d := by decide +kernel
private theorem checked3_1 : ∀ d : Pair, matchCase (pair 3) (pair 1) d := by decide +kernel
private theorem checked3_2 : ∀ d : Pair, matchCase (pair 3) (pair 2) d := by decide +kernel
private theorem checked3_3 : ∀ d : Pair, matchCase (pair 3) (pair 3) d := by decide +kernel
private theorem checked3_4 : ∀ d : Pair, matchCase (pair 3) (pair 4) d := by decide +kernel
private theorem checked3_5 : ∀ d : Pair, matchCase (pair 3) (pair 5) d := by decide +kernel
private theorem checked3_6 : ∀ d : Pair, matchCase (pair 3) (pair 6) d := by decide +kernel
private theorem checked3_7 : ∀ d : Pair, matchCase (pair 3) (pair 7) d := by decide +kernel
private theorem checked3_8 : ∀ d : Pair, matchCase (pair 3) (pair 8) d := by decide +kernel
private theorem checked3_9 : ∀ d : Pair, matchCase (pair 3) (pair 9) d := by decide +kernel
private theorem checked3_10 : ∀ d : Pair, matchCase (pair 3) (pair 10) d := by decide +kernel
private theorem checked3_11 : ∀ d : Pair, matchCase (pair 3) (pair 11) d := by decide +kernel
private theorem checked3_12 : ∀ d : Pair, matchCase (pair 3) (pair 12) d := by decide +kernel
private theorem checked3_13 : ∀ d : Pair, matchCase (pair 3) (pair 13) d := by decide +kernel
private theorem checked3_14 : ∀ d : Pair, matchCase (pair 3) (pair 14) d := by decide +kernel
private theorem checked3_15 : ∀ d : Pair, matchCase (pair 3) (pair 15) d := by decide +kernel
private theorem block3 (c d : Pair) : matchCase (pair 3) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked3_0 d
  · exact checked3_1 d
  · exact checked3_2 d
  · exact checked3_3 d
  · exact checked3_4 d
  · exact checked3_5 d
  · exact checked3_6 d
  · exact checked3_7 d
  · exact checked3_8 d
  · exact checked3_9 d
  · exact checked3_10 d
  · exact checked3_11 d
  · exact checked3_12 d
  · exact checked3_13 d
  · exact checked3_14 d
  · exact checked3_15 d
private theorem checked4_0 : ∀ d : Pair, matchCase (pair 4) (pair 0) d := by decide +kernel
private theorem checked4_1 : ∀ d : Pair, matchCase (pair 4) (pair 1) d := by decide +kernel
private theorem checked4_2 : ∀ d : Pair, matchCase (pair 4) (pair 2) d := by decide +kernel
private theorem checked4_3 : ∀ d : Pair, matchCase (pair 4) (pair 3) d := by decide +kernel
private theorem checked4_4 : ∀ d : Pair, matchCase (pair 4) (pair 4) d := by decide +kernel
private theorem checked4_5 : ∀ d : Pair, matchCase (pair 4) (pair 5) d := by decide +kernel
private theorem checked4_6 : ∀ d : Pair, matchCase (pair 4) (pair 6) d := by decide +kernel
private theorem checked4_7 : ∀ d : Pair, matchCase (pair 4) (pair 7) d := by decide +kernel
private theorem checked4_8 : ∀ d : Pair, matchCase (pair 4) (pair 8) d := by decide +kernel
private theorem checked4_9 : ∀ d : Pair, matchCase (pair 4) (pair 9) d := by decide +kernel
private theorem checked4_10 : ∀ d : Pair, matchCase (pair 4) (pair 10) d := by decide +kernel
private theorem checked4_11 : ∀ d : Pair, matchCase (pair 4) (pair 11) d := by decide +kernel
private theorem checked4_12 : ∀ d : Pair, matchCase (pair 4) (pair 12) d := by decide +kernel
private theorem checked4_13 : ∀ d : Pair, matchCase (pair 4) (pair 13) d := by decide +kernel
private theorem checked4_14 : ∀ d : Pair, matchCase (pair 4) (pair 14) d := by decide +kernel
private theorem checked4_15 : ∀ d : Pair, matchCase (pair 4) (pair 15) d := by decide +kernel
private theorem block4 (c d : Pair) : matchCase (pair 4) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked4_0 d
  · exact checked4_1 d
  · exact checked4_2 d
  · exact checked4_3 d
  · exact checked4_4 d
  · exact checked4_5 d
  · exact checked4_6 d
  · exact checked4_7 d
  · exact checked4_8 d
  · exact checked4_9 d
  · exact checked4_10 d
  · exact checked4_11 d
  · exact checked4_12 d
  · exact checked4_13 d
  · exact checked4_14 d
  · exact checked4_15 d
private theorem checked5_0 : ∀ d : Pair, matchCase (pair 5) (pair 0) d := by decide +kernel
private theorem checked5_1 : ∀ d : Pair, matchCase (pair 5) (pair 1) d := by decide +kernel
private theorem checked5_2 : ∀ d : Pair, matchCase (pair 5) (pair 2) d := by decide +kernel
private theorem checked5_3 : ∀ d : Pair, matchCase (pair 5) (pair 3) d := by decide +kernel
private theorem checked5_4 : ∀ d : Pair, matchCase (pair 5) (pair 4) d := by decide +kernel
private theorem checked5_5 : ∀ d : Pair, matchCase (pair 5) (pair 5) d := by decide +kernel
private theorem checked5_6 : ∀ d : Pair, matchCase (pair 5) (pair 6) d := by decide +kernel
private theorem checked5_7 : ∀ d : Pair, matchCase (pair 5) (pair 7) d := by decide +kernel
private theorem checked5_8 : ∀ d : Pair, matchCase (pair 5) (pair 8) d := by decide +kernel
private theorem checked5_9 : ∀ d : Pair, matchCase (pair 5) (pair 9) d := by decide +kernel
private theorem checked5_10 : ∀ d : Pair, matchCase (pair 5) (pair 10) d := by decide +kernel
private theorem checked5_11 : ∀ d : Pair, matchCase (pair 5) (pair 11) d := by decide +kernel
private theorem checked5_12 : ∀ d : Pair, matchCase (pair 5) (pair 12) d := by decide +kernel
private theorem checked5_13 : ∀ d : Pair, matchCase (pair 5) (pair 13) d := by decide +kernel
private theorem checked5_14 : ∀ d : Pair, matchCase (pair 5) (pair 14) d := by decide +kernel
private theorem checked5_15 : ∀ d : Pair, matchCase (pair 5) (pair 15) d := by decide +kernel
private theorem block5 (c d : Pair) : matchCase (pair 5) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked5_0 d
  · exact checked5_1 d
  · exact checked5_2 d
  · exact checked5_3 d
  · exact checked5_4 d
  · exact checked5_5 d
  · exact checked5_6 d
  · exact checked5_7 d
  · exact checked5_8 d
  · exact checked5_9 d
  · exact checked5_10 d
  · exact checked5_11 d
  · exact checked5_12 d
  · exact checked5_13 d
  · exact checked5_14 d
  · exact checked5_15 d
private theorem checked6_0 : ∀ d : Pair, matchCase (pair 6) (pair 0) d := by decide +kernel
private theorem checked6_1 : ∀ d : Pair, matchCase (pair 6) (pair 1) d := by decide +kernel
private theorem checked6_2 : ∀ d : Pair, matchCase (pair 6) (pair 2) d := by decide +kernel
private theorem checked6_3 : ∀ d : Pair, matchCase (pair 6) (pair 3) d := by decide +kernel
private theorem checked6_4 : ∀ d : Pair, matchCase (pair 6) (pair 4) d := by decide +kernel
private theorem checked6_5 : ∀ d : Pair, matchCase (pair 6) (pair 5) d := by decide +kernel
private theorem checked6_6 : ∀ d : Pair, matchCase (pair 6) (pair 6) d := by decide +kernel
private theorem checked6_7 : ∀ d : Pair, matchCase (pair 6) (pair 7) d := by decide +kernel
private theorem checked6_8 : ∀ d : Pair, matchCase (pair 6) (pair 8) d := by decide +kernel
private theorem checked6_9 : ∀ d : Pair, matchCase (pair 6) (pair 9) d := by decide +kernel
private theorem checked6_10 : ∀ d : Pair, matchCase (pair 6) (pair 10) d := by decide +kernel
private theorem checked6_11 : ∀ d : Pair, matchCase (pair 6) (pair 11) d := by decide +kernel
private theorem checked6_12 : ∀ d : Pair, matchCase (pair 6) (pair 12) d := by decide +kernel
private theorem checked6_13 : ∀ d : Pair, matchCase (pair 6) (pair 13) d := by decide +kernel
private theorem checked6_14 : ∀ d : Pair, matchCase (pair 6) (pair 14) d := by decide +kernel
private theorem checked6_15 : ∀ d : Pair, matchCase (pair 6) (pair 15) d := by decide +kernel
private theorem block6 (c d : Pair) : matchCase (pair 6) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked6_0 d
  · exact checked6_1 d
  · exact checked6_2 d
  · exact checked6_3 d
  · exact checked6_4 d
  · exact checked6_5 d
  · exact checked6_6 d
  · exact checked6_7 d
  · exact checked6_8 d
  · exact checked6_9 d
  · exact checked6_10 d
  · exact checked6_11 d
  · exact checked6_12 d
  · exact checked6_13 d
  · exact checked6_14 d
  · exact checked6_15 d
private theorem checked7_0 : ∀ d : Pair, matchCase (pair 7) (pair 0) d := by decide +kernel
private theorem checked7_1 : ∀ d : Pair, matchCase (pair 7) (pair 1) d := by decide +kernel
private theorem checked7_2 : ∀ d : Pair, matchCase (pair 7) (pair 2) d := by decide +kernel
private theorem checked7_3 : ∀ d : Pair, matchCase (pair 7) (pair 3) d := by decide +kernel
private theorem checked7_4 : ∀ d : Pair, matchCase (pair 7) (pair 4) d := by decide +kernel
private theorem checked7_5 : ∀ d : Pair, matchCase (pair 7) (pair 5) d := by decide +kernel
private theorem checked7_6 : ∀ d : Pair, matchCase (pair 7) (pair 6) d := by decide +kernel
private theorem checked7_7 : ∀ d : Pair, matchCase (pair 7) (pair 7) d := by decide +kernel
private theorem checked7_8 : ∀ d : Pair, matchCase (pair 7) (pair 8) d := by decide +kernel
private theorem checked7_9 : ∀ d : Pair, matchCase (pair 7) (pair 9) d := by decide +kernel
private theorem checked7_10 : ∀ d : Pair, matchCase (pair 7) (pair 10) d := by decide +kernel
private theorem checked7_11 : ∀ d : Pair, matchCase (pair 7) (pair 11) d := by decide +kernel
private theorem checked7_12 : ∀ d : Pair, matchCase (pair 7) (pair 12) d := by decide +kernel
private theorem checked7_13 : ∀ d : Pair, matchCase (pair 7) (pair 13) d := by decide +kernel
private theorem checked7_14 : ∀ d : Pair, matchCase (pair 7) (pair 14) d := by decide +kernel
private theorem checked7_15 : ∀ d : Pair, matchCase (pair 7) (pair 15) d := by decide +kernel
private theorem block7 (c d : Pair) : matchCase (pair 7) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked7_0 d
  · exact checked7_1 d
  · exact checked7_2 d
  · exact checked7_3 d
  · exact checked7_4 d
  · exact checked7_5 d
  · exact checked7_6 d
  · exact checked7_7 d
  · exact checked7_8 d
  · exact checked7_9 d
  · exact checked7_10 d
  · exact checked7_11 d
  · exact checked7_12 d
  · exact checked7_13 d
  · exact checked7_14 d
  · exact checked7_15 d
private theorem checked8_0 : ∀ d : Pair, matchCase (pair 8) (pair 0) d := by decide +kernel
private theorem checked8_1 : ∀ d : Pair, matchCase (pair 8) (pair 1) d := by decide +kernel
private theorem checked8_2 : ∀ d : Pair, matchCase (pair 8) (pair 2) d := by decide +kernel
private theorem checked8_3 : ∀ d : Pair, matchCase (pair 8) (pair 3) d := by decide +kernel
private theorem checked8_4 : ∀ d : Pair, matchCase (pair 8) (pair 4) d := by decide +kernel
private theorem checked8_5 : ∀ d : Pair, matchCase (pair 8) (pair 5) d := by decide +kernel
private theorem checked8_6 : ∀ d : Pair, matchCase (pair 8) (pair 6) d := by decide +kernel
private theorem checked8_7 : ∀ d : Pair, matchCase (pair 8) (pair 7) d := by decide +kernel
private theorem checked8_8 : ∀ d : Pair, matchCase (pair 8) (pair 8) d := by decide +kernel
private theorem checked8_9 : ∀ d : Pair, matchCase (pair 8) (pair 9) d := by decide +kernel
private theorem checked8_10 : ∀ d : Pair, matchCase (pair 8) (pair 10) d := by decide +kernel
private theorem checked8_11 : ∀ d : Pair, matchCase (pair 8) (pair 11) d := by decide +kernel
private theorem checked8_12 : ∀ d : Pair, matchCase (pair 8) (pair 12) d := by decide +kernel
private theorem checked8_13 : ∀ d : Pair, matchCase (pair 8) (pair 13) d := by decide +kernel
private theorem checked8_14 : ∀ d : Pair, matchCase (pair 8) (pair 14) d := by decide +kernel
private theorem checked8_15 : ∀ d : Pair, matchCase (pair 8) (pair 15) d := by decide +kernel
private theorem block8 (c d : Pair) : matchCase (pair 8) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked8_0 d
  · exact checked8_1 d
  · exact checked8_2 d
  · exact checked8_3 d
  · exact checked8_4 d
  · exact checked8_5 d
  · exact checked8_6 d
  · exact checked8_7 d
  · exact checked8_8 d
  · exact checked8_9 d
  · exact checked8_10 d
  · exact checked8_11 d
  · exact checked8_12 d
  · exact checked8_13 d
  · exact checked8_14 d
  · exact checked8_15 d
private theorem checked9_0 : ∀ d : Pair, matchCase (pair 9) (pair 0) d := by decide +kernel
private theorem checked9_1 : ∀ d : Pair, matchCase (pair 9) (pair 1) d := by decide +kernel
private theorem checked9_2 : ∀ d : Pair, matchCase (pair 9) (pair 2) d := by decide +kernel
private theorem checked9_3 : ∀ d : Pair, matchCase (pair 9) (pair 3) d := by decide +kernel
private theorem checked9_4 : ∀ d : Pair, matchCase (pair 9) (pair 4) d := by decide +kernel
private theorem checked9_5 : ∀ d : Pair, matchCase (pair 9) (pair 5) d := by decide +kernel
private theorem checked9_6 : ∀ d : Pair, matchCase (pair 9) (pair 6) d := by decide +kernel
private theorem checked9_7 : ∀ d : Pair, matchCase (pair 9) (pair 7) d := by decide +kernel
private theorem checked9_8 : ∀ d : Pair, matchCase (pair 9) (pair 8) d := by decide +kernel
private theorem checked9_9 : ∀ d : Pair, matchCase (pair 9) (pair 9) d := by decide +kernel
private theorem checked9_10 : ∀ d : Pair, matchCase (pair 9) (pair 10) d := by decide +kernel
private theorem checked9_11 : ∀ d : Pair, matchCase (pair 9) (pair 11) d := by decide +kernel
private theorem checked9_12 : ∀ d : Pair, matchCase (pair 9) (pair 12) d := by decide +kernel
private theorem checked9_13 : ∀ d : Pair, matchCase (pair 9) (pair 13) d := by decide +kernel
private theorem checked9_14 : ∀ d : Pair, matchCase (pair 9) (pair 14) d := by decide +kernel
private theorem checked9_15 : ∀ d : Pair, matchCase (pair 9) (pair 15) d := by decide +kernel
private theorem block9 (c d : Pair) : matchCase (pair 9) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked9_0 d
  · exact checked9_1 d
  · exact checked9_2 d
  · exact checked9_3 d
  · exact checked9_4 d
  · exact checked9_5 d
  · exact checked9_6 d
  · exact checked9_7 d
  · exact checked9_8 d
  · exact checked9_9 d
  · exact checked9_10 d
  · exact checked9_11 d
  · exact checked9_12 d
  · exact checked9_13 d
  · exact checked9_14 d
  · exact checked9_15 d
private theorem checked10_0 : ∀ d : Pair, matchCase (pair 10) (pair 0) d := by decide +kernel
private theorem checked10_1 : ∀ d : Pair, matchCase (pair 10) (pair 1) d := by decide +kernel
private theorem checked10_2 : ∀ d : Pair, matchCase (pair 10) (pair 2) d := by decide +kernel
private theorem checked10_3 : ∀ d : Pair, matchCase (pair 10) (pair 3) d := by decide +kernel
private theorem checked10_4 : ∀ d : Pair, matchCase (pair 10) (pair 4) d := by decide +kernel
private theorem checked10_5 : ∀ d : Pair, matchCase (pair 10) (pair 5) d := by decide +kernel
private theorem checked10_6 : ∀ d : Pair, matchCase (pair 10) (pair 6) d := by decide +kernel
private theorem checked10_7 : ∀ d : Pair, matchCase (pair 10) (pair 7) d := by decide +kernel
private theorem checked10_8 : ∀ d : Pair, matchCase (pair 10) (pair 8) d := by decide +kernel
private theorem checked10_9 : ∀ d : Pair, matchCase (pair 10) (pair 9) d := by decide +kernel
private theorem checked10_10 : ∀ d : Pair, matchCase (pair 10) (pair 10) d := by decide +kernel
private theorem checked10_11 : ∀ d : Pair, matchCase (pair 10) (pair 11) d := by decide +kernel
private theorem checked10_12 : ∀ d : Pair, matchCase (pair 10) (pair 12) d := by decide +kernel
private theorem checked10_13 : ∀ d : Pair, matchCase (pair 10) (pair 13) d := by decide +kernel
private theorem checked10_14 : ∀ d : Pair, matchCase (pair 10) (pair 14) d := by decide +kernel
private theorem checked10_15 : ∀ d : Pair, matchCase (pair 10) (pair 15) d := by decide +kernel
private theorem block10 (c d : Pair) : matchCase (pair 10) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked10_0 d
  · exact checked10_1 d
  · exact checked10_2 d
  · exact checked10_3 d
  · exact checked10_4 d
  · exact checked10_5 d
  · exact checked10_6 d
  · exact checked10_7 d
  · exact checked10_8 d
  · exact checked10_9 d
  · exact checked10_10 d
  · exact checked10_11 d
  · exact checked10_12 d
  · exact checked10_13 d
  · exact checked10_14 d
  · exact checked10_15 d
private theorem checked11_0 : ∀ d : Pair, matchCase (pair 11) (pair 0) d := by decide +kernel
private theorem checked11_1 : ∀ d : Pair, matchCase (pair 11) (pair 1) d := by decide +kernel
private theorem checked11_2 : ∀ d : Pair, matchCase (pair 11) (pair 2) d := by decide +kernel
private theorem checked11_3 : ∀ d : Pair, matchCase (pair 11) (pair 3) d := by decide +kernel
private theorem checked11_4 : ∀ d : Pair, matchCase (pair 11) (pair 4) d := by decide +kernel
private theorem checked11_5 : ∀ d : Pair, matchCase (pair 11) (pair 5) d := by decide +kernel
private theorem checked11_6 : ∀ d : Pair, matchCase (pair 11) (pair 6) d := by decide +kernel
private theorem checked11_7 : ∀ d : Pair, matchCase (pair 11) (pair 7) d := by decide +kernel
private theorem checked11_8 : ∀ d : Pair, matchCase (pair 11) (pair 8) d := by decide +kernel
private theorem checked11_9 : ∀ d : Pair, matchCase (pair 11) (pair 9) d := by decide +kernel
private theorem checked11_10 : ∀ d : Pair, matchCase (pair 11) (pair 10) d := by decide +kernel
private theorem checked11_11 : ∀ d : Pair, matchCase (pair 11) (pair 11) d := by decide +kernel
private theorem checked11_12 : ∀ d : Pair, matchCase (pair 11) (pair 12) d := by decide +kernel
private theorem checked11_13 : ∀ d : Pair, matchCase (pair 11) (pair 13) d := by decide +kernel
private theorem checked11_14 : ∀ d : Pair, matchCase (pair 11) (pair 14) d := by decide +kernel
private theorem checked11_15 : ∀ d : Pair, matchCase (pair 11) (pair 15) d := by decide +kernel
private theorem block11 (c d : Pair) : matchCase (pair 11) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked11_0 d
  · exact checked11_1 d
  · exact checked11_2 d
  · exact checked11_3 d
  · exact checked11_4 d
  · exact checked11_5 d
  · exact checked11_6 d
  · exact checked11_7 d
  · exact checked11_8 d
  · exact checked11_9 d
  · exact checked11_10 d
  · exact checked11_11 d
  · exact checked11_12 d
  · exact checked11_13 d
  · exact checked11_14 d
  · exact checked11_15 d
private theorem checked12_0 : ∀ d : Pair, matchCase (pair 12) (pair 0) d := by decide +kernel
private theorem checked12_1 : ∀ d : Pair, matchCase (pair 12) (pair 1) d := by decide +kernel
private theorem checked12_2 : ∀ d : Pair, matchCase (pair 12) (pair 2) d := by decide +kernel
private theorem checked12_3 : ∀ d : Pair, matchCase (pair 12) (pair 3) d := by decide +kernel
private theorem checked12_4 : ∀ d : Pair, matchCase (pair 12) (pair 4) d := by decide +kernel
private theorem checked12_5 : ∀ d : Pair, matchCase (pair 12) (pair 5) d := by decide +kernel
private theorem checked12_6 : ∀ d : Pair, matchCase (pair 12) (pair 6) d := by decide +kernel
private theorem checked12_7 : ∀ d : Pair, matchCase (pair 12) (pair 7) d := by decide +kernel
private theorem checked12_8 : ∀ d : Pair, matchCase (pair 12) (pair 8) d := by decide +kernel
private theorem checked12_9 : ∀ d : Pair, matchCase (pair 12) (pair 9) d := by decide +kernel
private theorem checked12_10 : ∀ d : Pair, matchCase (pair 12) (pair 10) d := by decide +kernel
private theorem checked12_11 : ∀ d : Pair, matchCase (pair 12) (pair 11) d := by decide +kernel
private theorem checked12_12 : ∀ d : Pair, matchCase (pair 12) (pair 12) d := by decide +kernel
private theorem checked12_13 : ∀ d : Pair, matchCase (pair 12) (pair 13) d := by decide +kernel
private theorem checked12_14 : ∀ d : Pair, matchCase (pair 12) (pair 14) d := by decide +kernel
private theorem checked12_15 : ∀ d : Pair, matchCase (pair 12) (pair 15) d := by decide +kernel
private theorem block12 (c d : Pair) : matchCase (pair 12) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked12_0 d
  · exact checked12_1 d
  · exact checked12_2 d
  · exact checked12_3 d
  · exact checked12_4 d
  · exact checked12_5 d
  · exact checked12_6 d
  · exact checked12_7 d
  · exact checked12_8 d
  · exact checked12_9 d
  · exact checked12_10 d
  · exact checked12_11 d
  · exact checked12_12 d
  · exact checked12_13 d
  · exact checked12_14 d
  · exact checked12_15 d
private theorem checked13_0 : ∀ d : Pair, matchCase (pair 13) (pair 0) d := by decide +kernel
private theorem checked13_1 : ∀ d : Pair, matchCase (pair 13) (pair 1) d := by decide +kernel
private theorem checked13_2 : ∀ d : Pair, matchCase (pair 13) (pair 2) d := by decide +kernel
private theorem checked13_3 : ∀ d : Pair, matchCase (pair 13) (pair 3) d := by decide +kernel
private theorem checked13_4 : ∀ d : Pair, matchCase (pair 13) (pair 4) d := by decide +kernel
private theorem checked13_5 : ∀ d : Pair, matchCase (pair 13) (pair 5) d := by decide +kernel
private theorem checked13_6 : ∀ d : Pair, matchCase (pair 13) (pair 6) d := by decide +kernel
private theorem checked13_7 : ∀ d : Pair, matchCase (pair 13) (pair 7) d := by decide +kernel
private theorem checked13_8 : ∀ d : Pair, matchCase (pair 13) (pair 8) d := by decide +kernel
private theorem checked13_9 : ∀ d : Pair, matchCase (pair 13) (pair 9) d := by decide +kernel
private theorem checked13_10 : ∀ d : Pair, matchCase (pair 13) (pair 10) d := by decide +kernel
private theorem checked13_11 : ∀ d : Pair, matchCase (pair 13) (pair 11) d := by decide +kernel
private theorem checked13_12 : ∀ d : Pair, matchCase (pair 13) (pair 12) d := by decide +kernel
private theorem checked13_13 : ∀ d : Pair, matchCase (pair 13) (pair 13) d := by decide +kernel
private theorem checked13_14 : ∀ d : Pair, matchCase (pair 13) (pair 14) d := by decide +kernel
private theorem checked13_15 : ∀ d : Pair, matchCase (pair 13) (pair 15) d := by decide +kernel
private theorem block13 (c d : Pair) : matchCase (pair 13) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked13_0 d
  · exact checked13_1 d
  · exact checked13_2 d
  · exact checked13_3 d
  · exact checked13_4 d
  · exact checked13_5 d
  · exact checked13_6 d
  · exact checked13_7 d
  · exact checked13_8 d
  · exact checked13_9 d
  · exact checked13_10 d
  · exact checked13_11 d
  · exact checked13_12 d
  · exact checked13_13 d
  · exact checked13_14 d
  · exact checked13_15 d
private theorem checked14_0 : ∀ d : Pair, matchCase (pair 14) (pair 0) d := by decide +kernel
private theorem checked14_1 : ∀ d : Pair, matchCase (pair 14) (pair 1) d := by decide +kernel
private theorem checked14_2 : ∀ d : Pair, matchCase (pair 14) (pair 2) d := by decide +kernel
private theorem checked14_3 : ∀ d : Pair, matchCase (pair 14) (pair 3) d := by decide +kernel
private theorem checked14_4 : ∀ d : Pair, matchCase (pair 14) (pair 4) d := by decide +kernel
private theorem checked14_5 : ∀ d : Pair, matchCase (pair 14) (pair 5) d := by decide +kernel
private theorem checked14_6 : ∀ d : Pair, matchCase (pair 14) (pair 6) d := by decide +kernel
private theorem checked14_7 : ∀ d : Pair, matchCase (pair 14) (pair 7) d := by decide +kernel
private theorem checked14_8 : ∀ d : Pair, matchCase (pair 14) (pair 8) d := by decide +kernel
private theorem checked14_9 : ∀ d : Pair, matchCase (pair 14) (pair 9) d := by decide +kernel
private theorem checked14_10 : ∀ d : Pair, matchCase (pair 14) (pair 10) d := by decide +kernel
private theorem checked14_11 : ∀ d : Pair, matchCase (pair 14) (pair 11) d := by decide +kernel
private theorem checked14_12 : ∀ d : Pair, matchCase (pair 14) (pair 12) d := by decide +kernel
private theorem checked14_13 : ∀ d : Pair, matchCase (pair 14) (pair 13) d := by decide +kernel
private theorem checked14_14 : ∀ d : Pair, matchCase (pair 14) (pair 14) d := by decide +kernel
private theorem checked14_15 : ∀ d : Pair, matchCase (pair 14) (pair 15) d := by decide +kernel
private theorem block14 (c d : Pair) : matchCase (pair 14) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked14_0 d
  · exact checked14_1 d
  · exact checked14_2 d
  · exact checked14_3 d
  · exact checked14_4 d
  · exact checked14_5 d
  · exact checked14_6 d
  · exact checked14_7 d
  · exact checked14_8 d
  · exact checked14_9 d
  · exact checked14_10 d
  · exact checked14_11 d
  · exact checked14_12 d
  · exact checked14_13 d
  · exact checked14_14 d
  · exact checked14_15 d
private theorem checked15_0 : ∀ d : Pair, matchCase (pair 15) (pair 0) d := by decide +kernel
private theorem checked15_1 : ∀ d : Pair, matchCase (pair 15) (pair 1) d := by decide +kernel
private theorem checked15_2 : ∀ d : Pair, matchCase (pair 15) (pair 2) d := by decide +kernel
private theorem checked15_3 : ∀ d : Pair, matchCase (pair 15) (pair 3) d := by decide +kernel
private theorem checked15_4 : ∀ d : Pair, matchCase (pair 15) (pair 4) d := by decide +kernel
private theorem checked15_5 : ∀ d : Pair, matchCase (pair 15) (pair 5) d := by decide +kernel
private theorem checked15_6 : ∀ d : Pair, matchCase (pair 15) (pair 6) d := by decide +kernel
private theorem checked15_7 : ∀ d : Pair, matchCase (pair 15) (pair 7) d := by decide +kernel
private theorem checked15_8 : ∀ d : Pair, matchCase (pair 15) (pair 8) d := by decide +kernel
private theorem checked15_9 : ∀ d : Pair, matchCase (pair 15) (pair 9) d := by decide +kernel
private theorem checked15_10 : ∀ d : Pair, matchCase (pair 15) (pair 10) d := by decide +kernel
private theorem checked15_11 : ∀ d : Pair, matchCase (pair 15) (pair 11) d := by decide +kernel
private theorem checked15_12 : ∀ d : Pair, matchCase (pair 15) (pair 12) d := by decide +kernel
private theorem checked15_13 : ∀ d : Pair, matchCase (pair 15) (pair 13) d := by decide +kernel
private theorem checked15_14 : ∀ d : Pair, matchCase (pair 15) (pair 14) d := by decide +kernel
private theorem checked15_15 : ∀ d : Pair, matchCase (pair 15) (pair 15) d := by decide +kernel
private theorem block15 (c d : Pair) : matchCase (pair 15) c d := by
  rcases c with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact checked15_0 d
  · exact checked15_1 d
  · exact checked15_2 d
  · exact checked15_3 d
  · exact checked15_4 d
  · exact checked15_5 d
  · exact checked15_6 d
  · exact checked15_7 d
  · exact checked15_8 d
  · exact checked15_9 d
  · exact checked15_10 d
  · exact checked15_11 d
  · exact checked15_12 d
  · exact checked15_13 d
  · exact checked15_14 d
  · exact checked15_15 d
theorem match_all (b c d : Pair) : matchCase b c d := by
  rcases b with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact block0 c d
  · exact block1 c d
  · exact block2 c d
  · exact block3 c d
  · exact block4 c d
  · exact block5 c d
  · exact block6 c d
  · exact block7 c d
  · exact block8 c d
  · exact block9 c d
  · exact block10 c d
  · exact block11 c d
  · exact block12 c d
  · exact block13 c d
  · exact block14 c d
  · exact block15 c d
end Xor84Global
end

-- Xor84HittingReduction
section
namespace Xor84Hitting
open Sudoku81 Xor84Global Xor84Global.Blockers Xor84ShortPanel Xor84ShortTrace
theorem normalize_counterexample (s : Finset Cell) (hd : Counterexample s)
    (k : Pair) (five : (selected s true k).card=5) :
    ∃ t : Finset Cell, Counterexample t ∧ t.card=s.card ∧
      (∀ j, (selected t true j).card=(selected s true j).card) ∧
      ∀ b c : Q, (k.1,b,c,k.2) ∈ t ↔ canonical.testBit (pairIndex (b,c))=true := by
  let localSet := selected s true k
  have shape : (panelMask localSet).val ∈ shapes :=
    (shape_or_six_of_short hd.1 true k).resolve_right (by omega)
  obtain ⟨move,hm,he⟩ := moves_cover _ shape
  obtain ⟨hr,hc,hw,comm,bits⟩ := moves_valid move hm
  let u := Equiv.ofBijective (fromCode move.rows) hr
  let v := Equiv.ofBijective (fromCode move.cols) hc
  let w := Equiv.ofBijective (fromCode move.digits) hw
  refine ⟨s.map (moveCell u v).toEmbedding, inner_preserves hd u v w comm,
    Finset.card_map _, outer_counts_unchanged s u v, ?_⟩
  intro b c
  obtain ⟨i,rfl⟩ := u.surjective b
  obtain ⟨j,rfl⟩ := v.surjective c
  have eq := bits i j
  rw [he] at eq
  rw [Finset.mem_map_equiv]
  change (k.1,u.symm (u i),v.symm (v j),k.2) ∈ s ↔ _
  rw [u.symm_apply_apply,v.symm_apply_apply]
  change (k.1,i,j,k.2) ∈ s ↔ canonical.testBit (pairIndex (fromCode move.rows i,fromCode move.cols j))=true
  rw [←eq]
  simpa [localSet,selected,slot] using (panelMask_bit localSet (i,j)).symm
private def weights (s : Finset Cell) (xs : List Pair) : Prop :=
  ∀ j, (selected s true j).card=5+xs.count j
private theorem transport (s : Finset Cell) (hd : Counterexample s)
    (xs : List Pair) (h : weights s xs) (u v w : Q ≃ Q)
    (hx : ∀ a d, w (xor4 a d)=xor4 (u a) (v d)) :
    ∃ t : Finset Cell, Counterexample t ∧ t.card=s.card ∧ weights t (xs.map (u.prodCongr v)) := by
  let t:=s.map (Xor84ShortGlobal.outer u v).toEmbedding
  refine ⟨t,outer_preserves hd u v w hx,Finset.card_map _,?_⟩
  intro j
  obtain ⟨k,rfl⟩ := (u.prodCongr v).surjective j
  have sets : selected t true ((u.prodCongr v) k)=selected s true k := by
    rcases k with ⟨a,d⟩
    ext z
    rcases z with ⟨b,c⟩
    simp [selected,slot,t,Xor84ShortGlobal.outer]
  rw [sets,h k,List.count_map_of_injective xs (u.prodCongr v) (u.prodCongr v).injective]
private theorem unpack {α : Type} (xs : List α) (hn : xs.length=4) :
    ∃ a b c d : α, xs=[a,b,c,d] := by
  rcases xs with _ | ⟨a,xs⟩ <;> simp_all
  rcases xs with _ | ⟨b,xs⟩ <;> simp_all
  rcases xs with _ | ⟨c,xs⟩ <;> simp_all
  rcases xs with _ | ⟨d,xs⟩ <;> simp_all
private theorem four (s : Finset Cell) (hd : Counterexample s) (size : s.card=84) :
    ∃ a b c d : Pair, weights s [a,b,c,d] := by
  let delta := fun j => (selected s true j).card-5
  have recover (j) : (selected s true j).card=delta j+5 := by
    have := five_of_short hd.1 true j
    dsimp [delta]
    omega
  have sum := sum_selected s true
  rw [size] at sum
  conv at sum => lhs; arg 2; ext j; rw [recover j]
  rw [Finset.sum_add_distrib] at sum
  have base : (∑ _ : Pair, (5:Nat))=80 := by decide
  obtain ⟨xs,hn,hc⟩:=decomposeWeights 4 delta (by omega)
  obtain ⟨a,b,c,d,rfl⟩ := unpack xs hn
  refine ⟨a,b,c,d,fun j=>?_⟩
  rw [recover j,←hc j,Nat.add_comm]
  simp [List.count_cons,beq_iff_eq]
private theorem invol : ∀ a b : Q, xor4 (xor4 a b) b=a := by decide +kernel
private def tr (b : Q) : Q ≃ Q where
  toFun := fun a=>xor4 a b
  invFun := fun a=>xor4 a b
  left_inv := fun a=>invol a b
  right_inv := fun a=>invol a b
private theorem comm_tr : ∀ x y a d : Q, (tr (xor4 x y)) (xor4 a d)=
    xor4 ((tr x) a) ((tr y) d) := by decide +kernel
private theorem tozero : ∀ p : Pair, ((tr p.1).prodCongr (tr p.2)) p=(0,0) := by decide +kernel
theorem normalized_counterexamples (orbit_table : ∀ b c d, matchCase b c d)
    (s : Finset Cell) (hd : Counterexample s) (size : s.card=84) :
    ∃ c : Fin 64, ∃ t : Finset Cell, Counterexample t ∧ t.card=84 ∧ Normalized c t ∧
      InOrbit (fun j=>(selected s true j).card) c := by
  classical
  obtain ⟨a,b,c,d,h⟩:=four s hd size
  let shift:Pair ≃ Pair:=(tr a.1).prodCongr (tr a.2)
  obtain ⟨t,ht,st,wt⟩:=transport s hd _ h (tr a.1) (tr a.2) (tr (xor4 a.1 a.2)) (comm_tr _ _)
  change weights t [shift a,shift b,shift c,shift d] at wt
  have hz : shift a=(0,0) := tozero a
  rw [hz] at wt
  let m:=whichMove (shift b) (shift c) (shift d)
  let z:=whichCase (shift b) (shift c) (shift d)
  have hm:=move_good m
  let u:=Equiv.ofBijective _ hm.1
  let v:=Equiv.ofBijective _ hm.2.1
  let w:=Equiv.ofBijective _ hm.2.2.1
  obtain ⟨t',ht',st',wt'⟩:=transport t ht _ wt u v w hm.2.2.2
  have perm:=orbit_table (shift b) (shift c) (shift d)
  have perms : ([(0,0),shift b,shift c,shift d].map (u.prodCongr v)).Perm (marks z) := perm
  have cur : weights t' (marks z) := fun j=>(wt' j).trans (congrArg (5+·) ((List.perm_iff_count.mp perms) j))
  have five : (selected t' true (anchor z)).card=5 := by rw [cur,anchor_free]
  obtain ⟨t'',ht'',st'',wt'',pin⟩:=normalize_counterexample t' ht' (anchor z) five
  refine ⟨z,t'',ht'',st''.trans (st'.trans (st.trans size)),⟨fun j=>(wt'' j).trans (cur j),pin⟩,a,m,?_⟩
  have permAll : (([a,b,c,d].map shift).map (u.prodCongr v)).Perm (marks z) := by
    simpa only [List.map_cons,List.map_nil,hz] using perms
  intro j
  change (selected s true j).card = 5+(marks z).count ((u.prodCongr v) (shift j))
  rw [h j,← (List.perm_iff_count.mp permAll) ((u.prodCongr v) (shift j)),
      List.count_map_of_injective _ _ (u.prodCongr v).injective,
      List.count_map_of_injective _ _ shift.injective]
theorem opposite_counterexamples (s : Finset Cell) (bad : Counterexample s) (h : s.card=84) :
    ∃ c : Fin 64, ∃ t : Finset Cell, Counterexample t ∧ t.card=84 ∧
      Normalized c t ∧ InOrbit (oppositeSizes s) c := by
  have back : Counterexample (transposeClues s) :=
    ⟨(both_of_hits bad.1).2,fun term=>bad.2 (transpose_pullback s term)⟩
  obtain ⟨c,t,uniq,sz,norm,orb⟩:=normalized_counterexamples match_all _ back ((transposeClues_card s).trans h)
  obtain ⟨a,m,counts⟩:=orb
  exact ⟨c,t,uniq,sz,norm,a,m,fun j=>(transposeClues_panel s j).symm.trans (counts j)⟩
abbrev ScopedCases := ∀ c o : Fin 64, stage c≤stage o → ∀ t : Finset Cell, t.card=84 →
  Normalized c t → InOrbit (oppositeSizes t) o → ¬Counterexample t
theorem classify_of_scoped_cases (closed : ScopedCases) (s : Finset Cell) (size : s.card=84) :
    Hits s → InResidualOrbit s := by
  intro hit
  classical
  by_contra absent
  have hd : Counterexample s := ⟨hit,absent⟩
  let possible := fun k : Nat => ∃ c : Fin 64, ∃ t : Finset Cell,
    stage c=k ∧ Counterexample t ∧ t.card=84 ∧ Normalized c t
  have some_case : ∃ k, possible k := by
    obtain ⟨c,t,uniq,sz,norm,_⟩:=normalized_counterexamples match_all s hd size
    exact ⟨stage c,c,t,rfl,uniq,sz,norm⟩
  obtain ⟨c,t,rank,uniq,sz,norm⟩:=Nat.find_spec some_case
  obtain ⟨o,t',uniq',sz',norm',orb⟩:=opposite_counterexamples t uniq sz
  have lower : Nat.find some_case ≤ stage o :=
    Nat.find_min' some_case ⟨o,t',rfl,uniq',sz',norm'⟩
  exact closed c o (by rw [rank]; exact lower) t sz norm orb uniq
end Xor84Hitting
end

-- Xor84Hitting71
section
namespace Xor84Hitting
open Sudoku81 Xor84Global Xor84Global.Blockers Xor84ShortPanel Xor84ShortTrace
abbrev WholeCases := ∀ c : Fin 64, stage c=0 → ∀ t : Finset Cell, t.card=84 → Normalized c t → ¬Counterexample t
abbrev MiddleCases := ∀ c : Fin 64, (c=12 ∨ c=13 ∨ c=40) → ∀ t : Finset Cell, t.card=84 → Normalized c t →
  (∃ o : Fin 64, 1≤stage o ∧ InOrbit (oppositeSizes t) o) → ¬Counterexample t
end Xor84Hitting
end

namespace Xor84Physical
open Sudoku81 Xor84Global Xor84ShortTrace Xor84Global.Blockers Xor84ShortPanel Xor84Hitting
def code (i : Fin 71) : Fin 64 := ⟨(0xe1c3870e1c3870a068c7ef9ebc76e9cb76cd5a3364c582f5cb562b54a53a64a911a24280f9e3a70d9a3260b962a50992224078e16284880e182840608080 >>> (7*i.val))%64,Nat.mod_lt _ (by decide)⟩
private def locate (c : Fin 64) : Fin 71 := ⟨((0x76e9cb86ed9abf68cd93160bd72d58ad529509d33e4a911a24280f9e3a70d9a3260b962a50992224078e1a31ebc16284880e182840608080 >>> (7*c.val))%128)%71,Nat.mod_lt _ (by decide)⟩
def orientation (i : Fin 71) : Fin 8 := ⟨(i.val-63)%8,Nat.mod_lt _ (by decide)⟩
private def last (i : Fin 8) : Fin 71 := ⟨63+i.val,by have := i.isLt; omega⟩
def normalized (i : Fin 71) : Prop :=
  if i.val<60 then ∀ s : Finset Cell, s.card=84 → Normalized (code i) s → ¬Counterexample s
  else if i.val<63 then ∀ s : Finset Cell, s.card=84 → Normalized (code i) s →
    (∃ o : Fin 64, 1≤stage o ∧ InOrbit (oppositeSizes s) o) → ¬Counterexample s
  else ∀ s : Finset Cell, s.card=84 → Normalized 56 s →
    (∀ j : Pair, (selected s false j).card=if (hardMask (orientation i)).testBit (pairIndex j) then 6 else 5) → ¬Counterexample s

theorem from_seventy_one (cases : ∀ i : Fin 71, normalized i) :
    let xor4 := fun (a b : Fin 4) => (⟨(a.val ^^^ b.val)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
    let shift := fun t p : (Fin 4 × Fin 4 × Fin 4 × Fin 4) => (xor4 p.1 t.1,xor4 p.2.1 t.2.1,xor4 p.2.2.1 t.2.2.1,xor4 p.2.2.2 t.2.2.2)
    let index := fun (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) => 64*p.1.val + 16*p.2.1.val + 4*p.2.2.1.val + p.2.2.2.val
    let short : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
    let residual : List Nat := [0x8412214868a15294164884292384481338a4583484438348c12916c2121c2c21,0x81622c18192442c11428a249418268153984483484638348c21511c2a21c1c22,0x8562241819a44281142ca241c1822815388448358443a348c21119c2221c1c62,0x83244a185842348114a62841412882953848843684934348c21151c22a1c1c22,0x822552884852258164909852234c8429114aa44181a44a124a190926942132c4,0x4a41214a18a4a41118a66c10416983482588182584525282c112829636081865,0x412a4a41a81414a11468a61481c369082815852854828252c381109616282865,0x84522588282552816298945243840c2918a44a41114aa4124903122ca4929164,0x88522548182552822549812692c0483414a44a81214aa411c22132944619294a,0x812552488852258229844c2352189064124aa48141a44a11c43221942629194a,0xc8162548682112c12384481386589424816152294c12218c3448849212854932,0x9442243888654381112cc6816182285442933844152882492c18811642c15922,0x982446384843258116c228851168c214413892442582384924851c12c2198162,0xc621124c885261812849851236844834845261281c21129c3184489342498522,0x982442384843258116c228851168c214413893442582384924851c12c2198162,0x9442243888254381112cc6816182285442933844153882492c18811642c15922,0x8413438432484838218c2c21c41212c112a4c8124169a5446941115a1a848423,0x83441483423838482c21812c14c2c21114caa61421854924611848529a1414a3,0x112c8641618228584982282544389241c26112c8181665842494591283498423,0x168228451168c2184429832494822851c11661c8282516842858941243944923]
    ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card = 84 →
      (∀ m ∈ short, ∀ t : (Fin 4 × Fin 4 × Fin 4 × Fin 4), ∃ p ∈ s, m.testBit (index (shift t p)) = true) →
      ∃ m ∈ residual, ∃ flip : Bool, ∃ f g h j u v : Fin 4 ≃ Fin 4,
        (∀ a d, u (xor4 a d) = xor4 (f a) (j d)) ∧
        (∀ b c, v (xor4 b c) = xor4 (g b) (h c)) ∧
        ∀ p ∈ s, m.testBit (index (if flip then (h p.2.2.1,j p.2.2.2,f p.1,g p.2.1)
                                     else (f p.1,g p.2.1,h p.2.2.1,j p.2.2.2))) = true := by
  have whole : WholeCases := by
    intro c rank
    have all : ∀ c : Fin 64, stage c=0 → (locate c).val<60 ∧ code (locate c)=c := by decide +kernel
    obtain ⟨lo,eq⟩:=all c rank
    have h:=cases (locate c)
    simpa only [normalized,if_pos lo,eq] using h
  have middle : MiddleCases := by
    intro c rank
    have all : ∀ c : Fin 64, (c=12 ∨ c=13 ∨ c=40) →
        ¬(locate c).val<60 ∧ (locate c).val<63 ∧ code (locate c)=c := by decide +kernel
    obtain ⟨lo,hi,eq⟩:=all c rank
    have h:=cases (locate c)
    simpa only [normalized,if_neg lo,if_pos hi,eq] using h
  have ends : ∀ i : Fin 8, ∀ s : Finset Cell, s.card=84 → Normalized 56 s →
      (∀ j : Pair,(selected s false j).card=if (hardMask i).testBit (pairIndex j) then 6 else 5) → ¬Counterexample s := by
    intro i
    have all : ∀ i : Fin 8, ¬(last i).val<60 ∧ ¬(last i).val<63 ∧ orientation (last i)=i := by decide +kernel
    obtain ⟨lo,hi,eq⟩:=all i
    have h:=cases (last i)
    simpa only [normalized,if_neg lo,if_neg hi,eq] using h
  dsimp only
  intro s size hit
  apply classify_of_scoped_cases ?_ s size hit
  intro c o rank t sz norm orb bad
  by_cases final : c=56
  · subst c
    have top : 2≤stage o := by simpa only [show stage 56=2 by decide] using rank
    have owner : o=56 := by
      by_contra ne
      simp only [stage,if_neg ne] at top
      split at top <;> omega
    subst o
    obtain ⟨i,weights⟩:=eight_opposite_masks t orb
    exact ends i t sz norm weights bad
  by_cases m : c=12 ∨ c=13 ∨ c=40
  · have one : stage c=1 := by simp [stage,final,m]
    exact middle c m t sz norm ⟨o,one ▸ rank,orb⟩ bad
  exact whole c (by simp [stage,final,m]) t sz norm bad
end Xor84Physical
theorem public71Reduction (cases : ∀ i : Fin 71, sudoku16_xor_84_normalized_case i) :
    let xor4 := fun (a b : Fin 4) => (⟨(a.val ^^^ b.val)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
    let shift := fun t p : (Fin 4 × Fin 4 × Fin 4 × Fin 4) => (xor4 p.1 t.1,xor4 p.2.1 t.2.1,xor4 p.2.2.1 t.2.2.1,xor4 p.2.2.2 t.2.2.2)
    let index := fun (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) => 64*p.1.val + 16*p.2.1.val + 4*p.2.2.1.val + p.2.2.2.val
    let short : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
    let residual : List Nat := [0x8412214868a15294164884292384481338a4583484438348c12916c2121c2c21,0x81622c18192442c11428a249418268153984483484638348c21511c2a21c1c22,0x8562241819a44281142ca241c1822815388448358443a348c21119c2221c1c62,0x83244a185842348114a62841412882953848843684934348c21151c22a1c1c22,0x822552884852258164909852234c8429114aa44181a44a124a190926942132c4,0x4a41214a18a4a41118a66c10416983482588182584525282c112829636081865,0x412a4a41a81414a11468a61481c369082815852854828252c381109616282865,0x84522588282552816298945243840c2918a44a41114aa4124903122ca4929164,0x88522548182552822549812692c0483414a44a81214aa411c22132944619294a,0x812552488852258229844c2352189064124aa48141a44a11c43221942629194a,0xc8162548682112c12384481386589424816152294c12218c3448849212854932,0x9442243888654381112cc6816182285442933844152882492c18811642c15922,0x982446384843258116c228851168c214413892442582384924851c12c2198162,0xc621124c885261812849851236844834845261281c21129c3184489342498522,0x982442384843258116c228851168c214413893442582384924851c12c2198162,0x9442243888254381112cc6816182285442933844153882492c18811642c15922,0x8413438432484838218c2c21c41212c112a4c8124169a5446941115a1a848423,0x83441483423838482c21812c14c2c21114caa61421854924611848529a1414a3,0x112c8641618228584982282544389241c26112c8181665842494591283498423,0x168228451168c2184429832494822851c11661c8282516842858941243944923]
    ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card = 84 →
      (∀ m ∈ short, ∀ t : (Fin 4 × Fin 4 × Fin 4 × Fin 4), ∃ p ∈ s, m.testBit (index (shift t p)) = true) →
      ∃ m ∈ residual, ∃ flip : Bool, ∃ f g h j u v : Fin 4 ≃ Fin 4,
        (∀ a d, u (xor4 a d) = xor4 (f a) (j d)) ∧
        (∀ b c, v (xor4 b c) = xor4 (g b) (h c)) ∧
        ∀ p ∈ s, m.testBit (index (if flip then (h p.2.2.1,j p.2.2.2,f p.1,g p.2.1)
                                     else (f p.1,g p.2.1,h p.2.2.1,j p.2.2.2))) = true :=
  Xor84Physical.from_seventy_one (fun i => cases i)
theorem solution :
    let xor4 := fun (a b : Fin 4) => (⟨(a.val ^^^ b.val)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)
    let shift := fun t p : (Fin 4 × Fin 4 × Fin 4 × Fin 4) => (xor4 p.1 t.1,xor4 p.2.1 t.2.1,xor4 p.2.2.1 t.2.2.1,xor4 p.2.2.2 t.2.2.2)
    let index := fun (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) => 64*p.1.val + 16*p.2.1.val + 4*p.2.2.1.val + p.2.2.2.val
    let short : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
    let residual : List Nat := [0x8412214868a15294164884292384481338a4583484438348c12916c2121c2c21,0x81622c18192442c11428a249418268153984483484638348c21511c2a21c1c22,0x8562241819a44281142ca241c1822815388448358443a348c21119c2221c1c62,0x83244a185842348114a62841412882953848843684934348c21151c22a1c1c22,0x822552884852258164909852234c8429114aa44181a44a124a190926942132c4,0x4a41214a18a4a41118a66c10416983482588182584525282c112829636081865,0x412a4a41a81414a11468a61481c369082815852854828252c381109616282865,0x84522588282552816298945243840c2918a44a41114aa4124903122ca4929164,0x88522548182552822549812692c0483414a44a81214aa411c22132944619294a,0x812552488852258229844c2352189064124aa48141a44a11c43221942629194a,0xc8162548682112c12384481386589424816152294c12218c3448849212854932,0x9442243888654381112cc6816182285442933844152882492c18811642c15922,0x982446384843258116c228851168c214413892442582384924851c12c2198162,0xc621124c885261812849851236844834845261281c21129c3184489342498522,0x982442384843258116c228851168c214413893442582384924851c12c2198162,0x9442243888254381112cc6816182285442933844153882492c18811642c15922,0x8413438432484838218c2c21c41212c112a4c8124169a5446941115a1a848423,0x83441483423838482c21812c14c2c21114caa61421854924611848529a1414a3,0x112c8641618228584982282544389241c26112c8181665842494591283498423,0x168228451168c2184429832494822851c11661c8282516842858941243944923]
    ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card = 84 →
      (∀ m ∈ short, ∀ t : (Fin 4 × Fin 4 × Fin 4 × Fin 4), ∃ p ∈ s, m.testBit (index (shift t p)) = true) →
      ∃ m ∈ residual, ∃ flip : Bool, ∃ f g h j u v : Fin 4 ≃ Fin 4,
        (∀ a d, u (xor4 a d) = xor4 (f a) (j d)) ∧
        (∀ b c, v (xor4 b c) = xor4 (g b) (h c)) ∧
        ∀ p ∈ s, m.testBit (index (if flip then (h p.2.2.1,j p.2.2.2,f p.1,g p.2.1)
                                     else (f p.1,g p.2.1,h p.2.2.1,j p.2.2.2))) = true := public71Reduction sudoku16_xor_all_71_normalized_84_clue_cases_hold
