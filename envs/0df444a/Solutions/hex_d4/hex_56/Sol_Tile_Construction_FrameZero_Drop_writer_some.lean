-- Prove2me | solution 1 for Tile.Construction.FrameZero.Drop.writer_some
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:46:32.660804+00:00
-- url     : https://prove2.me/submissions/12eeaab7-4ccb-4455-9c1d-6760e0cdfce0

import Definitions.hex_5b.hex_d8.Def_Tile_Construction_FrameZero_Drop
import Definitions.hex_fe.hex_67.Def_Tile_Construction_FrameZero_ReaderDrop_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (Pt toward)

/-- The last original source tile after consuming a prefix. -/
def endpoint : Option TileAt → List TileAt → Option TileAt
  | p, [] => p
  | _, b :: bs => endpoint (some b) bs

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (toward)

/-- Edge validity is decidable by reading the unique possible source wire;
there is no search through the unbounded String label type. -/
instance edgeOKDecidable (y : Int) (a b : TileAt) : Decidable (EdgeOK y a b) := by
  unfold EdgeOK
  let decCross : Decidable (∃ g : String,
      a.2 (toward a.1 b.1) = some g ∧ b.2 (toward b.1 a.1) = some g ∧
      ((lift y b.1).2.2 - (lift y a.1).2.2).natAbs = 7) := by
    cases hg : a.2 (toward a.1 b.1) with
    | none => exact isFalse (by rintro ⟨g, h, _⟩; simp at h)
    | some g =>
      by_cases h : b.2 (toward b.1 a.1) = some g ∧
          ((lift y b.1).2.2 - (lift y a.1).2.2).natAbs = 7
      · exact isTrue ⟨g, rfl, h⟩
      · exact isFalse (by
          rintro ⟨g', he, hb, hz⟩
          have hgg : g = g' := by simpa [hg] using he
          subst g'
          exact h ⟨hb, hz⟩)
  exact @instDecidableOr _ _ inferInstance decCross

/-- The chain decision follows source order and calls only the local edge
criterion; it does not construct a family or enumerate physical stock. -/
instance chainOKDecidable (y : Int) (previous : Option TileAt) (tiles : List TileAt) :
    Decidable (ChainOK y previous tiles) := by
  induction tiles generalizing previous with
  | nil => exact isTrue trivial
  | cons b bs ih =>
    cases previous with
    | none => exact ih (some b)
    | some a => exact @instDecidableAnd _ _ (edgeOKDecidable y a b) (ih (some b))

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.ProbeResetLN (Phase)

open Tile.Construction.Prefix.NativeReturn (Pt)

/-- First source position in each reset phase. -/
def resetFirst : Phase → Pt
  | .tail | .bridge => (0,2,0)
  | .lowerFirst | .lowerMiddle => (0,8,4)
  | .west => (-2,8,5)
  | .head => (0,8,6)

end Tile.Construction.FrameZero.Drop

end

-- source: Tile.Construction.FrameZero.Drop
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (Pt toward)

/-- One valid source edge makes the checked shear step succeed. The newest
output cell has exactly the lifted position of the new source cell, including
a crossing that patches faces and inserts bridge cells. -/
theorem shearStep_success (y : Int) (old a b : TileAt) (rest : List TileAt)
    (ha : a.1 = lift y old.1) (h : EdgeOK y old b) :
    ∃ out : List TileAt, shearStep y (some old) (a :: rest) b = some out ∧
      ∃ head tail, out = head :: tail ∧ head.1 = lift y b.1 := by
  rcases h with h | ⟨g, hg, hb, hz⟩
  · simp only [shearStep, ha, h, ↓reduceIte]
    exact ⟨_, rfl, _, _, rfl, rfl⟩
  · by_cases hd : distance (lift y b.1) (lift y old.1) = 1
    · simp only [shearStep, ha, hd, ↓reduceIte]
      exact ⟨_, rfl, _, _, rfl, rfl⟩
    · simp only [shearStep, ha, hd, ↓reduceIte, hg, hb, ne_eq,
        not_true_eq_false, hz]
      exact ⟨_, rfl, _, _, rfl, rfl⟩

/-- Checked shear is total on a source chain satisfying the geometric and bond
invariant. Induction uses only consecutive edges, never enumerating stock. -/
theorem shearAux_success (y : Int) (tiles : List TileAt)
    (previous : Option TileAt) (rev : List TileAt)
    (ha : AccOK y previous rev) (hc : ChainOK y previous tiles) :
    ∃ out, shearAux y previous rev tiles = some out := by
  induction tiles generalizing previous rev with
  | nil => exact ⟨rev.reverse, rfl⟩
  | cons b bs ih =>
    cases previous with
    | none =>
      have hr : rev = [] := ha
      subst rev
      obtain ⟨out, hout⟩ := ih (some b) [(lift y b.1, b.2)]
        ⟨_, [], rfl, rfl⟩ hc
      exact ⟨out, by simpa only [shearAux, shearStep, Option.bind_some] using hout⟩
    | some old =>
      obtain ⟨a, rest, rfl, hp⟩ := ha
      obtain ⟨next, hs, head, tail, hn, hh⟩ := shearStep_success y old a b rest hp hc.1
      obtain ⟨out, hout⟩ := ih (some b) next ⟨head, tail, hn, hh⟩ hc.2
      exact ⟨out, by simpa only [shearAux, hs, Option.bind_some] using hout⟩

/-- Source chain validity suffices for the public shear renderer to return an
actual list, ruling out its failure branch before constructing any family. -/
theorem shear_success (y : Int) (tiles : List TileAt) (h : ChainOK y none tiles) :
    ∃ out, shear y tiles = some out :=
  shearAux_success y tiles none [] rfl h

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.DropSourceInvariants
section

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (Pt toward)

/-- The source direction selector is unchanged by a common translation. -/
theorem toward_add (d a b : Pt) : toward (add d a) (add d b) = toward a b := by
  have h1 : d.1+b.1 = d.1+a.1+1 ↔ b.1=a.1+1 := by omega
  have h2 : d.1+b.1 = d.1+a.1-1 ↔ b.1=a.1-1 := by omega
  have h3 : d.2.1+b.2.1 = d.2.1+a.2.1+1 ↔ b.2.1=a.2.1+1 := by omega
  have h4 : d.2.1+b.2.1 = d.2.1+a.2.1-1 ↔ b.2.1=a.2.1-1 := by omega
  have h5 : d.2.2+b.2.2 = d.2.2+a.2.2+1 ↔ b.2.2=a.2.2+1 := by omega
  simp only [toward, add, h1, h2, h3, h4, h5]

/-- Manhattan distance is unchanged by the same translation. -/
theorem distance_add (d a b : Pt) : distance (add d a) (add d b) = distance a b := by
  simp [distance, add]

/-- Translate the row cut with the tiles; the seven-cell lift then commutes
with translation, including an arbitrary vertical component. -/
theorem lift_add (y : Int) (d a : Pt) :
    lift (d.2.1+y) (add d a) = add d (lift y a) := by
  have h : d.2.1+a.2.1 < d.2.1+y+13 ↔ a.2.1 < y+13 := by omega
  simp only [lift, add, h]
  split_ifs <;> simp [Int.add_assoc]

/-- Every valid source edge remains valid at an arbitrary translated origin. -/
theorem edgeOK_moved (y : Int) (d : Pt) (a b : TileAt) :
    EdgeOK (d.2.1+y) (moved d a) (moved d b) ↔ EdgeOK y a b := by
  have ha : (moved d a).1 = add d a.1 := by simp [moved, add, Int.add_comm]
  have hb : (moved d b).1 = add d b.1 := by simp [moved, add, Int.add_comm]
  simp only [EdgeOK, ha, hb, lift_add, distance_add, toward_add]
  simp [moved, add]

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (Pt toward)

/-- Source endpoints compose with list concatenation. -/
theorem endpoint_append (previous : Option TileAt) (as bs : List TileAt) :
    endpoint previous (as ++ bs) = endpoint (endpoint previous as) bs := by
  induction as generalizing previous with
  | nil => rfl
  | cons a as ih => exact ih (some a)

/-- Source endpoints commute with a tile transformation. -/
theorem endpoint_map (f : TileAt → TileAt) (previous : Option TileAt) (as : List TileAt) :
    endpoint (previous.map f) (as.map f) = (endpoint previous as).map f := by
  induction as generalizing previous with
  | nil => rfl
  | cons a as ih => exact ih (some a)

/-- An adjacent boundary can precede a valid piece without inspecting labels. -/
theorem chainOK_prepend_adjacent (y : Int) (a b : TileAt) (bs : List TileAt)
    (h : ChainOK y none (b :: bs))
    (hd : distance (lift y b.1) (lift y a.1) = 1) :
    ChainOK y (some a) (b :: bs) := ⟨Or.inl hd, h⟩

/-- Chain validity splits at a source-piece boundary with its actual last tile
as predecessor of the next piece. -/
theorem chainOK_append (y : Int) (previous : Option TileAt) (as bs : List TileAt) :
    ChainOK y previous (as ++ bs) ↔
      ChainOK y previous as ∧ ChainOK y (endpoint previous as) bs := by
  induction as generalizing previous with
  | nil => simp [ChainOK, endpoint]
  | cons a as ih =>
    cases previous <;> simp [ChainOK, endpoint, ih, and_assoc]

/-- Two valid pieces compose when their actual boundary tiles remain adjacent
under the lift. Empty pieces require no special source assumptions. -/
theorem chainOK_append_adjacent (y : Int) (as bs : List TileAt)
    (ha : ChainOK y none as) (hb : ChainOK y none bs)
    (hd : ∀ a b, endpoint none as = some a → bs.head? = some b →
      distance (lift y b.1) (lift y a.1) = 1) :
    ChainOK y none (as ++ bs) := by
  apply (chainOK_append y none as bs).mpr
  refine ⟨ha, ?_⟩
  cases he : endpoint none as with
  | none => exact hb
  | some a =>
    cases bs with
    | nil => trivial
    | cons b bs => exact chainOK_prepend_adjacent y a b bs hb (hd a b he rfl)

/-- Translating every piece and the row cut preserves the complete invariant. -/
theorem chainOK_moved (y : Int) (d : Pt) (previous : Option TileAt) (tiles : List TileAt) :
    ChainOK (d.2.1+y) (previous.map (moved d)) (tiles.map (moved d)) ↔
      ChainOK y previous tiles := by
  induction tiles generalizing previous with
  | nil => simp [ChainOK]
  | cons b bs ih =>
    cases previous with
    | none => exact ih (some b)
    | some a => exact and_congr (edgeOK_moved y d a b) (ih (some b))

/-- A uniform source prefix preserves the crossing wire on both endpoints. -/
theorem edgeOK_relabel (tag : String) (y : Int) (a b : TileAt)
    (h : EdgeOK y a b) : EdgeOK y (relabel tag a) (relabel tag b) := by
  rcases h with h | ⟨g, ha, hb, hz⟩
  · exact Or.inl h
  · exact Or.inr ⟨prefixLabel tag g, by simp [relabel, ha], by simp [relabel, hb], hz⟩

/-- Uniform prefixing preserves an ordered source chain. -/
theorem chainOK_relabel (tag : String) (y : Int) (previous : Option TileAt)
    (tiles : List TileAt) (h : ChainOK y previous tiles) :
    ChainOK y (previous.map (relabel tag)) (tiles.map (relabel tag)) := by
  induction tiles generalizing previous with
  | nil => trivial
  | cons b bs ih =>
    cases previous with
    | none => exact ih (some b) h
    | some a => exact ⟨edgeOK_relabel tag y a b h.1, ih (some b) h.2⟩

/-- The launch-preserving DRP7 rename is applied to both sides of every source
wire, so it also preserves crossing validity. -/
theorem edgeOK_relabel7 (launch : String) (y : Int) (a b : TileAt)
    (h : EdgeOK y a b) : EdgeOK y (relabel7 launch a) (relabel7 launch b) := by
  rcases h with h | ⟨g, ha, hb, hz⟩
  · exact Or.inl h
  · refine Or.inr ⟨if g=launch then g else prefixLabel "DRP7" g, ?_, ?_, hz⟩
    · simp [relabel7, ha]
    · simp [relabel7, hb]

/-- Lift DRP7 source renaming from one wire to the ordered chain. -/
theorem chainOK_relabel7 (launch : String) (y : Int) (previous : Option TileAt)
    (tiles : List TileAt) (h : ChainOK y previous tiles) :
    ChainOK y (previous.map (relabel7 launch)) (tiles.map (relabel7 launch)) := by
  induction tiles generalizing previous with
  | nil => trivial
  | cons b bs ih =>
    cases previous with
    | none => exact ih (some b) h
    | some a => exact ⟨edgeOK_relabel7 launch y a b h.1, ih (some b) h.2⟩

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (toward)

/-- The local even identity station respects every shear crossing for either
read bit. This checks the bounded source path, before translation or keying. -/
theorem station_chain (b : Bool) : ChainOK 0 none (stationPiece false b) := by
  cases b <;> decide +kernel

/-- Each bounded reset source path satisfies the same crossing criterion.
The bridge phase is included here only as a source geometry lemma; DROP7's
routeRaw never selects it. -/
theorem reset_piece_chain (ph : Tile.Construction.Prefix.ProbeResetLN.Phase) :
    ChainOK 0 none (resetPiece false ph) := by
  cases ph <;> decide +kernel

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.ProbeResetLN (Phase)

open Tile.Construction.Prefix.NativeReturn (Pt)

/-- Both bit stations begin with the same LU position. -/
theorem station_head_position (b : Bool) :
    ((stationPiece false b).head?).map Prod.fst = some (-1,1,1) := by
  cases b <;> decide +kernel

/-- Both bit stations end with the decision fork at the same local position. -/
theorem station_endpoint_position (b : Bool) :
    (endpoint none (stationPiece false b)).map Prod.fst = some (31,1,0) := by
  cases b <;> decide +kernel

/-- Source phase entry positions, including the complete head path. -/
theorem reset_head_position (ph : Phase) :
    ((resetPiece false ph).head?).map Prod.fst = some (resetFirst ph) := by
  cases ph <;> decide +kernel

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

theorem chainOK_tail (y : Int) (xs : List TileAt) (h : ChainOK y none xs) :
    ChainOK y none xs.tail := by
  cases xs with
  | nil => trivial
  | cons a as =>
    cases as with
    | nil => trivial
    | cons b bs => exact h.2

/-- A valid source chain supplies its consecutive edge at every symbolic index. -/
theorem chainOK_getEdge (y : Int) (xs : List TileAt) (h : ChainOK y none xs)
    (i : Nat) (hi : i+1 < xs.length) :
    EdgeOK y xs[i] xs[i+1] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      cases as with
      | nil => simp at hi
      | cons b bs => exact h.1
    | succ i =>
      have ht := chainOK_tail y (a :: as) h
      simpa only [List.getElem_cons_succ] using ih ht i (by simpa using hi)

/-- Conversely, symbolic consecutive-edge contracts establish the whole chain. -/
theorem chainOK_of_getEdge (y : Int) (xs : List TileAt)
    (h : ∀ i, (hi : i+1 < xs.length) → EdgeOK y xs[i] xs[i+1]) :
    ChainOK y none xs := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    cases as with
    | nil => trivial
    | cons b bs =>
      refine ⟨h 0 (by simp), ?_⟩
      apply ih
      intro i hi
      convert h (i+1) (by simpa using hi) using 1 <;>
        simp [List.getElem_cons_succ, Nat.add_assoc]

end Tile.Construction.FrameZero.Drop

end



end

-- source: Tile.Construction.FrameZero.DropRoute
section

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

/-- The source station invariant survives its actual position and namespace. -/
theorem stationBlock_chain (ox y : Int) (i : Nat) (b : Bool) :
    ChainOK y none (stationBlock ox y i b) := by
  have hm := (chainOK_moved 0 (ox+32*(i:Int),y,0) none (stationPiece false b)).mpr
    (station_chain b)
  have hr := chainOK_relabel "DRP" y none
    ((stationPiece false b).map (moved (ox+32*(i:Int),y,0))) (by simpa using hm)
  simpa [stationBlock, List.map_map, Function.comp_def] using hr

/-- Physical entry position of a translated source station. -/
theorem stationBlock_head (ox y : Int) (i : Nat) (b : Bool) :
    (stationBlock ox y i b).head?.map Prod.fst = some (ox+32*(i:Int)-1,y+1,1) := by
  have h := station_head_position b
  cases hh : (stationPiece false b).head? with
  | none => simp [hh] at h
  | some t =>
    have ht : t.1 = (-1,1,1) := by simpa [hh] using h
    simp [stationBlock, List.head?_map, hh, relabel, moved, ht, add, Int.add_comm]
    omega

/-- Physical exit position of a translated source station. -/
theorem stationBlock_endpoint (ox y : Int) (i : Nat) (b : Bool) :
    (endpoint none (stationBlock ox y i b)).map Prod.fst =
      some (ox+32*(i:Int)+31,y+1,0) := by
  have h := station_endpoint_position b
  have he := endpoint_map
    (fun t => relabel "DRP" (moved (ox+32*(i:Int),y,0) t)) none (stationPiece false b)
  change endpoint none (stationBlock ox y i b) = _ at he
  rw [he]
  cases hh : endpoint none (stationPiece false b) with
  | none => simp [hh] at h
  | some t =>
    have ht : t.1 = (31,1,0) := by simpa [hh] using h
    simp [relabel, moved, ht, add, Int.add_comm]

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

theorem sourceStations_cons (b : Bool) (bs : List Bool) (ox y : Int) (start : Nat) :
    sourceStations (b :: bs) ox y start =
      stationBlock ox y start b ++ sourceStations bs ox y (start+1) := rfl

/-- A nonempty station run enters at its first source station's LU. -/
theorem sourceStations_head (b : Bool) (bs : List Bool) (ox y : Int) (start : Nat) :
    (sourceStations (b :: bs) ox y start).head?.map Prod.fst =
      some (ox+32*(start:Int)-1,y+1,1) := by
  rw [sourceStations_cons, List.head?_append]
  have h := stationBlock_head ox y start b
  cases hh : (stationBlock ox y start b).head? with
  | none => simp [hh] at h
  | some t => simpa [hh] using h

/-- Every input word gives a valid source station run. Only the two local bit
constructors were checked; all lengths, ordinals and origins remain symbolic. -/
theorem sourceStations_chain (bits : List Bool) (ox y : Int) (start : Nat) :
    ChainOK y none (sourceStations bits ox y start) := by
  induction bits generalizing start with
  | nil => trivial
  | cons b bs ih =>
    rw [sourceStations_cons]
    apply chainOK_append_adjacent y _ _ (stationBlock_chain ox y start b) (ih (start+1))
    intro a c ha hc
    have haPos : a.1 = (ox+32*(start:Int)+31,y+1,0) := by
      have h := stationBlock_endpoint ox y start b
      simpa [ha] using h
    cases bs with
    | nil => simp [sourceStations] at hc
    | cons b' bs =>
      have hcPos : c.1 = (ox+32*((start+1:Nat):Int)-1,y+1,1) := by
        have h := sourceStations_head b' bs ox y (start+1)
        simpa [hc] using h
      have hy : y+1 < y+13 := by omega
      simp [lift, distance, haPos, hcPos, hy]
      ring

/-- A nonempty input has a nonempty source station prefix. -/
theorem sourceStations_nonempty (b : Bool) (bs : List Bool) (ox y : Int) (start : Nat) :
    sourceStations (b :: bs) ox y start ≠ [] := by
  intro h
  have hh := sourceStations_head b bs ox y start
  simp [h] at hh

/-- A nonempty station run ends at the last source fork, at exactly the x
coordinate used by routeRaw's initial tail. -/
theorem sourceStations_endpoint (b : Bool) (bs : List Bool) (ox y : Int) (start : Nat) :
    (endpoint none (sourceStations (b :: bs) ox y start)).map Prod.fst =
      some (ox+32*((start+bs.length+1:Nat):Int)-1,y+1,0) := by
  induction bs generalizing b start with
  | nil =>
    simp only [sourceStations_cons, sourceStations, List.zipIdx_nil, List.flatMap_nil,
      List.append_nil]
    have h := stationBlock_endpoint ox y start b
    convert h using 1 <;> simp <;> congr 1 <;> push_cast <;> ring
  | cons b' bs ih =>
    rw [sourceStations_cons, endpoint_append]
    have hn := sourceStations_nonempty b' bs ox y (start+1)
    have he : endpoint (endpoint none (stationBlock ox y start b))
        (sourceStations (b' :: bs) ox y (start+1)) =
        endpoint none (sourceStations (b' :: bs) ox y (start+1)) := by
      cases hs : sourceStations (b' :: bs) ox y (start+1) with
      | nil => exact False.elim (hn hs)
      | cons t ts => rfl
    rw [he]
    simpa [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih b' (start+1)

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

theorem tailBlock_chain : ChainOK 0 none tailBlock := by decide +kernel

theorem lowerBlock_chain (first : Bool) : ChainOK 0 none (lowerBlock first) := by
  cases first <;> decide +kernel

theorem tailBlock_endpoint : (endpoint none tailBlock).map Prod.fst = some (0,8,5) := by
  decide +kernel

theorem lowerBlock_head (first : Bool) :
    (lowerBlock first).head?.map Prod.fst = some (0,8,4) := by
  cases first <;> decide +kernel

theorem lowerBlock_endpoint (first : Bool) :
    (endpoint none (lowerBlock first)).map Prod.fst = some (-32,8,5) := by
  cases first <;> decide +kernel

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (Pt)

/-- A source-piece head position transported by the existing moved operation. -/
theorem head_position_moved (xs : List TileAt) (p d : Pt)
    (h : xs.head?.map Prod.fst = some p) :
    (xs.map (moved d)).head?.map Prod.fst = some (add p d) := by
  cases hh : xs.head? with
  | none => simp [hh] at h
  | some t =>
    have ht : t.1 = p := by simpa [hh] using h
    simp [List.head?_map, hh, moved, ht]

/-- A source-piece endpoint transported by the existing moved operation. -/
theorem endpoint_position_moved (xs : List TileAt) (p d : Pt)
    (h : (endpoint none xs).map Prod.fst = some p) :
    (endpoint none (xs.map (moved d))).map Prod.fst = some (add p d) := by
  have he := endpoint_map (moved d) none xs
  change endpoint none (xs.map (moved d)) = _ at he
  rw [he]
  cases hh : endpoint none xs with
  | none => simp [hh] at h
  | some t =>
    have ht : t.1 = p := by simpa [hh] using h
    simp [moved, ht]

theorem lowerAt_chain (pick : Nat → Bool) (ox y : Int) (j : Nat) :
    ChainOK y none (lowerAt pick ox y j) := by
  simpa [lowerAt] using (chainOK_moved 0 (ox-1+32*(j:Int),y,0) none
    (lowerBlock (pick j))).mpr (lowerBlock_chain (pick j))

theorem lowerAt_head (pick : Nat → Bool) (ox y : Int) (j : Nat) :
    (lowerAt pick ox y j).head?.map Prod.fst = some (ox-1+32*(j:Int),y+8,4) := by
  simpa [lowerAt, add, Int.add_comm] using head_position_moved
    (lowerBlock (pick j)) (0,8,4) (ox-1+32*(j:Int),y,0) (lowerBlock_head (pick j))

theorem lowerAt_endpoint (pick : Nat → Bool) (ox y : Int) (j : Nat) :
    (endpoint none (lowerAt pick ox y j)).map Prod.fst =
      some (ox-1+32*(j:Int)-32,y+8,5) := by
  have h := endpoint_position_moved (lowerBlock (pick j)) (-32,8,5)
    (ox-1+32*(j:Int),y,0) (lowerBlock_endpoint (pick j))
  convert h using 1 <;> simp [lowerAt, add, Int.add_comm] <;> congr 1 <;> omega

theorem lowerRun_succ (pick : Nat → Bool) (ox y : Int) (n : Nat) :
    lowerRun pick ox y (n+1) = lowerAt pick ox y (n+1) ++ lowerRun pick ox y n := by
  simp [lowerRun, List.range_succ, List.reverse_append]

theorem lowerRun_head (pick : Nat → Bool) (ox y : Int) (n : Nat) :
    (lowerRun pick ox y (n+1)).head?.map Prod.fst =
      some (ox-1+32*((n+1:Nat):Int),y+8,4) := by
  rw [lowerRun_succ, List.head?_append]
  have h := lowerAt_head pick ox y (n+1)
  cases hh : (lowerAt pick ox y (n+1)).head? with
  | none => simp [hh] at h
  | some t => simpa [hh] using h

/-- On a nonempty source list, its final tile is independent of the incoming
predecessor used while traversing it. -/
theorem endpoint_nonempty (previous : Option TileAt) (xs : List TileAt) (h : xs ≠ []) :
    endpoint previous xs = endpoint none xs := by
  cases xs with
  | nil => contradiction
  | cons a as => rfl

theorem lowerRun_nonempty (pick : Nat → Bool) (ox y : Int) (n : Nat) :
    lowerRun pick ox y (n+1) ≠ [] := by
  intro h
  have hh := lowerRun_head pick ox y n
  simp [h] at hh

/-- Every nonempty westward reset run ends at the fixed head fork. -/
theorem lowerRun_endpoint (pick : Nat → Bool) (ox y : Int) (n : Nat) :
    (endpoint none (lowerRun pick ox y (n+1))).map Prod.fst = some (ox-1,y+8,5) := by
  induction n with
  | zero =>
    rw [lowerRun_succ, endpoint_append]
    simpa [lowerRun, endpoint] using lowerAt_endpoint pick ox y 1
  | succ n ih =>
    rw [lowerRun_succ, endpoint_append,
      endpoint_nonempty _ _ (lowerRun_nonempty pick ox y n)]
    exact ih

/-- The repeating reset part is a valid source chain for every length and
first/middle role selection. Its block boundaries remain unit steps after lift. -/
theorem lowerRun_chain (pick : Nat → Bool) (ox y : Int) (n : Nat) :
    ChainOK y none (lowerRun pick ox y n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [lowerRun_succ]
    apply chainOK_append_adjacent y _ _ (lowerAt_chain pick ox y (n+1)) ih
    intro a b ha hb
    have haPos : a.1 = (ox-1+32*((n+1:Nat):Int)-32,y+8,5) := by
      simpa [ha] using lowerAt_endpoint pick ox y (n+1)
    cases n with
    | zero => simp [lowerRun] at hb
    | succ n =>
      have hbPos : b.1 = (ox-1+32*((n+1:Nat):Int),y+8,4) := by
        simpa [hb] using lowerRun_head pick ox y n
      have hy : y+8 < y+13 := by omega
      simp [lift, distance, haPos, hbPos, hy]
      ring

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

/-- The decomposition is the actual routeRaw constructor, including its
first/middle phase selection and westward fork translation. -/
theorem routeRaw_eq (ox y : Int) (n : Nat) :
    routeRaw false ox y n = routePrefix ox y n ++
      (resetPiece false .head).map (moved (ox-1,y,0)) := by
  simp [routeRaw, routePrefix, tailBlock, lowerRun, lowerAt, lowerBlock,
    List.map_append, moved, add, sub_eq_add_neg, Int.add_assoc, Int.add_comm,
    Int.add_left_comm]

/-- Initial tail and arbitrary lower-run join by a unit vertical source step. -/
theorem routePrefix_chain (ox y : Int) (n : Nat) : ChainOK y none (routePrefix ox y n) := by
  have ht : ChainOK y none (tailBlock.map (moved (ox+32*(n:Int)-1,y,0))) := by
    simpa using (chainOK_moved 0 (ox+32*(n:Int)-1,y,0) none tailBlock).mpr tailBlock_chain
  apply chainOK_append_adjacent y _ _ ht (lowerRun_chain _ ox y n)
  intro a b ha hb
  have haPos : a.1 = (ox+32*(n:Int)-1,y+8,5) := by
    have h := endpoint_position_moved tailBlock (0,8,5)
      (ox+32*(n:Int)-1,y,0) tailBlock_endpoint
    simpa [ha, add, Int.add_comm] using h
  cases n with
  | zero => simp [lowerRun] at hb
  | succ n =>
    have hbPos : b.1 = (ox-1+32*((n+1:Nat):Int),y+8,4) := by
      simpa [hb] using lowerRun_head (fun j => decide (j=n+1)) ox y n
    have hy : y+8 < y+13 := by omega
    simp [lift, distance, haPos, hbPos, hy]
    ring

/-- The complete reset prefix ends at the head fork even at length zero. -/
theorem routePrefix_endpoint (ox y : Int) (n : Nat) :
    (endpoint none (routePrefix ox y n)).map Prod.fst = some (ox-1,y+8,5) := by
  unfold routePrefix
  rw [endpoint_append]
  cases n with
  | zero =>
    have h := endpoint_position_moved tailBlock (0,8,5) (ox-1,y,0) tailBlock_endpoint
    simpa [lowerRun, endpoint, add, Int.add_comm] using h
  | succ n =>
    rw [endpoint_nonempty _ _ (lowerRun_nonempty _ ox y n)]
    exact lowerRun_endpoint _ ox y n

/-- Raw reset route succeeds locally for every word length; namespace keying
and endpoint face patches are handled by the next layer. -/
theorem routeRaw_chain (ox y : Int) (n : Nat) : ChainOK y none (routeRaw false ox y n) := by
  rw [routeRaw_eq]
  have hh : ChainOK y none ((resetPiece false .head).map (moved (ox-1,y,0))) := by
    simpa using (chainOK_moved 0 (ox-1,y,0) none (resetPiece false .head)).mpr
      (reset_piece_chain .head)
  apply chainOK_append_adjacent y _ _ (routePrefix_chain ox y n) hh
  intro a b ha hb
  have haPos : a.1 = (ox-1,y+8,5) := by simpa [ha] using routePrefix_endpoint ox y n
  have hbPos : b.1 = (ox-1,y+8,6) := by
    have h := head_position_moved (resetPiece false .head) (0,8,6)
      (ox-1,y,0) (reset_head_position .head)
    simpa [hb, resetFirst, add, Int.add_comm] using h
  have hy : y+8 < y+13 := by omega
  simp [lift, distance, haPos, hbPos, hy]

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

/-- The source tail alone supplies at least two route cells. -/
theorem routeRaw_length_two (ox y : Int) (n : Nat) : 2 ≤ (routeRaw false ox y n).length := by
  have ht : 2 ≤ (resetPiece false .tail).length := by decide +kernel
  simp only [routeRaw, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

/-- The first source edge rises within the lower lifted band. -/
theorem routeRaw_first_edge (ox y : Int) (n : Nat) :
    distance (lift y ((routeRaw false ox y n)[1]'(by have := routeRaw_length_two ox y n; omega)).1)
      (lift y ((routeRaw false ox y n)[0]'(by have := routeRaw_length_two ox y n; omega)).1) =
          1 := by
  change distance (lift y (add (0,2,1) (ox+32*(n:Int)-1,y,0)))
    (lift y (add (0,2,0) (ox+32*(n:Int)-1,y,0))) = 1
  have hy : 2+y < y+13 := by omega
  simp [add, lift, distance, hy]

/-- Last cell of the head, observed as the first cell of the reversed route. -/
theorem routeRaw_reverse_first (ox y : Int) (n : Nat) :
    ((routeRaw false ox y n).reverse[0]'(by simp; have := routeRaw_length_two ox y n; omega)).1 =
      (ox-1,y+18,0) := by
  simp only [routeRaw_eq, List.reverse_append]
  change (add (0,18,0) (ox-1,y,0)) = _
  simp [add, Int.add_comm]

/-- Penultimate head cell, also inside the upper unsheared band. -/
theorem routeRaw_reverse_second (ox y : Int) (n : Nat) :
    ((routeRaw false ox y n).reverse[1]'(by simp; have := routeRaw_length_two ox y n; omega)).1 =
      (ox-1,y+18,-1) := by
  simp only [routeRaw_eq, List.reverse_append]
  change (add (0,18,-1) (ox-1,y,0)) = _
  simp [add, Int.add_comm]

/-- The last source edge stays adjacent after lifting, so its outward launch
patch does not affect shear totality. -/
theorem routeRaw_last_edge (ox y : Int) (n : Nat) :
    distance (lift y ((routeRaw false ox y n)[(routeRaw false ox y n).length-1]'(by
      have := routeRaw_length_two ox y n; omega)).1)
      (lift y ((routeRaw false ox y n)[(routeRaw false ox y n).length-2]'(by
      have := routeRaw_length_two ox y n; omega)).1) = 1 := by
  have h0 := routeRaw_reverse_first ox y n
  have h1 := routeRaw_reverse_second ox y n
  rw [List.getElem_reverse] at h0 h1
  simp only [Nat.sub_zero, Nat.sub_sub, Nat.reduceAdd] at h0 h1
  have hy : ¬ y+18 < y+13 := by omega
  simp [h0, h1, lift, distance, hy]

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.ProbeReader (paritySpell)

theorem keyedRoute_eq (p : Bool) (ox y : Int) (n : Nat) (launch : String) :
    keyedRoute p ox y n launch = (routeRaw p ox y n).zipIdx.map fun ti =>
      keyedAt p launch (routeRaw p ox y n).length ti.2 ti.1 := rfl

/-- Keying and endpoint face patches never move a source occurrence. -/
theorem keyedAt_position (p : Bool) (launch : String) (len i : Nat) (t : TileAt) :
    (keyedAt p launch len i t).1 = t.1 := by
  unfold keyedAt
  split_ifs <;> rfl

/-- Away from endpoint indices, keying is one common map on every face. -/
theorem keyedAt_interior (p : Bool) (launch : String) (len i : Nat) (t : TileAt)
    (hi : i ≠ 0) (hl : i+1 ≠ len) (e : Direction 3) :
    (keyedAt p launch len i t).2 e =
      (t.2 e).map (fun l => prefixLabel "DRP" (l ++ "#DRP.PFX")) := by
  simp [keyedAt, hi, hl, relabel, Option.map_map, Function.comp_def]

/-- A crossing between two interior occurrences retains its common source
wire after the actual namespace map. -/
theorem keyedAt_edge (p : Bool) (launch : String) (len i : Nat) (y : Int) (a b : TileAt)
    (hi : i ≠ 0) (hl : i+1 < len) (hlast : i+2 ≠ len) (h : EdgeOK y a b) :
    EdgeOK y (keyedAt p launch len i a) (keyedAt p launch len (i+1) b) := by
  rcases h with h | ⟨g, ha, hb, hz⟩
  · apply Or.inl
    simpa only [keyedAt_position] using h
  · refine Or.inr ⟨prefixLabel "DRP" (g ++ "#DRP.PFX"), ?_, ?_, ?_⟩
    · rw [keyedAt_position, keyedAt_position, keyedAt_interior _ _ _ _ _ hi (by omega)]
      simp [ha]
    · rw [keyedAt_position, keyedAt_position, keyedAt_interior _ _ _ _ _ (by omega) (by omega)]
      simp [hb]
    · simpa only [keyedAt_position] using hz

/-- Exact keyed route preserves ChainOK for arbitrary length, origin and public
launch. Endpoint changes use geometric adjacency; all other edges use the
uniform source label map. -/
theorem keyedRoute_chain (ox y : Int) (n : Nat) (launch : String) :
    ChainOK y none (keyedRoute false ox y n launch) := by
  rw [keyedRoute_eq]
  apply chainOK_of_getEdge
  intro i hi
  simp only [List.length_map, List.length_zipIdx] at hi
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  by_cases hz : i=0
  · subst i
    apply Or.inl
    simpa only [keyedAt_position] using routeRaw_first_edge ox y n
  · by_cases he : i+2 = (routeRaw false ox y n).length
    · apply Or.inl
      simp only [keyedAt_position]
      have h0 : i = (routeRaw false ox y n).length-2 := by omega
      have h1 : i+1 = (routeRaw false ox y n).length-1 := by omega
      simpa only [← h1, ← h0] using routeRaw_last_edge ox y n
    · exact keyedAt_edge false launch _ i y _ _ hz hi he
        (chainOK_getEdge y _ (routeRaw_chain ox y n) i hi)

end Tile.Construction.FrameZero.Drop

end

section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

/-- Raw source route starts immediately north of the last station fork. -/
theorem routeRaw_head (ox y : Int) (n : Nat) :
    (routeRaw false ox y n).head?.map Prod.fst = some (ox+32*(n:Int)-1,y+2,0) := by
  change some (add (0,2,0) (ox+32*(n:Int)-1,y,0)) = _
  simp [add, Int.add_comm]

/-- The exact first indexed face patch leaves the route entry position intact. -/
theorem keyedRoute_head (ox y : Int) (n : Nat) (launch : String) :
    (keyedRoute false ox y n launch).head?.map Prod.fst = some (ox+32*(n:Int)-1,y+2,0) := by
  rw [keyedRoute_eq]
  have h := routeRaw_head ox y n
  cases hh : routeRaw false ox y n with
  | nil => simp [hh] at h
  | cons a as =>
    simpa only [List.zipIdx_cons, List.map_cons, List.head?_cons, Option.map_some,
      keyedAt_position, hh] using h

/-- Existing passTiles is exactly its station prefix followed by keyedRoute. -/
theorem passTiles_eq (bits : List Bool) (ox y : Int) (launch : String) :
    passTiles bits ox y launch = sourceStations bits ox y 0 ++
      keyedRoute false ox y bits.length launch := rfl

/-- Source chain validity for every input word, including the empty word's
standalone reset route. No success assumption occurs in this theorem. -/
theorem passTiles_chain (bits : List Bool) (ox y : Int) (launch : String) :
    ChainOK y none (passTiles bits ox y launch) := by
  rw [passTiles_eq]
  apply chainOK_append_adjacent y _ _ (sourceStations_chain bits ox y 0)
    (keyedRoute_chain ox y bits.length launch)
  intro a b ha hb
  cases bits with
  | nil => simp [sourceStations, endpoint] at ha
  | cons bit bits =>
    have haPos : a.1 = (ox+32*((bits.length+1:Nat):Int)-1,y+1,0) := by
      simpa [ha] using sourceStations_endpoint bit bits ox y 0
    have hbPos : b.1 = (ox+32*((bits.length+1:Nat):Int)-1,y+2,0) := by
      have h := keyedRoute_head ox y (bit :: bits).length launch
      rw [hb] at h
      simpa using h
    have hy1 : y+1 < y+13 := by omega
    have hy2 : y+2 < y+13 := by omega
    simp [lift, distance, haPos, hbPos, hy1, hy2]

/-- The actual checked DROP7 writer returns a source occurrence list for every
word and public launch. This discharges failure before occurrence indexing. -/
theorem writer_some_proof (bits : List Bool) (ox y : Int) (launch : String) :
    ∃ out, writer bits ox y launch = some out := by
  unfold writer
  exact shear_success y _ (chainOK_relabel7 launch y none _ (passTiles_chain bits ox y launch))

end Tile.Construction.FrameZero.Drop

end



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.FrameZero in
open Tile.Construction.FrameZero.Drop in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Prefix.NativeReturn (Pt) in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Prefix.DropSource in
open Tile.Geometry in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Prefix.ProbeReader (paritySpell) in
open Tile.Construction.Prefix.DropSource in
theorem solution :
    ∀ (bits : List Bool) (ox y : Int) (launch : String),
    ∃ out, writer bits ox y launch = some out :=
  @Tile.Construction.FrameZero.Drop.writer_some_proof
end
