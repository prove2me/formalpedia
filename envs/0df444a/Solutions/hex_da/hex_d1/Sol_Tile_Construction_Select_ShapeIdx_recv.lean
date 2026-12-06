-- Prove2me | solution 1 for Tile.Construction.Select.ShapeIdx.recv
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:12:35.314096+00:00
-- url     : https://prove2.me/submissions/d4bfe6d1-8ba4-43db-b116-a3f3788dc105

import Definitions.hex_95.hex_ac.Def_Tile_Construction_Select_ShapeIdx

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Family.SelectStock
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

theorem evenData_slots : ∀ i : Fin 4, (evenData i).slots = BF.data.slots
  | 0 => rfl
  | 1 => BF1e.slots_eq
  | 2 => BF2e.slots_eq
  | 3 => BF3e.slots_eq

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Select.ShapeFacts
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeFacts

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

theorem mem_shapes (b bp : Bool) : (b, bp) ∈ shapes := by
  cases b <;> cases bp <;> decide

theorem evenData_side (i : Fin 4) :
    Tile.Construction.Family.Select.evenData i =
      { Tile.Construction.Family.Select.evenData 0 with optTable :=
          (Tile.Construction.Family.Select.evenData i).optTable } := by
  fin_cases i <;> rfl

theorem recvAll_eq (i : Fin 4) : recvAll (Tile.Construction.Family.Select.evenData i) = true := by
  have h : recvAll (Tile.Construction.Family.Select.evenData i) =
      recvAll Tile.Construction.Select.Select.BF.data := by
    simp only [recvAll, recvOK, Tile.Construction.Family.Select.evenData_slots i]
  rw [h]
  decide +kernel

end Tile.Construction.Select.ShapeFacts



end

-- source: Tile.Construction.Select.ShapeIdx
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeIdx

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

open Tile.Construction.Select.ShapeFacts (evenData_side shapes mem_shapes boundary after cls recvOK recvAll launchAll commitAll)

theorem idxAll_opt (D : Data) (o : List (List (Bool × ℕ))) :
    idxAll { D with optTable := o } = idxAll D := rfl

theorem idxAll_eq (i : Fin 4) : idxAll (Tile.Construction.Family.Select.evenData i) = true := by
  rw [evenData_side i, idxAll_opt]
  decide +kernel

theorem mem_dirs (f : Direction 3) : f ∈ dirs := by
  obtain ⟨a, s⟩ := f
  fin_cases a <;> cases s <;> decide

theorem mem_zipIdx {l : List Slot} {j : ℕ} {y : Slot} (h : l[j]? = some y) : (y, j) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 h

/-- Decoding the Boolean "after" transfer. -/
theorem after_decode {a b c d : Bool}
    (h : (!a || b || c || d) = true) (ha : a = true) : b = true ∨ c = true ∨ d = true := by
  subst ha
  cases b <;> cases c <;> cases d <;> simp_all

/-- **Receivers of a non-boundary glued face.** -/
theorem recv_proof (i : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot} {f : Direction 3} {c : ℕ}
    {A : List Sel}
    (hy : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some y)
    (hf : y.2.1.face f = some (c, A)) (hnb : boundary bb j f = false)
    {bb' bp' : Bool} {j' : ℕ} {z : Slot}
    (hz : ((Tile.Construction.Family.Select.evenData i).slots bb' bp')[j']? = some z)
    (hc : cls z.2.1 f.opposite = some (canon c)) :
    z.1 = Tile.ATAM.nbr y.1 f ∧
      (after bb' j' = true → after bb j = true ∨ (bb = false ∧ j = 8) ∨
        (j = 4 ∧ bb' = true ∧ j' = 5)) ∧
      (z.2.1.face f.opposite).map Prod.snd = some A ∧
      ((1 ≤ j' ∧ (((Tile.Construction.Family.Select.evenData i).slots bb' bp')[j' - 1]?).map
          Prod.fst = some y.1 ∧
          (A = [Sel.t] → Sel.s ∉ z.2.1.sels)) ∨
        (1 ≤ j ∧ (((Tile.Construction.Family.Select.evenData i).slots bb bp)[j - 1]?).map Prod.fst =
            some z.1)) := by
  have h1 := Tile.Construction.Select.ShapeFacts.recvAll_eq i
  have h2 := idxAll_eq i
  unfold recvAll at h1
  unfold idxAll at h2
  rw [List.all_eq_true] at h1 h2
  have h1a := h1 (bb, bp) (mem_shapes bb bp)
  have h2a := h2 (bb, bp) (mem_shapes bb bp)
  rw [List.all_eq_true] at h1a h2a
  have h1b := h1a (y, j) (mem_zipIdx hy)
  have h2b := h2a (y, j) (mem_zipIdx hy)
  rw [List.all_eq_true] at h1b h2b
  have h1c := h1b f (mem_dirs f)
  have h2c := h2b f (mem_dirs f)
  simp only [hf, hnb, Bool.false_or] at h1c h2c
  unfold recvOK at h1c
  unfold idxOK at h2c
  rw [List.all_eq_true] at h1c h2c
  have h1d := h1c (bb', bp') (mem_shapes bb' bp')
  have h2d := h2c (bb', bp') (mem_shapes bb' bp')
  rw [List.all_eq_true] at h1d h2d
  have h1e := h1d (z, j') (mem_zipIdx hz)
  have h2e := h2d (z, j') (mem_zipIdx hz)
  simp only [hc, if_true] at h1e h2e
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1e
  obtain ⟨⟨hpos, hraw⟩, hsel⟩ := h1e
  refine ⟨of_decide_eq_true hpos, ?_, ?_, ?_⟩
  · intro ha
    rcases after_decode hraw ha with h | h | h
    · exact Or.inl h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact Or.inr (Or.inl h)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2⟩)
  · simpa [hf] using hsel
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hf,
      Option.map_some, bne_iff_ne, ne_eq, Option.some.injEq, Bool.not_eq_true',
      List.elem_eq_mem, decide_eq_false_iff_not] at h2e
    rcases h2e with ⟨⟨hj, hp⟩, hts⟩ | ⟨hj, hp⟩
    · exact Or.inl ⟨hj, hp, fun hA => by
        rcases hts with hts | hts
        · exact absurd hA hts
        · exact hts⟩
    · exact Or.inr ⟨hj, hp⟩

end Tile.Construction.Select.ShapeIdx



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.ShapeIdx in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp) in
open Tile.Construction.Select.Fibres (canon) in
open Tile.Construction.Select.BondGraph (shapeLen dirs) in
open Tile.Construction.Select.ShapeFacts (shapes boundary after cls recvOK recvAll launchAll commitAll) in
theorem solution :
    ∀ (i : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot} {f : Direction 3} {c : ℕ}
    {A : List Sel}
    (hy : ((Tile.Construction.Family.Select.evenData i).slots bb bp)[j]? = some y)
    (hf : y.2.1.face f = some (c, A)) (hnb : boundary bb j f = false)
    {bb' bp' : Bool} {j' : ℕ} {z : Slot}
    (hz : ((Tile.Construction.Family.Select.evenData i).slots bb' bp')[j']? = some z)
    (hc : cls z.2.1 f.opposite = some (canon c)),
    z.1 = Tile.ATAM.nbr y.1 f ∧
      (after bb' j' = true → after bb j = true ∨ (bb = false ∧ j = 8) ∨
        (j = 4 ∧ bb' = true ∧ j' = 5)) ∧
      (z.2.1.face f.opposite).map Prod.snd = some A ∧
      ((1 ≤ j' ∧ (((Tile.Construction.Family.Select.evenData i).slots bb' bp')[j' - 1]?).map
          Prod.fst = some y.1 ∧
          (A = [Sel.t] → Sel.s ∉ z.2.1.sels)) ∨
        (1 ≤ j ∧ (((Tile.Construction.Family.Select.evenData i).slots bb bp)[j - 1]?).map Prod.fst =
            some z.1)) :=
  @Tile.Construction.Select.ShapeIdx.recv_proof
end
