-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Machine.terminalPrivatePrograms_bankCap
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T21:57:15.145865+00:00
-- url     : https://prove2.me/submissions/b5826510-7191-4fc3-aaa2-a3b8ddbfec50

import Mathlib
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.ShortenStaticRowsAccess
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable {nSites nEdges nSeeds : ℕ}
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges)
variable (seed : A ↪ Fin nSeeds)

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- The public endpoint row gives the exact attachment sites and width of its sewn hook.
In particular no inverse search over the selected cables is needed at a terminal. -/
theorem hook_fields (binName : A → ℕ) (a : A) (d : Fin D)
    (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool) :
    let L := (output e p bin perm positive first q).layout
    let z := seedHook e p bin perm a d c source
    L.src z = .inl (if source then p.layout.src c.val else p.layout.dst c.val) ∧
      L.dst z = .inr ⟨a,.inr (.inl (d, if source then positive c.val else !(positive c.val)))⟩ ∧
      L.width z = (descriptor p.layout bin perm m binName c (some (d,true))).span := by
  let t := partition p.layout bin perm m
  let j := blocks p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  have hg := t.attach_include G a (cutSlot p.layout bin perm m a d c source)
  refine ⟨?_,?_,?_⟩
  · cases source <;> rfl
  · change Sum.inr ((t.parallel G).attach (t.includePort a (cutSlot p.layout bin perm m a d c source))) = _
    rw [hg]
    cases source <;> rfl
  · cases source <;> exact descriptor_width p.layout bin perm m binName c (some (d,true))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankIncidenceCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- Regional local records inherit any common multiplicative singleton bound. -/
theorem localRecords_of_singletons (ex : Bool) (prior payload newPrior newPayload : N.Site → ℕ)
    (C : ℕ) (h : ∀ v, localRecords N ex newPrior newPayload (fun u => u = v) ≤
      C * localRecords N ex prior payload (fun u => u = v)) (test : N.Site → Prop) :
    localRecords N ex newPrior newPayload test ≤ C * localRecords N ex prior payload test := by
  let near := univ.filter test
  have he : test = fun u => id u ∈ near := by funext u; apply propext; simp [near]
  rw [he,localRecords_near N ex newPrior newPayload id near,localRecords_near N ex prior payload id near,
    mul_sum]
  exact sum_le_sum (fun v _ => h v)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseSweep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- A block contributes exactly one occurrence per factor and copy. -/
theorem BoxBlock.length_visits (b : BoxBlock) : b.visits.length = b.copies * b.factors.length := by
  simp [visits, List.length_flatMap, List.map_const']

/-- The sparse directory visits exactly the local factors in the specified cell semantics. -/
theorem Directory.blocks_visits (D : Directory) : D.blocks.flatMap BoxBlock.visits = D.occurrences := by
  rcases D with ⟨boxes, rs, counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [blocks, occurrences, BoxBlock.visits] at ih ⊢ <;> exact ih

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm) (v : p.layout.Site)

/-- The output has precisely the original external port width at each inherited site. -/
theorem output_portWidth [Fintype P] :
    portWidth (output e p bin perm positive first q).layout (.inl v) = portWidth p.layout v := by
  let G := (output e p bin perm positive first q).layout
  let ports : {t : P // G.attach t = .inl v} ≃ {t : P // p.layout.attach t = v} :=
    Equiv.subtypeEquivRight fun _ => ⟨Sum.inl.inj,congrArg Sum.inl⟩
  exact Fintype.sum_equiv ports _ _ fun _ => rfl

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetSteps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)
open scoped Classical

/-- The compact count agrees with the number of rows visited by the private scan. -/
theorem Directory.visitCount_eq (D : Directory) : D.visitCount = D.occurrences.length := by
  rw [visitCount, ← D.blocks_visits, List.length_flatMap]
  simp only [BoxBlock.length_visits]

namespace Gadget

end Gadget
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketBox
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Paid

open BankPacket PaidBox CellSparse Word
open scoped Classical

variable {n : ℕ} (w : Fin n → ℕ)

variable (x : I w → ℕ)

private theorem tie_read (r : Fin n) : (tie w r).read x = bundleTie w x r := by
  simp [tie,bundleTie,RecordCode.read,field,port,PortCode.read,WidthExpr.eval,Op.apply,off,PoolCircuit.scale_eval]

/-- The emitted packet materializes the relocated actual staged records and the fixed
physical bundle ties. The incoming operands may be any values; on a genuine branch
the paid-box operand compiler provides exactly the actual multiplicity-dependent header. -/
theorem read_rows :
    (rows w).map (RecordCode.read x) =
      ((decode w (fun i => x (.inr (.inr (.inl i))))).map (fun r => withBoxID (x (.inr (.inl ()))) (r.shift (x (.inl ()))))) ++
        List.ofFn (bundleTie w x) := by
  simp only [rows,PaidBox.decode,List.map_append,List.map_ofFn,Function.comp_def,List.map_cons,List.map_nil,tie_read]
  rfl

end Packing.BankPacket.Paid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket BankCircuit Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The single factor contains its tag, two lengths, the lane addresses, and all
two-to-the-arity gadget positions. Its length is independent of the IDs' values. -/
theorem factor_length (position : e.Entry → ℕ) (i : Fin e.count) (v : (e.net i).Site) :
    (Packet.factor (PaidBox.tableFactor e position i v)).length =
      3 + PaidBox.arity e i v + 2^(PaidBox.arity e i v) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Packet.factor,Packet.vector,PaidBox.arity]
  omega

/-- Equality with the two length-prefixed parts of the private packet wire format,
for every possible setting of the public arithmetic operands. -/
theorem encoded_words (position : e.Entry → ℕ) (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) :
    (Packet.fieldList Packet.record ((format e first v).2.map (RecordCode.read x))).length +
      (Packet.fieldList (Packet.fieldList Packet.factor) (metadata e position v)).length =
        wordCount e first v := by
  rw [← tape_eval, List.length_map,wordCount]
  congr 1
  rcases v with _ | _ | ⟨i,v⟩
  · rfl
  · rfl
  · simp [metadata,metadataSize,Packet.fieldList,factor_length]
    omega

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket Word Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Full static mass of the stored one-copy gadget matrix. -/
theorem paid_staticMass (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidBox.tableFactor e position a v).staticMass =
      (PaidBox.arity e a v + 1)*(2^(PaidBox.arity e a v) + 1) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Factor.staticMass,PaidBox.arity]

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankMergeCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open CellSparse BankPacket Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- All operands that vary with the history or the relocation leave the public
guard size fixed, including the profile's selector width. -/
theorem emitted_recordNodes (first : Fin D × Bool) (v : TemplateSite e) (x : (format e first v).1 → ℕ) :
    Directory.recordNodes ((format e first v).2.map (RecordCode.read x)) = guardNodes e first v := by
  rcases v with _ | _ | ⟨i,v⟩ <;>
    simp [guardNodes,Directory.recordNodes,format,origin,terminal,Paid.rows,OAI.Computability.BorderVNP.Packing.BankPacket.ordered,OAI.Computability.BorderVNP.Packing.BankPacket.zero,OAI.Computability.BorderVNP.Packing.BankPacket.ties,OAI.Computability.BorderVNP.Packing.BankPacket.Paid.tie,
      Record.guardMassBound,RecordCode.read,Word.WidthExpr.eval,List.map_ofFn,Function.comp_def]

/-- Exact charge for the one-copy table entry stored at each seed site. -/
theorem emitted_tableNodes (position : e.Entry → ℕ) (v : TemplateSite e) :
    Directory.tableNodes (metadata e position v) = stored e v := by
  rcases v with _ | _ | ⟨i,v⟩ <;> simp [Directory.tableNodes,metadata,stored,paid_staticMass]

private theorem skip_ofFn {n : ℕ} {α β : Type*} (f : α → Option β) (g : Fin n → α)
    (h : ∀ i, f (g i) = none) : (List.ofFn g).filterMap f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  rw [h i] at he
  cases he

private theorem origin_blocks {A : ℕ} (x : SiteInput D A → ℕ) (first : Fin D × Bool)
    (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((origin m first).map (RecordCode.read x)) = [] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [origin,OAI.Computability.BorderVNP.Packing.BankPacket.ordered,OAI.Computability.BorderVNP.Packing.BankPacket.zero,OAI.Computability.BorderVNP.Packing.BankPacket.ties,List.map_ofFn,Function.comp_def,RecordCode.read,resolve]
  rintro r (⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩) <;> rfl

private theorem terminal_blocks {A : ℕ} (x : SiteInput D A → ℕ) (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((terminal m).map (RecordCode.read x)) = [] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [terminal,OAI.Computability.BorderVNP.Packing.BankPacket.ordered,OAI.Computability.BorderVNP.Packing.BankPacket.zero,OAI.Computability.BorderVNP.Packing.BankPacket.ties,List.map_ofFn,Function.comp_def,RecordCode.read,resolve]
  rintro r (⟨_,rfl⟩ | rfl | ⟨_,rfl⟩) <;> rfl

/-- Resolution of the sole public paid-box reference in the full cell's
directory; the bundle ties and lane equalities introduce no other block. -/
theorem paid_blocks {n : ℕ} (w : Fin n → ℕ) (x : Paid.Input n (∑ r,w r) → ℕ)
    (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((Paid.rows w).map (RecordCode.read x)) =
      [⟨x (.inl ()) + x (.inr (.inr (.inl (some none)))), x (.inr (.inr (.inl none))),
        ∑ r,w r, boxes.getD (x (.inr (.inl ()))) []⟩] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [Paid.read_rows,PaidBox.decode,Paid.withBoxID,Record.shift,resolve,List.map_ofFn,Function.comp_def]
  rw [skip_ofFn _ _ (fun _ => rfl),skip_ofFn _ _ (fun _ => rfl)]
  rfl

/-- Static resolved sweep cost and expanded traversal count of the actual site
rows, as used in the merged cell compiler. -/
theorem emitted_blocks (position : e.Entry → ℕ) (first : Fin D × Bool) (boxes : List (List Factor))
    (j : ℕ) (h : Fin e.count → ℕ) (v : TemplateSite e) (x : (format e first v).1 → ℕ)
    (hx : ResolvedOperands e position first boxes h v x) :
    let bs := Directory.resolvedRows boxes ((format e first v).2.map (RecordCode.read x))
    Directory.blockNodes bs = sweepNodes e v ∧
      (bs.map fun b => b.copies*b.factors.length).sum = bankUses e j h v := by
  rcases v with _ | _ | ⟨i,v⟩
  · dsimp only [format]
    rw [origin_blocks (m := m) (A := e.count) x first boxes]
    exact ⟨rfl,rfl⟩
  · dsimp only [format]
    rw [terminal_blocks (m := m) (D := D) (A := e.count) x boxes]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hid,hcount⟩ := hx
    dsimp only [format]
    rw [paid_blocks (PaidBox.widths (e.net i) v) x boxes,hid,hcount]
    simp [Directory.blockNodes,sweepNodes,bankUses,paid_staticMass]

open CellSparse.Packet.Source ParseBatchSort BankBoxOrdinal

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals BankCharges
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

private theorem staticLoad_le (first : Fin D × Bool) (v : TemplateSite e) :
    staticLoad e first v ≤ templateBound e :=
  (Finset.single_le_sum (fun i _ => Nat.zero_le (staticLoad e first i)) (Finset.mem_univ v)).trans
    (Finset.single_le_sum (fun u _ => Nat.zero_le (∑ i, staticLoad e u i)) (Finset.mem_univ first))

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private theorem oldSlab_le (prior payload : (G e p bin perm positive first q).Site → ℕ) (v : p.layout.Site) :
    incidentWidth p.layout v + portWidth p.layout v ≤
      localRecords (G e p bin perm positive first q) true prior payload (fun u => u = .inl v) := by
  let L := G e p bin perm positive first q
  let old : L.Site := .inl v
  have hw := output_incidentWidth_le e p bin perm positive first q v
  have hp := output_portWidth e p bin perm positive first q v
  apply (Nat.add_le_add hw hp.symm.le).trans
  have h := local_incidence_le L true prior payload old (fun _ => True) L.width bits
    (fun c => Nat.le_add_left _ 1) (fun t => Nat.le_add_left _ 1)
  let equiv : Inherited.Incident L old ≃ {c : L.Edge // True ∧ (L.src c = old ∨ L.dst c = old)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun hc => ⟨trivial,hc⟩,And.right⟩
  have he := Fintype.sum_equiv equiv (fun c => L.width c.val) (fun c => L.width c.val) (fun _ => rfl)
  refine (Nat.add_le_add_right he.le _).trans ?_
  convert! h using 1
  congr! 3

/-- Complete local history and payload on any region of an actual sewn output.
The right hand side uses the retained physical-record estimate for that very
histogram. In particular the multiplier is independent of the attained copy
counts, the number of sites and the cover level. -/
theorem output_load_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (test : (G e p bin perm positive first q).Site → Prop) :
    localRecords (G e p bin perm positive first q) ex
        (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test ≤
      loadMultiplier e * localRecords (G e p bin perm positive first q) ex
        (Sum.elim prior (fun _ => 0))
        (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) test := by
  let L := G e p bin perm positive first q
  let hist : L.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : L.Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  let newHist := nextPrior e p bin perm positive first q prior
  let newPay := nextPayload e p bin perm positive first q payload
  apply localRecords_of_singletons L ex hist pay newHist newPay
  intro v
  let M := localRecords L ex hist pay (fun u => u = v)
  have one : 1 ≤ M := one_le_siteRecords L ex hist pay v
  let rows := tieRows L (gathered e p bin perm positive first q v) v
  have row : rows ≤ M := tieRows_le L ex hist pay _ v
  have hrow := Nat.mul_le_mul_left 1100 row
  have hstatic := Nat.mul_le_mul_left (templateBound e) one
  rw [Nat.mul_one] at hstatic
  have hswap := exchange_site_records L ex hist pay newHist newPay v
  change _ + boxCost ex (hist v) (pay v) = M + boxCost ex (newHist v) (newPay v) at hswap
  change _ ≤ loadMultiplier e * M
  rw [loadMultiplier,Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul,Nat.add_mul,one_mul]
  rcases v with old | ⟨a,v⟩
  · cases ex with
    | false =>
      change _ + (prior old + 1) = M + (prior old + 1100*rows + 1) at hswap
      omega
    | true =>
      have hs : incidentWidth p.layout old + portWidth p.layout old ≤ M :=
        oldSlab_le e p bin perm positive first q hist pay old
      change _ + (prior old + (1+payload old)) =
        M + ((prior old+1100*rows)+(1+(payload old+(incidentWidth p.layout old+portWidth p.layout old)))) at hswap
      omega
  · have hs := staticLoad_le e first v
    cases ex with
    | false =>
      change _ + 1 = M + (staticLoad e first v+1100*rows+1) at hswap
      omega
    | true =>
      have ht := BankCharges.tile_le e p bin perm positive first q true prior payload
        (fun u => u = (.inr ⟨a,v⟩ : L.Site))
      have hv : sparse e v + volume e (blocks p.layout bin perm m a) (q a).val v ≤ BankCharges.bound e * M := by
        let site : L.Site := .inr ⟨a,v⟩
        let f := BankCharges.charge e p bin perm positive first q true
        have h := Finset.single_le_sum (fun z _ => Nat.zero_le (if z = site then f z else 0)) (Finset.mem_univ site)
        exact (by simpa only [testedWidth,ite_true] using h : f site ≤ testedWidth f (fun z => z = site)).trans ht
      change _ + (0+(1+bankUses e (blocks p.layout bin perm m a) (q a).val v)) =
        M + ((staticLoad e first v+1100*rows)+(1+volume e (blocks p.layout bin perm m a) (q a).val v)) at hswap
      omega

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- New rows never create a one-copy factor visit. Earlier visits, including their
relative address, copy ordinal, sign and selected table position, retain their order. -/
theorem Site.retain_occurrences (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).directory.occurrences = s.directory.occurrences := by
  have hn : (cuts.flatMap (fun _ => ([] : List Occurrence))) = [] := by induction cuts <;> simp_all
  simp only [Site.directory,Directory.occurrences,Site.retain_rows,List.flatMap_append,List.flatMap_map,
    Slice.record,hn,List.append_nil]
  rfl

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedTieCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
  (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (v : p.layout.Site)

/-- Exact number of inherited band ties and external-port ties charged at the
old site, expressed in terms of its original local packet. -/
theorem old_tieRows [Fintype P] :
    tieRows (L e p bin perm positive first q) (gathered e p bin perm positive first q (.inl v)) (.inl v) =
      Fintype.card (Incident p.layout v) * Fintype.card (Band D) + Fintype.card {t : P // p.layout.attach t = v} := by
  let G := L e p bin perm positive first q
  let ports : {t : P // G.attach t = .inl v} ≃ {t : P // p.layout.attach t = v} :=
    Equiv.subtypeEquivRight fun _ => ⟨Sum.inl.inj,congrArg Sum.inl⟩
  have hw := Fintype.card_congr (tiedWiresEquiv e p bin perm positive first q v)
  rw [Fintype.card_prod] at hw
  exact congrArg₂ (· + ·) hw.symm (Fintype.card_congr ports)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedSiteCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- Carrying the old complete bank and factor observations adds exactly the
previous input width to the cumulative expanded budget. -/
theorem Site.expandedLoad_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).expandedLoad = s.expandedLoad + s.incoming := by
  simp only [expandedLoad,Directory.visitCount_eq,s.retain_occurrences]
  change s.work + s.incoming + s.directory.occurrences.length = _
  omega

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m) (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (binName : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (old : p.layout.Site) {next : ℕ} (oldID : p.layout.Edge ↪ Fin ne)
  (newID : (G_C247 e p bin perm positive first q).Edge ↪ Fin next)

/-- The actual cut-descriptor enumeration has the cardinal charged at its
owning physical site, including the retained self-loop convention. -/
theorem layerCuts_length :
    (layerCuts e p bin perm binName positive first q old oldID newID portID).length =
      tieRows (G_C247 e p bin perm positive first q) (gathered e p bin perm positive first q (.inl old)) (.inl old) := by
  rw [old_tieRows e p bin perm positive first q old]
  simp [layerCuts,LayerRow]

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBirthCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse Crossing BankCharges BankPacket Shortening Shortening.StaticRows
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The complete intrinsic site directory created by a frozen seed template
with appended clipped equalities. The formulas hold for all installed bit
addresses and every attained count vector. -/
theorem Site.birth_metrics (s : Site) (position : e.Entry → ℕ) (first : Fin D × Bool)
    (v : TemplateSite e) (x : (format e first v).1 → ℕ) (extra : List Record) (j : ℕ) (h : Fin e.count → ℕ)
    (hb : s.boxes = metadata e position v)
    (hr : s.rows = (format e first v).2.map (RecordCode.read x) ++ extra)
    (he : ∀ r ∈ extra, ∃ n w a b, r = .equal n w a b)
    (hx : ResolvedOperands e position first s.boxes h v x) :
    s.staticNodes = InheritedBank.staticLoad e first v + 1034*extra.length ∧
      s.expandedLoad = s.work + bankUses e j h v := by
  let rs := (format e first v).2.map (RecordCode.read x)
  let bs := Directory.resolvedRows s.boxes rs
  have none : Directory.resolvedRows s.boxes extra = [] := by
    apply Directory.resolvedRows_wires
    intro r hm id b c st
    obtain ⟨n,w,a,d,rfl⟩ := he r hm
    simp
  have blocks : s.directory.blocks = bs := by
    change Directory.resolvedRows s.boxes s.rows = _
    rw [hr,Directory.resolvedRows_append,none,List.append_nil]
  have words := encoded_words e position first v x
  change (Packet.fieldList Packet.record rs).length +
    (Packet.fieldList (Packet.fieldList Packet.factor) (metadata e position v)).length = wordCount e first v at words
  obtain ⟨hw,hg⟩ := equalityCosts extra he
  have wg : (Packet.fieldList Packet.record s.rows).length = (Packet.fieldList Packet.record rs).length + 9*extra.length := by
    rw [hr]
    simp only [Packet.fieldList,List.length_cons,List.flatMap_append,List.length_append,hw,rs]
    omega
  have g : Directory.recordNodes s.rows = guardNodes e first v + 1025*extra.length := by
    rw [hr,Directory.recordNodes_append,emitted_recordNodes,hg]
  have t : Directory.tableNodes s.boxes = stored e v := hb ▸ emitted_tableNodes e position v
  obtain ⟨hs,hv⟩ := emitted_blocks e position first s.boxes j h v x hx
  change Directory.blockNodes bs = _ at hs
  change (bs.map fun b => b.copies*b.factors.length).sum = _ at hv
  constructor
  · rw [staticNodes,wg,g,t,blocks,hs,hb,InheritedBank.staticLoad]
    omega
  · rw [expandedLoad,Directory.visitCount,blocks,hv]

namespace PaidSite

variable (position : e.Entry → ℕ) (first : Fin D × Bool) (a : Fin e.count) (v : (e.net a).Site)
  (j : ℕ) (h : Fin e.count → ℕ) (incoming : ℕ)
  (starts : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)) → ℕ)

/-- The actual intrinsic paid birth directory has its fixed sparse template
cost and the exact copy-dependent work/visit volume of the physical output. -/
theorem born_charges :
    let w := PaidBox.widths (e.net a) v
    let born := born w (h a) incoming starts (PaidBox.tableFactor e position a v)
    let site : TemplateSite e := .inr (.inr ⟨a,v⟩)
    born.staticNodes = InheritedBank.staticLoad e first site ∧ born.expandedLoad = volume e j h site := by
  intro w state site
  let x := PaidBinding.fields w (h a) 0 0 (source w (h a) starts)
  have hb : state.boxes = metadata e position site := rfl
  have hr : state.rows = (format e first site).2.map (RecordCode.read x) ++ [] := by
    simp [state,Site.rows,born,PaidBinding.fragment,x,site,format,w]
  have hx : ResolvedOperands e position first state.boxes h site x := ⟨rfl,rfl⟩
  obtain ⟨hs,he⟩ := state.birth_metrics e position first site x [] j h hb hr (by simp) hx
  refine ⟨by simpa using hs,he.trans ?_⟩
  change (h a*(∑ r,w r)+h a*(∑ r,w r)) + h a = h a*(1+2*(∑ r,w r))
  ring

end PaidSite

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedProfileState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite BankJoint BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (a : S) {ns ne np : ℕ} (siteID : (G_C249 e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G_C249 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)

variable (binName : S → ℕ)

/-- The compact terminal hook block has one row per eligible old cable. -/
theorem hookRows_length (t : Fin D × Bool) :
    (hookRows e p bin perm positive first q a siteID edgeID portID binName t).length =
      Fintype.card {z : p.layout.Edge // bin z = some (perm t.1 a)} := by
  simp [hookRows,eligible]

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankProfileBirthCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  Inherited InheritedBank BankPacket BankJoint BankSite BankCharges CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (a : S)

variable {ns ne np : ℕ} (siteID : (L_C264 e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L_C264 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (binName : S → ℕ)

/-- The entire origin directory has precisely its static template and
the selected auxiliary rectangular capacity. -/
theorem origin_charges :
    let s := originSite e p bin perm positive first q a siteID edgeID portID
    let j := blocks p.layout bin perm m a
    s.staticNodes = staticLoad e first (.inl ()) ∧ s.expandedLoad = volume e j (q a).val (.inl ()) := by
  intro s j
  let x := originWords e (fields e p bin perm positive first q a siteID edgeID portID)
  have hrows : s.rows = (format e first (.inl ())).2.map (RecordCode.read x) ++ [] := by
    simp [s,originSite,Site.rows,format,x,fields,emitted,BankJoint.rows]
    rfl
  have h := s.birth_metrics e (fun _ => 0) first (.inl ()) x [] j (q a).val rfl hrows (by simp) trivial
  refine ⟨by simpa using h.1,?_⟩
  have hw : s.work = volume e j (q a).val (.inl ()) := rfl
  rw [← hw]
  simpa only [bankUses,Nat.add_zero] using h.2

/-- The terminal's actual compact hook rows each fit a distinct gather wire
charged at this exact newly inserted terminal. -/
theorem terminal_hooks_le (t : Fin D × Bool) :
    let site := seedSite e p bin perm positive first q a (.inr (.inl t))
    (hookRows e p bin perm positive first q a siteID edgeID portID binName t).length ≤
      tieRows (L_C264 e p bin perm positive first q) (gathered e p bin perm positive first q site) site := by
  intro site
  rw [hookRows_length]
  let G := L_C264 e p bin perm positive first q
  let Old := {z : p.layout.Edge // bin z = some (perm t.1 a)}
  let E := {c : G.Edge // gathered e p bin perm positive first q site c ∧ (G.src c = site ∨ G.dst c = site)}
  let side (z : Old) := decide (positive z.val = t.2)
  let edge (z : Old) := seedHook e p bin perm a t.1 z (side z)
  have dst (z : Old) : G.dst (edge z) = site := by
    apply (hook_fields e p bin perm positive first q binName a t.1 z (side z)).2.1.trans
    have he : (if side z then positive z.val else !(positive z.val)) = t.2 := by
      cases hp : positive z.val <;> cases ht : t.2 <;> simp [side,hp,ht]
    rw [he]
    rfl
  let f (z : Old) : E := ⟨edge z,trivial,Or.inr (dst z)⟩
  let recover : G.Edge → Option p.layout.Edge :=
    Sum.elim (Sum.elim (fun z => some z.val.1) (fun z => some z.val.1)) (fun _ => none)
  have back (z : Old) : recover (f z).val = some z.val := by
    change recover (seedHook e p bin perm a t.1 z (side z)) = _
    cases side z <;> rfl
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (Option.some.inj ((back x).symm.trans ((congrArg (fun z : E => recover z.val) h).trans (back y))))
  exact (Fintype.card_le_of_injective f inj).trans (Nat.le_add_right _ _)

/-- Exact costs of the terminal program before relocation. Every additional
word and guard comes from the actual stable cable-ordered hook row list. -/
theorem terminal_charges (t : Fin D × Bool) :
    let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let rows := hookRows e p bin perm positive first q a siteID edgeID portID binName t
    let v : TemplateSite e := .inr (.inl t)
    s.staticNodes = staticLoad e first v + 1034*rows.length ∧
      s.expandedLoad = volume e (blocks p.layout bin perm m a) (q a).val v := by
  intro s rows v
  let x := terminalWords e (fields e p bin perm positive first q a siteID edgeID portID) t
  have hrows : s.rows = (format e first v).2.map (RecordCode.read x) ++ rows := by
    simp [s,terminalSite,Site.rows,format,x,fields,emitted,BankJoint.rows,v,rows]
    rfl
  have he : ∀ r ∈ rows, ∃ n w a b, r = .equal n w a b := by
    intro r hr
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨_,_,_,_,rfl⟩
  have h := s.birth_metrics e (fun _ => 0) first v x rows (blocks p.layout bin perm m a) (q a).val
    rfl hrows he trivial
  refine ⟨h.1,?_⟩
  have hw : s.work = volume e (blocks p.layout bin perm m a) (q a).val v := rfl
  rw [← hw]
  simpa only [v,bankUses,Nat.add_zero] using h.2

/-- The actual born terminal fits the cumulative static and expanded charges
propagated in the selected physical history. -/
theorem terminal_within (t : Fin D × Bool) (prior payload : p.layout.Site → ℕ) :
    let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let site := seedSite e p bin perm positive first q a (.inr (.inl t))
    s.staticNodes ≤ nextPrior e p bin perm positive first q prior site ∧
      s.expandedLoad ≤ nextPayload e p bin perm positive first q payload site := by
  obtain ⟨hs,hv⟩ := terminal_charges e p bin perm positive first q a siteID edgeID portID binName t
  refine ⟨hs.le.trans (Nat.add_le_add_left (Nat.mul_le_mul (by decide : 1034 ≤ 1100) ?_) _),hv.le⟩
  exact terminal_hooks_le e p bin perm positive first q a siteID edgeID portID binName t

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankRoundSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  InheritedBank InheritedProfile CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

variable {ns ne np : ℕ} (siteID : (L_C265 e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L_C265 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full syntax and expanded work/visit count of every installed program
fit the cumulative fields on this physical layout. Only the length of the
stable cut list enters the size bound. -/
theorem roundSites_charged (prior payload : p.layout.Site → ℕ)
    (hin : ∀ v, (old v).incoming = incoming p.layout v)
    (hold : ∀ v, (old v).staticNodes ≤ prior v ∧ (old v).expandedLoad ≤ payload v)
    (hlen : ∀ v, (cuts v).length = tieRows (L_C265 e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v))
    (v : (L_C265 e p bin perm positive first q).Site) :
    let s := installed e p bin perm positive first q binName position siteID edgeID portID old cuts v
    s.staticNodes ≤ nextPrior e p bin perm positive first q prior v ∧
      s.expandedLoad ≤ nextPayload e p bin perm positive first q payload v := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · dsimp only [installed,roundSites,nextPrior,Sum.elim_inl,nextPayload]
    rw [(old v).staticNodes_retain,(old v).expandedLoad_retain,hlen v,hin v,incoming_eq_widths p.layout v]
    exact ⟨Nat.add_le_add (hold v).1 (Nat.mul_le_mul_right _ (by decide)),Nat.add_le_add_right (hold v).2 _⟩
  · obtain ⟨hs,hv⟩ := origin_charges e p bin perm positive first q a siteID edgeID portID
    exact ⟨hs.le.trans (Nat.le_add_right _ _),hv.le⟩
  · exact terminal_within e p bin perm positive first q a siteID edgeID portID binName t prior payload
  · have h := PaidSite.born_charges e position first i v (blocks p.layout bin perm m a) (q a).val
      (incoming (L_C265 e p bin perm positive first q) (.inr ⟨a,.inr (.inr ⟨i,v⟩)⟩))
      (PaidSite.starts e p bin perm positive first q a i v edgeID portID)
    exact ⟨h.1.le.trans (Nat.le_add_right _ _),h.2.le⟩

/-- Every ordering of the canonical emitted cut list has the required physical
length, without any gate assumption concerning the classical cable enumeration. -/
theorem cuts_length_of_perm {oldE : ℕ} (oldID : p.layout.Edge ↪ Fin oldE)
    (sorted : ∀ v, (cuts v).Perm (layerCuts e p bin perm binName positive first q v oldID edgeID portID)) (v : p.layout.Site) :
    (cuts v).length = tieRows (L_C265 e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v) :=
  (sorted v).length_eq.trans (layerCuts_length portID e p bin perm binName positive first q v oldID edgeID)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSiteProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Round Catalog Packing
open scoped Classical

variable {I P : Type} [Fintype I] {D m b k : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {h H ν L : ℝ}
    (path : StagePath b e I h H ν)

omit [NeZero D] [Field K] in
/-- Reindexing does not alter the underlying actual routes or sites. -/
theorem reindexRoutes_heq {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) :
    HEq (reindexRoutes he routes) routes := by cases he; rfl

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionSlices
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site)

variable (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- One record per nonempty old incidence, independent of each represented word's width. -/
theorem cuts_count : (cuts N route v oldID newID portID).length ≤
    Fintype.card (Incident N v)+Fintype.card (Attached N v) := by
  simp only [cuts,List.length_map]
  exact (List.length_filter_le ..).trans_eq (by simp [ordered,Row])

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionIncoming
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (v : N.Site)

variable [Fintype P]

variable {m n np : ℕ} (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Subdivision retains every earlier private table and sweep. Its only static
increase is the serialization and guard cost of the selected whole-word ties. -/
theorem original_program_charges (s : Site) :
    let t := originalProgram N routes v oldID newID portID s
    t.staticNodes ≤ s.staticNodes + 1034 * (Fintype.card (Incident N v) + Fintype.card (Attached N v)) ∧
    t.expandedLoad = s.expandedLoad + s.incoming := by
  dsimp only [originalProgram]
  rw [s.staticNodes_retain, s.expandedLoad_retain]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ (cuts_count N routes v oldID newID portID)) _,rfl⟩

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicNodes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- The bound on the full stored program also bounds its public fields. -/
theorem Site.publicNodes_le_staticNodes (s : Site) : s.publicNodes ≤ s.staticNodes := by
  unfold publicNodes staticNodes Directory.tableNodes
  omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

variable {ns ne np : ℕ} (siteID : (L_C301 e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L_C301 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- A physical sorting and sewing stage propagates the public count even when
the immutable private arrays at retained sites are much larger than the
input public allowance. A new template site has a fixed birth charge. -/
theorem roundSites_public_charged (prior : p.layout.Site → ℕ)
    (hin : ∀ v, (old v).incoming = incoming p.layout v)
    (hold : ∀ v, (old v).publicNodes ≤ prior v)
    (hlen : ∀ v, (cuts v).length = tieRows (L_C301 e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v))
    (v : (L_C301 e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).publicNodes ≤
      nextPrior e p bin perm positive first q prior v := by
  change SiteShape e p S at v
  rcases v with v | v
  · dsimp only [roundSites,nextPrior,Sum.elim_inl]
    rw [Site.publicNodes_retain,hlen]
    exact Nat.add_le_add (hold v) (Nat.mul_le_mul_right _ (by decide : 1034 ≤ 1100))
  · have hs := roundSites_charged e p bin perm positive first q binName position siteID edgeID portID old cuts
      (fun u => (old u).staticNodes) (fun u => (old u).expandedLoad) hin (fun _ => ⟨le_rfl,le_rfl⟩) hlen (.inr v)
    exact (Site.publicNodes_le_staticNodes _).trans hs.1

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedDenseCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Inherited
open scoped Classical

variable {D E : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (slot : N.Edge ↪ Fin E) (v : N.Site)

end Packing.InheritedBank

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Cover Epoch Epoch.Round Packing Packing.Inherited Packing.InheritedBank Shortening
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (j : Fin k) (v : (child j).pack.layout.Site)

variable [Fintype P]

variable (data : ∀ i, RecordData (child i).pack.layout)

variable (e : PaidIdentity K D m) (q : s.Index e)

private theorem within_of_result_load (result : RecordData (s.result e q).pack.layout) {C : ℕ}
    (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (old : ∀ i, RecordsWithin (child i) (data i) ex T)
    (load : ∀ t, localRecords (s.result e q).pack.layout ex result.prior result.payload
      (fun v => productTileName d' ((s.result e q).site v) = t) ≤
      loadMultiplier e * s.resultLocalRecords e q ex (fun i => (data i).prior) (fun i => (data i).payload) t) :
    RecordsWithin (s.result e q) result ex (loadMultiplier e*C*k*T) := by
  let prior := fun i => (data i).prior
  let payload := fun i => (data i).payload
  have cap := cert q ex prior payload (T-1) (fun i t => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact old i t)
  rw [show 1+(T-1) = T by omega] at cap
  have unit : 1 ≤ loadMultiplier e := by unfold loadMultiplier; omega
  intro t
  calc
    _ ≤ loadMultiplier e + loadMultiplier e * s.resultLocalRecords e q ex prior payload t := Nat.add_le_add unit (load t)
    _ = loadMultiplier e * (1+s.resultLocalRecords e q ex prior payload t) := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ loadMultiplier e * (C*k*T) := Nat.mul_le_mul_left _ (cap t)
    _ = _ := by simp only [Nat.mul_assoc]

/-- The prepared dense geometric certificate bounds every tile of the cumulative result. -/
theorem bankRecordData_within (data : ∀ i, RecordData (child i).pack.layout) {C : ℕ}
    (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T) (old : ∀ i, RecordsWithin (child i) (data i) ex T) :
    RecordsWithin (s.result e q) (s.bankRecordData e q data) ex (loadMultiplier e*C*k*T) := by
  apply within_of_result_load s data e q _ cert ex T hT old
  intro t
  exact output_load_le e s.input s.label s.perm s.orient (0,false) q ex
    (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) _

variable {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : Fin k × P ↪ Fin np)
    (binName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)
    (programs : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedDenseReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive InheritedBank Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

set_option maxHeartbeats 2000000 in
/-- The destination cable ordering preserves the cumulative bound on every tile. -/
theorem savedBankData_within (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout) (ex : Bool) {T C : ℕ}
    (hT : 0 < T) (cert : (F.stage i c).RecordFactor e C)
    (old : ∀ j, RecordsWithin (view i.val (c j)) (data j) ex T) :
    RecordsWithin (view (i.val+1) (F.advance i c q)) (F.saveBankData S i c q data) ex (loadMultiplier e*C*k*T) := by
  let result := (F.stage i c).result e q
  let sewn := (F.stage i c).bankRecordData e q data
  have cap := (F.stage i c).bankRecordData_within e q data cert ex T hT old
  let tested (f : Fintype (Fin k × Port k P i.val)) :=
    @RecordsWithin D _ _ _ f _ _ _ result sewn ex (loadMultiplier e*C*k*T)
  have raw := (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := k) (b := i.val+1))
    (instFintypeProd (Fin k) (Port k P i.val)))).mpr cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  have sorted := @Names.localRecords_denseLayout D (S.capacity i c q) (Port k P (i.val+1)) (width bits k (i.val+1))
    result.pack.layout (S.number i c q) portFintype ex sewn.prior sewn.payload
    (fun v => productAddress (depth (i.val+1)) (result.site v) = t)
  exact (congrArg (1+·) sorted).le.trans (raw t)

set_option maxHeartbeats 2000000 in
/-- Per-tile cap for the cumulative bank fields of every attained dense histogram. -/
theorem replayBankRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (fields i) ex T) (q : F.FlatHist n hn flat) :
    RecordsWithin (F.flatPack n hn flat q) (F.replayBankRecords S n hn flat fields q) ex
      ((1+∑ i, loadMultiplier e*C i*k)^n*T) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, replayBankRecords]
    exact old 0
  | succ n ih =>
    let i : Fin b := ⟨n, by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let data (j : Fin k) := F.replayBankRecords S n (by omega) (sub j)
      (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    let factor := 1+∑ i, loadMultiplier e*C i*k
    have child (j : Fin k) : RecordsWithin (view n (c j)) (data j) ex (factor^n*T) :=
      ih (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (fun x => old _) (q.1 j)
    have pos : 0 < factor^n*T := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0 < 1) _) _) hT
    have saved := F.savedBankData_within S i c q.2 data ex pos (cert i c) child
    have stage_le : loadMultiplier e*C i*k ≤ factor :=
      (single_le_sum (f := fun j => loadMultiplier e*C j*k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (Nat.le_add_left _ _)
    intro t
    apply (saved t).trans
    exact (Nat.mul_le_mul_right (factor^n*T) stage_le).trans_eq (by dsimp only [factor]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening InheritedBank CellAddresses
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

set_option maxRecDepth 4096 in
/-- One serialized equality, its guard, and the two packet count prefixes. The
relay has neither private choices nor factor visits in its intrinsic program. -/
theorem relay_charges (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).staticNodes = 1036 ∧
    (relaySite N routes newID portID j).expandedLoad = 0 := ⟨rfl,rfl⟩

/-- The raw physical subdivision charge at an old site equals that of the
original site, counting both endpoint records of a loop. -/
theorem raw_records_original (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) (fun u => u = .inl v) =
      localRecords N ex prior payload (fun u => u = v) := by
  let test : (G).Site → Prop := Sum.elim (fun u => u = v) (fun _ => False)
  have eq : test = fun u => u = .inl v := by
    funext u
    apply propext
    rcases u with u | j
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact ⟨False.elim,fun h => by cases h⟩
  rw [←eq]
  simpa [test] using subdivision_records_eq N routes ex prior payload test

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankCoupledReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [NeZero D] [Field K] in
private theorem carry_related {Q : Type} {widths : Q → ℕ} {d E : ℕ} {fin fin' : Fintype Q}
    (p saved : PlacedPack D Q widths K I d) (edge : p.pack.layout.Edge ↪ Fin E) (h : saved = p.dense edge)
    (old : @Site.Programs D Q fin widths p.pack.layout) (data : RecordData p.pack.layout)
    (R : Site → ℕ → ℕ → Prop) (good : ∀ v, R (old v).program (data.prior v) (data.payload v)) :
    let pr := carryPrivatePrograms p saved edge h (fin' := fin') old
    let fields := transferData h.symm ⟨data.prior,data.payload⟩
    ∀ v, R (pr v).program (fields.prior v) (fields.payload v) := by subst saved; exact good

variable (R : ℕ → Site → ℕ → ℕ → Prop)

/-- A relation between the newly installed program and the fields on that same site
survives the program's actual second dense save. -/
theorem savePrivatePrograms_bankRelation (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout)
    (good : ∀ v, let s := F.stage i c
      let pr := s.privatePrograms e q old (rows.sites i c q) (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number
      let fields := s.bankRecordData e q data
      R (i.val+1) (pr v).program (fields.prior v) (fields.payload v)) :
    let pr := F.savePrivatePrograms store rows number i c q old
    let fields := F.saveBankData store i c q data
    ∀ v, R (i.val+1) (pr v).program (fields.prior v) (fields.payload v) := by
  exact carry_related _ _ _ (store.stored i c q) _ _ _ good

set_option maxHeartbeats 2000000 in
/-- Follow the literal program and numerical record recursions on the original flat
history ordinal. The relation may depend on both scalar fields of each physical site. -/
theorem replayPrivatePrograms_bankRelation
    (step : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
      (data : ∀ j, RecordData (view i.val (c j)).pack.layout),
      (∀ j v, R i.val (old j v).program ((data j).prior v) ((data j).payload v)) →
      ∀ v, let s := F.stage i c
           let pr := s.privatePrograms e q old (rows.sites i c q) (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number
           let fields := s.bankRecordData e q data
           R (i.val+1) (pr v).program (fields.prior v) (fields.payload v))
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (data : ∀ j, RecordData (view 0 (flat j)).pack.layout)
    (initial : Site.Programs (parallelLeaves (fun a => (view 0 a).pack) n (leavesEquiv k _ n flat)).layout)
    (base : ∀ v, let fields := parallelLeafData view n flat data
      R 0 (initial v).program (fields.prior v) (fields.payload v)) (q : F.FlatHist n hn flat) :
    let pr := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) initial q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, R n (pr v).program (fields.prior v) (fields.payload v) := by
  induction n with
  | zero =>
    intro pr fields v
    change R 0 (initial v).program ((data 0).prior v) ((data 0).payload v)
    exact base v
  | succ n ih =>
    let i : Fin b := ⟨n,Nat.lt_of_succ_le hn⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let a (j : Fin k) := leavesEquiv k _ n (sub j)
    let c (j : Fin k) := RowTrace.state F.system n (by omega) (a j) (q.1 j)
    let networks := fun j : Fin k => (parallelLeaves (fun a => (view 0 a).pack) n (a j)).layout
    let src (j : Fin k) (v : (networks j).Site) := (initial ⟨j,v⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq networks j v))
    let subData (j : Fin k) (x : Fin (k^n)) := data (copyIndex k n (j,x))
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n (by omega) (a j) (src j) (q.1 j)
    let fields (j : Fin k) := F.replayBankRecords store n (by omega) (sub j) (subData j) (q.1 j)
    have good (j : Fin k) (v) : R n (old j v).program ((fields j).prior v) ((fields j).payload v) :=
      ih (by omega) (sub j) (subData j) (src j) (fun u => base ⟨j,u⟩) (q.1 j) v
    exact F.savePrivatePrograms_bankRelation store rows number R i c q.2 old fields (step i c q.2 old fields good)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening Epoch.Round InheritedBank
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

/-- Public charge of the new whole-word endpoint rows, in the order used by the installed program. -/
theorem original_publicNodes (v : N.Site) (s : Site) :
    (originalProgram N routes v oldID newID portID s).publicNodes =
      s.publicNodes + 1034 * (cuts N routes v oldID newID portID).length :=
  s.publicNodes_retain ..

/-- Public word fields and guard nodes of the relay's single compressed equality. -/
theorem relay_publicNodes (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).publicNodes = 1035 := by
  simp [Site.publicNodes, relaySite, Site.rows, relayRecord, CellSparse.Packet.fieldList,
    CellSparse.Packet.record, CellSparse.Packet.port, CellSparse.Directory.recordNodes, CellSparse.Record.guardMassBound]

private theorem programs_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ payload v) (nextPayload : (G).Site → ℕ)
    (used : ex = true → ∀ v, nextPayload v ≤
      (subdividePrivatePrograms N routes oldID newID portID old v).program.expandedLoad) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.publicNodes) nextPayload test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test := by
  intro next
  let hist : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let data : (G).Site → ℕ := Sum.elim payload (fun _ => 0)
  let pub := fun v => (next v).program.publicNodes
  apply localRecords_of_singletons G ex hist data pub nextPayload
  intro z
  let M := localRecords G ex hist data (fun u => u = z)
  have exchange := exchange_site_records G ex hist data pub nextPayload z
  change _ + boxCost ex (hist z) (data z) = M + boxCost ex (pub z) (nextPayload z) at exchange
  change _ ≤ 1040 * M
  cases z with
  | inl v =>
    have raw := raw_records_original N routes ex prior payload v
    change M = _ at raw
    have rows := (cuts_count N routes v oldID newID portID).trans
      ((OAI.Computability.BorderVNP.Packing.Inherited.Subdivision.input_rows N ex prior payload v).trans raw.symm.le)
    have cost : pub (.inl v) ≤ prior v + 1034*M :=
      (original_publicNodes N routes oldID newID portID v (old v).program).le.trans
        (Nat.add_le_add (cap v) (Nat.mul_le_mul_left _ rows))
    cases ex with
    | false =>
      change _ + (prior v + 1) = M + (pub (.inl v) + 1) at exchange
      omega
    | true =>
      have size := (original_program_charges N routes v oldID newID portID (old v).program).2
      rw [(old v).size] at size
      have extra : nextPayload (.inl v) ≤ (old v).program.expandedLoad + incoming N v :=
        (used rfl (.inl v)).trans size.le
      have inc : incoming N v ≤ M := (CellAddresses.wireCapacity_le N id v prior payload).trans raw.symm.le
      have paid := work rfl v
      change _ + (prior v + (1 + payload v)) = M + (pub (.inl v) + (1 + nextPayload (.inl v))) at exchange
      omega
  | inr j =>
    have unit : 1 ≤ M := one_le_siteRecords G ex hist data (.inr j)
    have cost : pub (.inr j) = 1035 := relay_publicNodes N routes newID portID j
    cases ex with
    | false =>
      change _ + 1 = M + (pub (.inr j) + 1) at exchange
      omega
    | true =>
      have extra : nextPayload (.inr j) ≤ 0 := (used rfl (.inr j)).trans (relay_charges N routes newID portID j).2.le
      change _ + 1 = M + (pub (.inr j) + (1 + nextPayload (.inr j))) at exchange
      omega

/-- Both record modes on the actual subdivision charge the old descriptors. Expanded
records additionally charge the staged incidence suffix and the old private visits. -/
theorem bankPrograms_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.publicNodes ≤ prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ payload v) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.publicNodes) (fun v => (next v).program.expandedLoad) test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test :=
  programs_load_le N routes oldID newID portID old prior payload cap ex work _ (fun _ _ => le_rfl) test

end Packing.Inherited.Subdivision

namespace Epoch.Round.InitialSites

open Cover Crossing Shortening Packing.Inherited Packing.Inherited.Subdivision
open scoped Classical

variable {D d m n np : ℕ} {P I : Type} [Fintype P] [Fintype I] {R : Type*} [CommSemiring R]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {p : PlacedPack D P bits R I d} (s : InitialSites p L hδ)
    (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Both local record modes count the actual installed public words. Expanded mode also
accounts for the forced old incidence suffix at each retained site. -/
theorem installedBankPrograms_within (old : Site.Programs s.pack.layout) (data : RecordData s.pack.layout)
    (cap : ∀ v, (old v).program.publicNodes ≤ data.prior v) (ex : Bool)
    (work : ex = true → ∀ v, (old v).program.expandedLoad ≤ data.payload v) (M : ℕ)
    (hm : ∀ t, localRecords s.pack.layout ex data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (publicProgramData (s.installedPublicPrograms oldID newID portID old)) ex
      (1040*((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M))) := by
  rcases s with ⟨input,r,rfl⟩
  intro tile
  have region := bankPrograms_load_le input.layout (r.routes δ) oldID newID portID old data.prior data.payload cap ex work
    (fun v => productAddress d (r.physical δ v) = tile)
  have raw := (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex M hm tile
  change 1 + localRecords (input.layout.subdivide (r.routes δ)) ex _ _ _ ≤ _ at raw ⊢
  have scale (k : ℕ) : 1040 + 1040*k = 1040*(1+k) := by omega
  exact (Nat.add_le_add (by decide : 1 ≤ 1040) region).trans
    ((scale _).le.trans (Nat.mul_le_mul_left 1040 raw))

end Epoch.Round.InitialSites

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicSubdivisionEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision PhysicalEpochs Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem subdivision_within {D d a m n np : ℕ} {P I K : Type} [fin : Fintype P] (outFin : Fintype P) [Fintype I] [Field K]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {leaf : PlacedPack D P bits K I d} (s : InitialSites leaf L hδ)
    {input : Pack D P bits K} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : @Site.Programs D P fin bits input.layout) (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)
    (ex : Bool) (B : ℕ) (hc : @SiteCap D K P I fin _ bits a L input route (@publicProgramData D P fin bits _ old) ex B) :
    let prior := @samePrivatePrograms D P fin bits _ _ (congrArg Pack.layout hp.symm) old
    let next := @subdividePrivatePrograms D m n np P outFin bits s.pack.layout (s.routes.routes δ) oldID newID portID
      (changePrivateInstance s.pack.layout (fin := fin) (fin' := outFin) prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ (congrArg (fun q => q.pack.layout) s.realizes.symm) next
    @RecordsWithin D d P I outFin _ bits K leaf (@publicProgramData D P outFin bits _ actual) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*B) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  rcases s with ⟨input,r,rfl⟩
  let init : InitialSites (r.initialPlacedPack hδ) L hδ := ⟨input,r,rfl⟩
  have pos := hc 1
  have shift : 1+(B-1) = B := by omega
  have bound := init.installedBankPrograms_within oldID newID portID old (publicProgramData old)
    (fun _ => le_rfl) ex (fun _ _ => le_rfl) (B-1) (fun t => Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hc t))
  rw [shift,←Nat.mul_assoc] at bound
  exact bound

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1400000 in
/-- Record cap in either mode of the native subdivision on this child, using its own physical cable
numbering, its routed insertion sites, and the saved layout of the epoch's actual leaf. -/
theorem installedPrivatePrograms_bank_within (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (publicProgramData (old i)) ex B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (publicProgramData (E.installedPrivatePrograms rows c old i)) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) := by
  let run := E.run c
  let s := run.initialSites i
  let raw := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  let new := raw.siteRoutes s.routes S.radius
  have hd := (S.start_level (offset S start t)).trans (levels S deep ht).2.2
  have hr := (run.originalRoutes i).trans (reindexRoutes_heq (levels S deep ht).2.2.symm (c i).val.route)
  exact subdivision_within (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) s (c i).val.route hd (run.originalPack i) hr (old i)
    raw.edge new.edge (rows.ports 0) ex B (cap i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening CellSparse
open scoped Classical

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round CellSparse
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

namespace Stage

/-- Every selected private program's public fields fit its own computed prior allowance. -/
theorem privatePrograms_public_le (hold : ∀ j v, (old j v).program.publicNodes ≤ (data j).prior v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.publicNodes ≤ (s.bankRecordData e q data).prior v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_public_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (data u.1).prior u.2) (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm)
    (fun u => hold u.1 u.2) (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts
      oldID (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h

/-- Expanded work and visits fit the separate payload allowance. No private factor
body is added to the public allowance in this estimate. -/
theorem privatePrograms_expanded_le (hold : ∀ j v, (old j v).program.expandedLoad ≤ (data j).payload v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.expandedLoad ≤ (s.bankRecordData e q data).payload v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (previous u).staticNodes) (fun u => (data u.1).payload u.2)
    (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm) (fun u => ⟨le_rfl,hold u.1 u.2⟩)
    (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts oldID
      (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h.2

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Actual retained and freshly installed public words are dominated pointwise by the
public-only prior field on the original selected normalized histogram. -/
theorem replayPrivatePrograms_public_le (n : ℕ) (hn : n ≤ rounds) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.publicNodes ≤ (data i).prior v) (q : F.FlatHist n hn flat) :
    let start := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) start q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, (current v).program.publicNodes ≤ fields.prior v := by
  let R := fun (_ : ℕ) (s : Site) (p _ : ℕ) => s.publicNodes ≤ p
  exact F.replayPrivatePrograms_bankRelation store rows number R
    (fun i c q old fields h => (F.stage i c).privatePrograms_public_le e q old fields (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn flat data _
    (nested_bankRelation (view := view) (R 0) n flat data pr base) q

/-- The separate expanded field bounds the very same selected private programs. -/
theorem replayPrivatePrograms_expanded_le (n : ℕ) (hn : n ≤ rounds) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.expandedLoad ≤ (data i).payload v) (q : F.FlatHist n hn flat) :
    let start := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) start q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, (current v).program.expandedLoad ≤ fields.payload v := by
  let R := fun (_ : ℕ) (s : Site) (_ p : ℕ) => s.expandedLoad ≤ p
  exact F.replayPrivatePrograms_bankRelation store rows number R
    (fun i c q old fields h => (F.stage i c).privatePrograms_expanded_le e q old fields (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn flat data _
    (nested_bankRelation (view := view) (R 0) n flat data pr base) q

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankProgramCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening
open scoped Classical

/-- Public words and separately charged expanded work fit the corresponding record fields
on every tested region, in either mode. -/
theorem bankRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (ex : Bool)
    (hold : ∀ v, (pr v).program.publicNodes ≤ data.prior v ∧ (pr v).program.expandedLoad ≤ data.payload v)
    (test : N.Site → Prop) :
    localRecords N ex pr.bankFields.prior pr.bankFields.payload test ≤ localRecords N ex data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · have hv := hold v
    cases ex <;> simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,
      Site.Programs.bankFields,Subdivision.publicProgramData] <;> omega
  · simp [h]

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k rounds : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- The same flattened private program satisfies the descriptor and expanded budgets
on its genuine final route, from its public fields and its separate expanded load. -/
theorem flatPrivatePrograms_bankRecords {dst : ℕ} {L W X : ℝ} {H : ℕ} (C : Fin rounds → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (flat : Fin (k^rounds) → A 0) (data : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.publicNodes ≤ (data i).prior v ∧ (pr i v).program.expandedLoad ≤ (data i).payload v)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (data i) ex T) (q : F.Hist flat)
    (out : SiteOutput (F.terminal flat q) dst L W X H) (tile) :
    let N := (flattenPack rounds (F.terminal flat q).pack).layout
    let current := F.flatPrivatePrograms store rows number flat pr q
    1+localRecords N ex current.bankFields.prior current.bankFields.payload
      (fun v => reduceMove dst (out.routes.flatten.origin v) = tile) ≤ (1+H)*(1+∑ i, loadMultiplier e*C i*k)^rounds*T := by
  let current := F.flatPrivatePrograms store rows number flat pr q
  let p := F.terminal flat q
  let N := (flattenPack rounds p.pack).layout
  let fields := F.replayBankRecords store rounds le_rfl flat data q
  let test (v : N.Site) := reduceMove dst (out.routes.flatten.origin v) = tile
  have fit : ∀ v, (current v).program.publicNodes ≤ fields.prior v :=
    F.replayPrivatePrograms_public_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).1) q
  have expanded : ∀ v, (current v).program.expandedLoad ≤ fields.payload v :=
    F.replayPrivatePrograms_expanded_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).2) q
  let flatFields : RecordData N := ⟨fields.prior,fields.payload⟩
  have pub := bankRecords_le N current flatFields ex (fun v => ⟨fit v,expanded v⟩) test
  have history := F.replayBankRecords_bound store C cert ex T hT rounds le_rfl flat data old q
  have rounded := flat_output_record_bound p out fields ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hT) history tile
  exact (Nat.add_le_add_left pub 1).trans (rounded.trans_eq (by ring))

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankWeightedHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Epoch.Round

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2300000
set_option maxRecDepth 3000

universe u

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : SiteSchedule e} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (weight : Site → ℕ) (F : ℕ) (ex : Bool)

local notation3 (prettyPrint := false) "Fields" => fun {Q : Type} [Fintype Q] {bw : Q → ℕ} {N : Network D Q bw} (pr : Site.Programs N) =>
  pr.weightedFields weight

private theorem step_capacity (cert : M.StepCapacity rows number weight F ex) {n : ℕ} (hn : n<T)
    (c : Fin (fan S) → Admissible good n) (old : ∀ j, Site.Programs (c j).val.pack.layout) (B : ℕ)
    (hchild : ∀ j, SiteCap (c j).val.route (Fields (old j)) ex B) (q : (M.epoch n c).Index) :
    SiteCap ((M.epoch n c).term q).val.route (Fields (M.stepPrivatePrograms rows number hn c old q)) ex (F*B) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z = y) (f : family y)
      (h : ∀ j : y.Index, SiteCap (y.term j).val.route (Fields (f j)) ex (F*B)) :
      ∀ j : z.Index, SiteCap (z.term j).val.route (Fields ((Eq.mpr (congrArg family he) f) j)) ex (F*B) := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number) (cert n hn c old B hchild) q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- The routed tile cap follows the same outer histogram ordinals as the actual
site programs, with one factor per completed epoch. -/
theorem historyPrivatePrograms_weightedCap (cert : M.StepCapacity rows number weight F ex) (B : ℕ)
    (hbase : SiteCap bottom.val.route (Fields base) ex B) (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index) :
    SiteCap ((packHistory bottom M.epoch n).term q).val.route
      (Fields (M.historyPrivatePrograms rows number bottom base n hn q)) ex (F^n*B) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact hbase
  | succ n ih =>
    let child := fun j => (packHistory bottom M.epoch n).term (q.1 j)
    let pr := fun j => M.historyPrivatePrograms rows number bottom base n (Nat.le_of_succ_le hn) (q.1 j)
    rw [pow_succ',Nat.mul_assoc]
    exact M.step_capacity rows number weight F ex cert (Nat.lt_of_succ_le hn) child pr (F^n*B)
      (fun j => ih (Nat.le_of_succ_le hn) (q.1 j)) q.2

/-- Flattening the terminal ports preserves the storage cost on the exact returned site programs. -/
theorem terminalPrivatePrograms_weightedCap (cert : M.StepCapacity rows number weight F ex) (B : ℕ)
    (hbase : SiteCap bottom.val.route (Fields base) ex B) (q : (packHistory bottom M.epoch T).Index) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let pr := M.terminalPrivatePrograms rows number bottom base q
    SiteCap state.route.flatten (Fields pr) ex (F^T*B) := by
  intro state pr tile
  let fields := Fields (M.historyPrivatePrograms rows number bottom base T le_rfl q)
  have flat := SiteRoutes.flatten_records (k := fan S) (b := T) state.pack ex fields.prior fields.payload
    (fun v => reduceMove (depth S start T) (state.route.origin v) = tile)
  exact (congrArg (1+·) flat).le.trans (M.historyPrivatePrograms_weightedCap rows number weight F ex bottom base cert B hbase T le_rfl q tile)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

namespace EnrichedOuter

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- The actual enriched terminal programs are bounded from their original child programs
in descriptor mode, including subdivision, both cable orders, and the final route. -/
theorem privatePrograms_bankCap (ex : Bool) (B : ℕ) (hchild : ∀ j, SiteCap (c j).val.route (old j).bankFields ex B)
    (q : E.F.Hist (E.run c).flat) :
    SiteCap (E.term c q).val.route (E.privatePrograms rows c old number q).bankFields ex (S.publicProgramFactor*B) := by
  let run := E.run c
  let leaf := E.installedPrivatePrograms rows c old
  let data := fun i => (leaf i).bankFields
  let init := 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B
  have hfan : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0 < 1) _).trans_le (hchild ⟨0,hfan⟩ 1)
  have start := E.installedPrivatePrograms_bank_within rows c old ex B hchild
  have raw := E.F.flatPrivatePrograms_bankRecords E.saveNames rows number (fun i => (S.source.pattern i).record)
    E.records ex init (by dsimp [init]; positivity) run.flat data leaf (fun _ _ => ⟨le_rfl,le_rfl⟩) start q (run.output.out q)
  let pr := E.privatePrograms rows c old number q
  let fields : RecordData (E.term c q).val.pack.layout := pr.bankFields
  let tested (f : Fintype (Port (fan S) P (t+1))) := @SiteCap D K _ _ f _ _ _ _ (E.term c q).val.pack
    (E.term c q).val.route fields ex (S.publicProgramFactor*B)
  apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := fan S) (b := t+1))
    (instFintypeProd (Fin (fan S)) (Port (fan S) P t)))).mpr
  apply (OAI.Computability.BorderVNP.Packing.PhysicalEpochs.cap_reindex (run.output.out q).routes.flatten (levels S deep ht).2.1 _ ex _).mpr
  intro tile
  exact (raw tile).trans_eq (by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor; dsimp only [init]; ring)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

private theorem stepCapacity (ex : Bool) : M.StepCapacity rows number Site.publicNodes S.publicProgramFactor ex :=
  fun n hn c old B cap => (M n hn).privatePrograms_bankCap (rows n hn) number c old ex B cap

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Both budgets survive the genuine final flattening from nested copy ports to
their row-major flat numbers, for the returned physical programs. -/
theorem terminalPrivatePrograms_bankCap (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields ex B)
    (q : (packHistory bottom M.epoch T).Index) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let pr := M.terminalPrivatePrograms rows number bottom base q
    SiteCap state.route.flatten pr.bankFields ex (S.publicProgramFactor^T*B) :=
  M.terminalPrivatePrograms_weightedCap rows number Site.publicNodes S.publicProgramFactor ex bottom base
    (M.stepCapacity rows number ex) B hbase q

end Machine
end EnrichedOuter
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Machine.terminalPrivatePrograms_bankCap := @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Machine.terminalPrivatePrograms_bankCap
