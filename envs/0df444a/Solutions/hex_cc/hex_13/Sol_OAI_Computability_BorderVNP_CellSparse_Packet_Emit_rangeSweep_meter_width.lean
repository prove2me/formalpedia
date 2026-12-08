-- Prove2me | solution 1 for OAI.Computability.BorderVNP.CellSparse.Packet.Emit.rangeSweep_meter_width
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T19:56:18.778857+00:00
-- url     : https://prove2.me/submissions/85b06190-8758-4fc0-9bba-01888d190874

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Theorems.hex_8a.hex_47.Thm_OAI_Computability_BorderVNP_CellSparse_Packet_Emit_Local_sweepPrinter_meter_static_width
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
-- Reduced names in polynomial degree certificates.
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming add → dc0
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming c → dc1
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming comp → dc2
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming mul → dc3
open OAI.Computability.BorderVNP.StackProcedure.DegreeCertificate renaming x → dc5
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming boolCode → dc6
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming bound → dc7
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming comp → dc11
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming constant → dc12
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming duplicate → dc13
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming first → dc14
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming identity → dc16
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming left → dc19
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming pair → dc27
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming parallel → dc28
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming second → dc30
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure renaming swap → dc33
open OAI.ExactQuantumFactoring.BitStackProgram renaming emptyCode → dc37
open OAI.ExactQuantumFactoring.BitStackProgram renaming prodCode → dc41
open OAI.ExactQuantumFactoring.BitStackProgram renaming unaryCode → dc43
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
-- OAI.Computability.BorderVNP.CellTypedRecordSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

/-- The raw scalar count of a profile header includes two list counts and eight
fields per route. -/
theorem record_profile_length (c : ℕ) (p : Port) (w : ℕ) (hs : List ℕ) (rs : List Route) :
    (record (.profile c p w hs rs)).length = 8 + hs.length + 8*rs.length := by
  have hr : (rs.flatMap route).length = 8*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [route,port] at ih ⊢; omega
  simp [record,port,vector,fieldList,hr]; omega

private theorem route_length_le (r : Route) {U : ℕ}
    (hr : r.term ≤ U ∧ r.lanes ≤ U ∧ Profile.PortBound U r.original ∧ Profile.PortBound U r.compact) :
    (Typed.route r).length ≤ 24*(U.size+1) := by
  have ht := Nat.size_le_size hr.1
  have hl := Nat.size_le_size hr.2.1
  have ho := port_length_le r.original hr.2.2.1
  have hc := port_length_le r.compact hr.2.2.2
  simp only [Typed.route,Typed.routeFields,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

/-- One record in the CQF procedure encoding has length linear in its actual
number of transported scalars and the maximum binary field width. -/
theorem typed_record_length (r : Record) {U : ℕ} (hu : RecordFields r U) :
    (Typed.record r).length ≤ 64*(record r).length*(U.size+1) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*6*(U.size+1); omega
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp; have := port_length_le q hq
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*9*(U.size+1); omega
  | box i b c s =>
    obtain ⟨_,hi,hb,hc,hs⟩ := hu
    have := Nat.size_le_size hi; have := Nat.size_le_size hb; have := Nat.size_le_size hc; have := Nat.size_le_size hs
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*5*(U.size+1); omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,_,_,hp,hr⟩,hh⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hw; have := port_length_le p hp
    have hx := list_length_le Nat.bits hist U.size (fun x h => by simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hh x h))
    have hz := list_length_le Typed.route rs (24*(U.size+1)) (fun r h => route_length_le r (hr r h))
    rw [record_profile_length]
    simp only [Typed.record,Typed.recordFields,Typed.naturals,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    nlinarith only [hx,hz,Nat.size_le_size hc,Nat.size_le_size hw,port_length_le p hp,
      Nat.zero_le (hist.length*U.size),Nat.zero_le (rs.length*U.size),Nat.zero_le U.size,Nat.zero_le hist.length,Nat.zero_le rs.length]

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketInputSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open CellMacro.Generator RationalHitting.StackLanguage

private theorem flatMap_le {α β : Type} (xs : List α) (f : α → List β) (w : α → ℕ) (C : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ C*w x) : (xs.flatMap f).length ≤ C*(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

private theorem record_length_le (r : Record) : (record r).length ≤ r.guardMassBound := by
  cases r with
  | zero c l p | equal c l p q | box id b c stride => simp [record,port,Record.guardMassBound]
  | profile c p w hist rs =>
    have hr := flatMap_le rs route (fun _ => 1) 8 (fun _ _ => le_rfl)
    simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at hr
    simp only [record,Record.guardMassBound,port,vector,fieldList,List.length_cons,List.length_append,List.length_nil]
    nlinarith [Nat.zero_le (w*hist.length),Nat.zero_le (w*rs.length)]

private theorem boxes_words_le (bs : List (List Factor)) :
    (bs.flatMap (fieldList factor)).length ≤
      bs.length + 5*(bs.map fun fs => (fs.map Factor.staticMass).sum).sum := by
  induction bs with
  | nil => simp
  | cons fs bs ih =>
    have h := flatMap_le fs factor Factor.staticMass 5 (fun f _ => factor_length_le f)
    simp only [List.flatMap_cons,List.length_append,fieldList,List.length_cons,List.map_cons,List.sum_cons] at ⊢
    omega

private theorem reports_words (reports : List (List ℕ)) :
    (reports.flatMap vector).length = reports.length + (reports.map List.length).sum := by
  induction reports with
  | nil => rfl
  | cons bs r ih => simp [vector,ih]; omega

/-- Number of transported scalar fields; all emitted private factors and public rows
are charged directly to the input that contains them. -/
theorem words_length_le (D : Directory) (p : ℕ) : (words D p).length ≤
    5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 := by
  have hb := boxes_words_le D.boxes
  have hr := flatMap_le D.records record Record.guardMassBound 1 (fun r _ => by simpa using record_length_le r)
  simp only [Nat.one_mul] at hr
  simp only [words,fieldList,List.length_append,List.length_cons,List.length_nil,
    storedMass,Directory.recordMass,Directory.reportWidth,reports_words]
  omega

/-- Bounding all stored one-copy factors and the public rows bounds the number
of transported scalars quadratically in the local load scale. -/
theorem words_length_from_static (D : Directory) (p : ℕ) {A M : ℕ}
    (hstatic : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) :
    (words D p).length ≤ (8*A+4)*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have hr := hstatic.records
  have hd := hstatic.digits
  have hl := hstatic.reports.trans (Nat.mul_le_mul_left A hX2)
  have hw : 5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 ≤
      (8*A+4)*X^2 := by
    change storedMass D ≤ A*X^2 at hstore
    change D.recordMass ≤ A*X^2 at hr
    change D.reportWidth ≤ A*X^2 at hd
    nlinarith only [hstore,hr,hd,hl,hX2,hX]
  exact (words_length_le D p).trans hw

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLocalFactorLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

private theorem naturals_width (xs : List ℕ) {U : ℕ} (h : ∀ x ∈ xs, x ≤ U) :
    (Typed.naturals xs).length ≤ xs.length*(2*U.size+2)+1 :=
  OAI.Computability.BorderVNP.CellSparse.Packet.list_length_le Nat.bits xs U.size fun x hx => by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (h x hx)

private theorem booleans_width (xs : List Bool) :
    (Typed.booleans xs).length ≤ xs.length*4+1 :=
  OAI.Computability.BorderVNP.CellSparse.Packet.list_length_le Procedure.boolCode xs 1 (fun _ _ => le_rfl)

/-- The typed encoding of a factor scales with its transported scalar count,
including every stored gadget ID. -/
theorem typed_factor_length (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 32*(factor f).length*(U.size+1) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨_,hw⟩,_⟩ := hf
    have w := naturals_width ws hw
    have r := booleans_width rs
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil,List.length_map]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | gadget ws rs =>
    obtain ⟨⟨_,hw⟩,hr⟩ := hf
    have w := naturals_width ws hw
    have r := naturals_width rs hr
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      factor,vector,List.length_append,List.length_nil]
    nlinarith only [w,r,Nat.zero_le (ws.length*U.size),Nat.zero_le (rs.length*U.size),
      Nat.zero_le ws.length,Nat.zero_le rs.length,Nat.zero_le U.size]
  | unary i p =>
    obtain ⟨⟨_,hi,hp⟩,_⟩ := hf
    have h := Nat.size_le_size hi
    have hp' := OAI.Computability.BorderVNP.CellSparse.Packet.port_length_le p hp
    simp only [Typed.factor,Typed.factorFields,sumCode,List.length_cons,prodCode,pairBits_length,
      Nat.size_eq_bits_len]
    change _ ≤ 32*5*(U.size+1)
    omega

/-- The same typed factor size charged to its one-copy table mass. -/
theorem typed_factor_length_of_mass (f : Factor) {U : ℕ} (hf : FactorFields f U) :
    (Typed.factor f).length ≤ 160*f.staticMass*(U.size+1) := by
  exact (typed_factor_length f hf).trans (by
    calc 32*(factor f).length*(U.size+1) ≤ 32*(5*f.staticMass)*(U.size+1) :=
           Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (OAI.Computability.BorderVNP.CellSparse.Packet.factor_length_le f))
         _ = _ := by ring)

namespace Emit.Local

end Emit.Local
end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTypedDirectorySize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

private theorem list_charge {α : Type} (raw : α → List ℕ) (enc : α → List Bool) (xs : List α)
    {C W : ℕ} (hW : 0 < W) (hr : ∀ x ∈ xs, 0 < (raw x).length)
    (he : ∀ x ∈ xs, (enc x).length ≤ C*(raw x).length*W) :
    (listCode enc xs).length ≤ (2*C+2)*(fieldList raw xs).length*W := by
  induction xs with
  | nil =>
    change 1 ≤ (2*C+2)*1*W
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | cons x xs ih =>
    have hx := he x List.mem_cons_self
    have hpos := hr x List.mem_cons_self
    have htail := ih (fun z hz => hr z (.tail _ hz)) (fun z hz => he z (.tail _ hz))
    have hlen : (fieldList raw (x::xs)).length = (raw x).length + (fieldList raw xs).length := by
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,Nat.add_assoc]
    rw [listCode_length_cons,hlen,Nat.mul_add,Nat.add_mul]
    apply Nat.add_le_add _ htail
    calc 2*(enc x).length+2 ≤ 2*(C*(raw x).length*W)+2*((raw x).length*W) := by
           have h := Nat.mul_pos hpos hW
           omega
         _ = _ := by ring

private theorem typed_vector (bs : List ℕ) {U : ℕ} (h : ∀ i ∈ bs, i ≤ U) :
    (Typed.naturals bs).length ≤ 4*(vector bs).length*(U.size+1) := by
  have hh := list_charge (fun i : ℕ => [i]) Nat.bits bs (C := 1) (W := U.size+1)
    (by omega) (fun _ _ => by simp)
    (fun i hi => by simp only [List.length_singleton,Nat.size_eq_bits_len,Nat.one_mul]; have := Nat.size_le_size (h i hi); omega)
  have hv : fieldList (fun i : ℕ => [i]) bs = vector bs := by simp [fieldList,vector]
  simpa only [hv] using hh

/-- The complete typed CQF directory has length linear in its scalar count and largest
field width. Every stored factor is charged, including factors in unreferenced boxes. -/
theorem typed_directory_length (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    (Typed.directory D).length ≤ 300*(words D p).length*(U.size+1) := by
  let W := U.size+1
  have hW : 0 < W := by dsimp [W]; omega
  have hf (f : Factor) : 0 < (factor f).length := by cases f <;> simp [factor,port,vector]
  have hr (r : Record) : 0 < (record r).length := by cases r <;> simp [record,port,vector,fieldList]
  have hbox (fs : List Factor) (hm : fs ∈ D.boxes) :
      (listCode Typed.factor fs).length ≤ 66*(fieldList factor fs).length*W :=
    list_charge factor Typed.factor fs (C := 32) hW (fun f _ => hf f)
      (fun f hf' => typed_factor_length f ((h.boxes fs hm).2 f hf'))
  have hb := list_charge (fieldList factor) (listCode Typed.factor) D.boxes (C := 66) hW
    (fun fs _ => by simp [fieldList]) hbox
  have hrec := list_charge record Typed.record D.records (C := 64) hW (fun r _ => hr r)
    (fun r hm => typed_record_length r (h.records r hm))
  have hrep := list_charge vector Typed.naturals D.reportedCounts (C := 4) hW
    (fun bs _ => by simp [vector]) (fun bs hm => typed_vector bs ((h.reports bs hm).2))
  simp only [Typed.directory,prodCode,pairBits_length,words,List.length_append,List.length_singleton]
  change _ ≤ 300*(1+_+_+_)*W
  rw [show 300*(1+(fieldList (fieldList factor) D.boxes).length+(fieldList record D.records).length+
      (fieldList vector D.reportedCounts).length)*W =
      300*W+300*((fieldList (fieldList factor) D.boxes).length*W)+300*((fieldList record D.records).length*W)+
      300*((fieldList vector D.reportedCounts).length*W) by ring]
  rw [Nat.mul_assoc] at hb hrec hrep
  omega

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTypedBlockSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Field widths of resolved references are inherited from the original public records
and the actual referenced private tables. A missing private table has no factors. -/
theorem resolved_fields (D : Directory) {p U : ℕ} (h : RawFields D p U) (b : BoxBlock)
    (hb : b ∈ D.blocks) : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧
      ∀ f ∈ b.factors, FactorFields f U := by
  obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => contradiction
  | box id base c stride =>
    change some (⟨base,c,stride,D.boxes.getD id []⟩ : BoxBlock) = some b at he
    obtain rfl := Option.some.inj he
    obtain ⟨_,_,hbase,hc,hs⟩ := h.records (.box id base c stride) hr
    refine ⟨hbase,hc,hs,?_⟩
    intro f hf
    by_cases hi : id < D.boxes.length
    · exact (h.boxes D.boxes[id] (List.getElem_mem hi)).2 f
        (by simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using hf)
    · simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none,List.not_mem_nil] at hf

private theorem factor_list_length (fs : List Factor) {U : ℕ}
    (h : ∀ f ∈ fs, FactorFields f U) :
    (listCode Typed.factor fs).length ≤ 2*(fs.length+factorMass fs)*(U.size+1)+1 := by
  induction fs with
  | nil => simp [listCode,factorMass]
  | cons f fs ih =>
    have hx := typed_factor_length_of_mass f (h f List.mem_cons_self)
    have hi := ih (fun x hx => h x (.tail _ hx))
    simp only [factorMass,List.map_cons,List.sum_cons,List.length_cons,listCode_length_cons] at hi ⊢
    nlinarith only [hx,hi,Nat.zero_le (f.staticMass*(U.size+1)),Nat.zero_le U.size]

private theorem block_entry_length (b : BoxBlock) {U : ℕ}
    (h : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧ ∀ f ∈ b.factors, FactorFields f U) :
    2*(blockCode b).length+2 ≤
      8*(4+b.factors.length+factorMass b.factors)*(U.size+1) := by
  have hl := factor_list_length b.factors h.2.2.2
  have hb := Nat.size_le_size h.1
  have hc := Nat.size_le_size h.2.1
  have hs := Nat.size_le_size h.2.2.1
  simp only [blockCode,prodCode,pairBits_length,Nat.size_eq_bits_len]
  nlinarith only [hl,hb,hc,hs,Nat.zero_le (b.factors.length*(U.size+1)),
    Nat.zero_le (factorMass b.factors*(U.size+1)),Nat.zero_le U.size]

/-- Resolving repeated private references increases stored data only according to the
actual one-copy sweep mass and the widths of the original scalar fields. -/
theorem resolved_length_le (D : Directory) {p U : ℕ} (h : RawFields D p U) :
    (listCode blockCode D.blocks).length ≤ 8*D.boxMass*(U.size+1) := by
  have gen (bs : List BoxBlock) (hh : ∀ b ∈ bs, b ∈ D.blocks) :
      (listCode blockCode bs).length ≤
        8*((bs.map fun b => 4+b.factors.length+factorMass b.factors).sum+1)*(U.size+1) := by
    induction bs with
    | nil => simp [listCode]; omega
    | cons b bs ih =>
      have hi := ih (fun z hz => hh z (.tail _ hz))
      have hx := block_entry_length b (resolved_fields D h b (hh b List.mem_cons_self))
      simp only [listCode_length_cons,List.map_cons,List.sum_cons]
      nlinarith only [hi,hx]
  exact gen D.blocks (fun _ hx => hx)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxSpanWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The raw numerical maximum enters the block-span estimate only through its binary width. -/
theorem blockSpan_static_width (D : Directory) (p : ℕ) {A M U : ℕ} (hs : D.StaticBounds A M)
    (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U) :
    blockSpan D ≤ (300*(8*A+4)+8*A)*(M+1)^2*(U.size+1) := by
  have hw := words_length_from_static D p hs hstore
  have hd := (typed_directory_length D p h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 300 hw))
  have hm : M+1 ≤ (M+1)^2 := Nat.le_self_pow (by decide) _
  have hb := (resolved_length_le D h).trans
    (Nat.mul_le_mul_right (U.size+1) (Nat.mul_le_mul_left 8 (hs.boxes.trans (Nat.mul_le_mul_left A hm))))
  exact (Nat.add_le_add hd hb).trans_eq (by ring)

/-- An actual degree-`d` clock on box span gives degree `2*d` in local load and
degree `j*d` in any global width scale controlling the scalar fields. -/
theorem meter_width_of_blockSpan {β : Type} {eb : β → List Bool} {f : Directory → β}
    {d : ℕ} {prog : Procedure Typed.directory eb f} (hp : Procedure.Measured blockSpan d prog id)
    (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      prog.meter D ≤ C*(M+1)^(2*d)*L^(j*d) := by
  obtain ⟨K,hK⟩ := hp
  let H := (300*(8*A+4)+8*A)*B
  refine ⟨(K+1)*(H+1)^d,by positivity,?_⟩
  intro D p M U L hL hs hstore h hu
  have hb := (blockSpan_static_width D p hs hstore h).trans (Nat.mul_le_mul_left _ hu)
  let S := (M+1)^2*L^j
  have hS : 0 < S := by dsimp [S]; positivity
  have hspan : blockSpan D+1 ≤ (H+1)*S := by
    have : (300*(8*A+4)+8*A)*(M+1)^2*(B*L^j) = H*S := by dsimp [H,S]; ring
    rw [this] at hb
    rw [Nat.add_mul,Nat.one_mul]; omega
  calc prog.meter D ≤ K*(blockSpan D+1)^d := hK D
       _ ≤ (K+1)*((H+1)*S)^d := Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_left hspan d)
       _ = _ := by simp only [S,Nat.mul_pow,← pow_mul,Nat.mul_assoc]

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSignedRangeSweepCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

private theorem prepared_sweep_width {ps : Directory → Local.Params} (mode : Local.Pass)
    (hp : Procedure Typed.directory Local.paramsCode ps)
    (measured : Procedure.Measured blockSpan 30 (hp.pair (Procedure.identity Typed.directory)) id)
    (hw : ∀ (D : Directory) {p U : ℕ}, RawFields D p U → Local.ParamsWidth (ps D) (U.size+1))
    (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (Local.sweepStmt mode (Procedure.identity Typed.directory) hp).meter D ≤ C*(M+1)^62*L^k := by
  obtain ⟨P,hP,prep⟩ := meter_width_of_blockSpan measured A B j
  obtain ⟨S,k,hS,hk,sweep⟩ := Local.sweepPrinter_meter_static_width mode A T B j
  refine ⟨6*(P+S),max (j*30) k,by positivity,lt_max_of_lt_right hk,?_⟩
  intro D p M U L hL hs hstore hraw hu ht
  have hp' := prep D p M U L hL hs hstore hraw hu
  have hd := hw D hraw
  have hw' : Local.ParamsWidth (ps D) (B*L^j) :=
    ⟨hd.1.trans hu,hd.2.1.trans hu,hd.2.2.trans hu⟩
  have hs' := sweep (ps D) D p M U L hL hs hstore hraw hu hw' ht
  let t := (M+1)^62*L^(max (j*30) k)
  have h₁ : (hp.pair (Procedure.identity Typed.directory)).meter D ≤ P*t := by
    calc _ ≤ P*(M+1)^(2*30)*L^(j*30) := hp'
      _ ≤ P*(M+1)^62*L^(max (j*30) k) := Nat.mul_le_mul
        (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by omega) (by decide)))
        (Nat.pow_le_pow_right hL (le_max_left ..))
      _ = P*t := Nat.mul_assoc ..
  have h₂ : (Local.sweepPrinter mode).meter (ps D,D) ≤ S*t := by
    calc _ ≤ S*(M+1)^62*L^k := hs'
      _ ≤ S*(M+1)^62*L^(max (j*30) k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_right ..))
      _ = S*t := Nat.mul_assoc ..
  have hcomp := Procedure.meter_comp (Local.sweepPrinter mode) (hp.pair (Procedure.identity Typed.directory)) D
  change (Local.sweepStmt mode (Procedure.identity Typed.directory) hp).meter D ≤
    6*((hp.pair (Procedure.identity Typed.directory)).meter D+(Local.sweepPrinter mode).meter (ps D,D)) at hcomp
  exact hcomp.trans (by
    calc 6*((hp.pair (Procedure.identity Typed.directory)).meter D+(Local.sweepPrinter mode).meter (ps D,D))
        ≤ 6*(P*t+S*t) := Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)
      _ = _ := by dsimp only [t]; ring)

/-- The real range pass computes the length of the reported-count list in binary
before printing the identifier checks. Its scalar arguments obey the same clock
regardless of the numerical magnitudes of the global identifiers. -/
theorem reductionHelper90efe6e90513 (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      rangeSweep.meter D ≤ C*(M+1)^62*L^k := by
  unfold rangeSweep
  apply prepared_sweep_width
  · exact Procedure.Measured.of_degree _ _ (by decide) _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@(let za := (@dc7 (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zb := (@_root_.Prod.{0, 0} Nat); let zc := (@zb Nat); let zd := (@zb (@zc)); let ze := (@_root_.Prod.{0, 0} (@zd) (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zf := (@dc41 (@zd) (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.paramsCode) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory)); let zg := (@_root_.Prod.mk.{0, 0} (@zd) (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zh := (@_root_.Prod.mk.{0, 0} Nat); let zi := (@zh (@zc)); let zj := (@_root_.List.{0} Nat); let zk := (@_root_.List.{0} (@zj)); let zl := (@_root_.List.length.{0} (@zj)); let zm := (@_root_.Function.comp.{1, 1, 1} (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@zk) Nat (@zl) (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory.reportedCounts)); let zn := (@zh Nat); let zo := (@_root_.OfNat.ofNat.{0} Nat); let zp := (@zo (nat_lit 0) (@_root_.instOfNatNat (nat_lit 0))); let zq := (@zn (@zp) (@zp)); let zr := (@_root_.id.{1} (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zs := (@dc27 (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zt := (@(fun (_pt_v2 : (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)) => (@zi (@zm (@_pt_v2)) (@zq)))); let zu := (@dc41 Nat); let zv := (@zu Nat); let zw := (@zv Nat.bits); let zx := (@zw Nat.bits); let zy := (@(fun (_pt_v3 : (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)) => (@zq))); let zz := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.listCode (@zj) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals)); let zA := (@_root_.List.nil.{0} Nat); let zB := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listLength (@zj) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zA)); let zC := (@dc11 (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@zk) Nat (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@zz) Nat.bits (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory.reportedCounts) (@zl) (@zB) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.getReports)); let zD := (@dc12 (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@zc) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@zx) (@zq)); let zE := (@zs Nat (@zc) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) Nat.bits (@zx) (@zm) ((@zy) :) (@zC) (@zD)); let zF := (@dc16 (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory)); let zG := (@zo (nat_lit 4) (@_root_.instOfNatNat (nat_lit 4))); let zH := (@zo (nat_lit 30) (@_root_.instOfNatNat (nat_lit 30))); let zI := (@_root_.Polynomial.{0} Nat (@_root_.Nat.instSemiring)); let zJ := (@_root_.HAdd.hAdd.{0, 0, 0} (@zI) (@zI) (@zI) (@_root_.instHAdd.{0} (@zI) (@_root_.Polynomial.instAdd.{0} Nat (@_root_.Nat.instSemiring)))); let zK := (@_root_.Prod.{0, 0} (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zL := (@zK (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zM := (@dc41 (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zN := (@zM (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory)); let zO := (@_root_.Prod.mk.{0, 0} (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zP := (@za (@zL) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@zN) ((@(fun (_pt_v4 : (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)) => (@zO (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_pt_v4) (@_pt_v4)))) :) (@dc13 (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory))); let zQ := (@_root_.HMul.hMul.{0, 0, 0} (@zI) (@zI) (@zI) (@_root_.instHMul.{0} (@zI) (@_root_.Polynomial.instMul.{0} Nat (@_root_.Nat.instSemiring)))); let zR := (@_root_.Semiring.toNonAssocSemiring.{0} Nat (@_root_.Nat.instSemiring)); let zS := (@_root_.Semiring.toNonAssocSemiring.{0} (@zI) (@_root_.Polynomial.semiring.{0} Nat (@_root_.Nat.instSemiring))); let zT := (@_root_.DFunLike.coe.{1, 1, 1} (@_root_.RingHom.{0, 0} Nat (@zI) (@zR) (@zS)) Nat ((@(fun (_pt_v5 : Nat) => (@zI))) :) (@_root_.RingHom.instFunLike.{0, 0} Nat (@zI) (@zR) (@zS)) (@_root_.Polynomial.C.{0} Nat (@_root_.Nat.instSemiring))); let zU := (@zT (@zG)); let zV := (@zQ (@zU)); let zW := (@_root_.Polynomial.X.{0} Nat (@_root_.Nat.instSemiring)); let zX := (@zJ (@zW)); let zY := (@zX (@zP)); let zZ := (@zV (@zY)); let zba := (@zo (nat_lit 2) (@_root_.instOfNatNat (nat_lit 2))); let zbb := (@zT (@zba)); let zbc := (@zJ (@zZ) (@zbb)); let zbd := (@dc0 (@zJ (@zP) (@zbc))); let zbe := (@_root_.Polynomial.comp.{0} Nat (@_root_.Nat.instSemiring)); let zbf := (@dc7 (@zL)); let zbg := (@zbf (@ze) (@zN) (@zf)); let zbh := (@_root_.Prod.fst.{0, 0} (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zbi := (@zbh (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zbj := (@_root_.Prod.snd.{0, 0} (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zbk := (@zbj (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zbl := (@dc28 (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zbm := (@zbg ((@(fun («x» : (@zL)) => (@zg (@zt (@zbi (@«x»))) (@zr (@zbk (@«x»)))))) :) (@zbl (@zd) (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.paramsCode) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) ((@zt) :) (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@zr) (@zE) (@zF))); let zbn := (@zo (nat_lit 1) (@_root_.instOfNatNat (nat_lit 1))); let zbo := (@zo (nat_lit 14) (@_root_.instOfNatNat (nat_lit 14))); let zbp := (@zT (@zbo)); let zbq := (@zQ (@zbp) (@zW)); let zbr := (@dc0 (@zbq)); let zbs := (@zo (nat_lit 8) (@_root_.instOfNatNat (nat_lit 8))); let zbt := (@zT (@zbs)); let zbu := (@dc3 (@zbp) (@zW) (@zp) (@zbn) (@dc1 (@zbo)) (@dc5)); let zbv := (@dc1 (@zbs)); let zbw := (@zbr (@zbt) (@zbn) (@zp) (@zbu) (@zbv)); let zbx := (@dc3 (@zU)); let zby := (@dc1 (@zG)); let zbz := (@dc0 (@zW)); let zbA := (@zbz (@zP) (@zbn) (@zbn) (@dc5) (@zbw)); let zbB := (@dc1 (@zba)); let zbC := (@dc0 (@zP) (@zbc) (@zbn) (@zbn) (@zbw) (@dc0 (@zZ) (@zbb) (@zbn) (@zp) (@zbx (@zY) (@zp) (@zbn) (@zby) (@zbA)) (@zbB))); let zbD := (@zK (@zd)); let zbE := (@zM (@zd) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.paramsCode)); let zbF := (@zbf (@zbD) (@zN) (@zbE)); let zbG := (@_root_.Function.comp.{1, 1, 1} (@zL)); let zbH := (@(fun (_pt_v7 : (@zbD)) => (@zO (@zd) (@zr (@zbh (@zd) (@_pt_v7))) (@zbj (@zd) (@_pt_v7))))); let zbI := (@_root_.Prod.swap.{0, 0} (@zd) (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zbJ := (@(fun (_pt_v8 : (@zL)) => (@zg (@zt (@zbi (@_pt_v8))) (@zbk (@_pt_v8))))); let zbK := (@zbG (@ze) (@zbD) (@zbI) ((@zbJ) :)); let zbL := (@dc11 (@zL)); let zbM := (@dc19 (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zbN := (@zbM (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@zd) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@zr) (@zF) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.paramsCode)); let zbO := (@dc33 (@zd) (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.paramsCode) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory)); let zbP := (@zbM (@zd) (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.paramsCode) ((@zt) :) (@zE) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory)); let zbQ := (@zbL (@ze) (@zbD) (@zN) (@zf) (@zbE) ((@zbJ) :) (@zbI) (@zbO) (@zbP)); let zbR := (@zbF (@zbG (@zbD) (@zbD) ((@zbH) :) (@zbK)) (@zbL (@zbD) (@zbD) (@zN) (@zbE) (@zbE) (@zbK) ((@zbH) :) (@zbN) (@zbQ))); let zbS := (@zX (@zbR)); let zbT := (@zV (@zbS)); let zbU := (@zJ (@zbT) (@zbb)); let zbV := (@dc7 (@zbD)); let zbW := (@zbV (@ze) (@zbE) (@zf) (@_root_.Prod.swap.{0, 0} (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@zd)) (@dc33 (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@zd) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.paramsCode))); let zbX := (@zbF (@zbK) (@zbQ)); let zbY := (@zX (@zbX)); let zbZ := (@zV (@zbY)); let zca := (@zJ (@zbZ) (@zbb)); let zcb := (@zbV (@zbD) (@zbE) (@zbE) ((@zbH) :) (@zbN)); let zcc := (@zbg ((@zbJ) :) (@zbP)); let zcd := (@zX (@zcc)); let zce := (@zV (@zcd)); let zcf := (@zJ (@zce) (@zbb)); let zcg := (@dc7 (@ze) (@zbD) (@zf) (@zbE) (@zbI) (@zbO)); let zch := (@zJ (@zbq)); let zci := (@zQ (@zbt)); let zcj := (@za (@zd) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.paramsCode) ((@zt) :) (@zE)); let zck := (@zci (@zcj)); let zcl := (@zo (nat_lit 11) (@_root_.instOfNatNat (nat_lit 11))); let zcm := (@zT (@zcl)); let zcn := (@dc3 (@zbt)); let zco := (@zu (@zc) Nat.bits (@zx)); let zcp := (@zbf (@zd) (@zN) (@zco) ((@(fun (_pt_v9 : (@zL)) => (@zi (@zm (@zbi (@_pt_v9))) (@zy (@zbk (@_pt_v9)))))) :) (@zbl Nat (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) Nat.bits (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@zm) (@zc) (@zx) ((@zy) :) (@zC) (@zD))); let zcq := (@_root_.Prod.{0, 0} (@zc) Nat); let zcr := (@dc41 (@zc) Nat (@zx) Nat.bits); let zcs := (@zK Nat); let zct := (@(fun (_pt_v10 : (@zcs)) => (@_root_.Prod.mk.{0, 0} (@zc) Nat (@zy (@zbh Nat (@_pt_v10))) (@zbj Nat (@_pt_v10))))); let zcu := (@zb (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zcv := (@_root_.Prod.swap.{0, 0} Nat); let zcw := (@zcv (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)); let zcx := (@(fun (_pt_v11 : (@zL)) => (@zh (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@zm (@zbi (@_pt_v11))) (@zbk (@_pt_v11))))); let zcy := (@zbG (@zcu) (@zcs) (@zcw) ((@zcx) :)); let zcz := (@zM Nat (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) Nat.bits); let zcA := (@zbM (@zc) Nat (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@zx) ((@zy) :) (@zD) Nat.bits); let zcB := (@zu (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) Nat.bits (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory)); let zcC := (@dc33 Nat); let zcD := (@zcC (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) Nat.bits (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory)); let zcE := (@zbM Nat (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) Nat.bits (@zm) (@zC) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory)); let zcF := (@zbL (@zcu) (@zcs) (@zN) (@zcB) (@zcz) ((@zcx) :) (@zcw) (@zcD) (@zcE)); let zcG := (@zbf (@zcq) (@zN) (@zcr) (@zbG (@zcs) (@zcq) ((@zct) :) (@zcy)) (@zbL (@zcs) (@zcq) (@zN) (@zcz) (@zcr) (@zcy) ((@zct) :) (@zcA) (@zcF))); let zcH := (@zX (@zcG)); let zcI := (@zV (@zcH)); let zcJ := (@zJ (@zcI) (@zbb)); let zcK := (@dc7 (@zcq) (@zd) (@zcr) (@zco) (@_root_.Prod.swap.{0, 0} (@zc) Nat) (@dc33 (@zc) Nat (@zx) Nat.bits)); let zcL := (@zbf (@zcs) (@zN) (@zcz) (@zcy) (@zcF)); let zcM := (@zX (@zcL)); let zcN := (@zV (@zcM)); let zcO := (@zJ (@zcN) (@zbb)); let zcP := (@dc7 (@zcs) (@zcq) (@zcz) (@zcr) ((@zct) :) (@zcA)); let zcQ := (@zbf (@zcu) (@zN) (@zcB) ((@zcx) :) (@zcE)); let zcR := (@zX (@zcQ)); let zcS := (@zV (@zcR)); let zcT := (@zJ (@zcS) (@zbb)); let zcU := (@dc7 (@zcu) (@zcs) (@zcB) (@zcz) (@zcw) (@zcD)); let zcV := (@za Nat (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) Nat.bits (@zm) (@zC)); let zcW := (@zci (@zcV)); let zcX := (@za (@zk) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@zz) (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory.reportedCounts) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.getReports)); let zcY := (@zX (@zcX)); let zcZ := (@zV (@zcY)); let zda := (@zJ (@zcZ) (@zbb)); let zdb := (@dc7 (@zk)); let zdc := (@zdb Nat); let zdd := (@zdc (@zz)); let zde := (@zdd Nat.bits (@zl) (@zB)); let zdf := (@_root_.List.{0} (@_root_.List.{0} (@_root_.OAI.Computability.BorderVNP.CellSparse.Factor))); let zdg := (@_root_.List.{0} (@_root_.OAI.Computability.BorderVNP.CellSparse.Record)); let zdh := (@_root_.Prod.{0, 0} (@zdg) (@zk)); let zdi := (@dc7 (@_root_.Prod.{0, 0} (@zdf) (@zdh))); let zdj := (@dc41 (@zdg) (@zk) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.recordsCode) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reportsCode)); let zdk := (@dc41 (@zdf) (@zdh) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.boxesCode) (@zdj)); let zdl := (@zdi (@zdh) (@zdk) (@zdj) (@_root_.Prod.snd.{0, 0} (@zdf) (@zdh)) (@dc30 (@zdf) (@zdh) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.boxesCode) (@zdj))); let zdm := (@zX (@zdl)); let zdn := (@zV (@zdm)); let zdo := (@zJ (@zdn) (@zbb)); let zdp := (@dc7 (@zdh)); let zdq := (@zdp (@zk) (@zdj) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reportsCode) (@_root_.Prod.snd.{0, 0} (@zdg) (@zk)) (@dc30 (@zdg) (@zk) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.recordsCode) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reportsCode))); let zdr := (@_root_.Prod.{0, 0} (@zdh) (@zdf)); let zds := (@dc41 (@zdh) (@zdf) (@zdj) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.boxesCode)); let zdt := (@zdi (@zdr) (@zdk) (@zds) (@_root_.Prod.swap.{0, 0} (@zdf) (@zdh)) (@dc33 (@zdf) (@zdh) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.boxesCode) (@zdj))); let zdu := (@zX (@zdt)); let zdv := (@zV (@zdu)); let zdw := (@zJ (@zdv) (@zbb)); let zdx := (@dc7 (@zdr) (@zdh) (@zds) (@zdj) (@_root_.Prod.fst.{0, 0} (@zdh) (@zdf)) (@dc14 (@zdh) (@zdf) (@zdj) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.boxesCode))); let zdy := (@zo (nat_lit 7) (@_root_.instOfNatNat (nat_lit 7))); let zdz := (@zT (@zdy)); let zdA := (@dc0 (@zQ (@zdz) (@zW))); let zdB := (@dc1 (@zdy)); let zdC := (@dc3 (@zdz) (@zW) (@zp) (@zbn) (@zdB) (@dc5)); let zdD := (@dc1 (@zcl)); let zdE := (@zdA (@zcm) (@zbn) (@zp) (@zdC) (@zdD)); let zdF := (@zbz (@zdt) (@zbn) (@zbn) (@dc5) (@zdE)); let zdG := (@zdA (@zdz) (@zbn) (@zp) (@zdC) (@zdB)); let zdH := (@dc0 (@zJ (@zdt) (@zdw)) (@zbe (@zdx) (@zdu)) (@zbn) (@zbn) (@dc0 (@zdt) (@zdw) (@zbn) (@zbn) (@zdE) (@dc0 (@zdv) (@zbb) (@zbn) (@zp) (@zbx (@zdu) (@zp) (@zbn) (@zby) (@zdF)) (@zbB))) (@dc2 (@zdx) (@zdu) (@zbn) (@zbn) (@zdG) (@zdF))); let zdI := (@zbz (@zdl) (@zbn) (@zbn) (@dc5) (@zdH)); let zdJ := (@_root_.Prod.{0, 0} (@zk)); let zdK := (@zdJ (@zdg)); let zdL := (@dc41 (@zk)); let zdM := (@zdL (@zdg) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reportsCode) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.recordsCode)); let zdN := (@zdp (@zdK) (@zdj) (@zdM) (@_root_.Prod.swap.{0, 0} (@zdg) (@zk)) (@dc33 (@zdg) (@zk) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.recordsCode) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reportsCode))); let zdO := (@zX (@zdN)); let zdP := (@zV (@zdO)); let zdQ := (@zJ (@zdP) (@zbb)); let zdR := (@_root_.Prod.fst.{0, 0} (@zk)); let zdS := (@dc14 (@zk)); let zdT := (@dc7 (@zdK) (@zk) (@zdM) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reportsCode) (@zdR (@zdg)) (@zdS (@zdg) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reportsCode) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.recordsCode))); let zdU := (@zbz (@zdN) (@zbn) (@zbn) (@dc5) (@zdE)); let zdV := (@dc0 (@zJ (@zdl) (@zdo)) (@zbe (@zdq) (@zdm)) (@zbn) (@zbn) (@dc0 (@zdl) (@zdo) (@zbn) (@zbn) (@zdH) (@dc0 (@zdn) (@zbb) (@zbn) (@zp) (@zbx (@zdm) (@zp) (@zbn) (@zby) (@zdI)) (@zbB))) (@dc2 (@zdq) (@zdm) (@zbn) (@zbn) (@dc0 (@zJ (@zdN) (@zdQ)) (@zbe (@zdT) (@zdO)) (@zbn) (@zbn) (@dc0 (@zdN) (@zdQ) (@zbn) (@zbn) (@zdE) (@dc0 (@zdP) (@zbb) (@zbn) (@zp) (@zbx (@zdO) (@zp) (@zbn) (@zby) (@zdU)) (@zbB))) (@dc2 (@zdT) (@zdO) (@zbn) (@zbn) (@zdG) (@zdU))) (@zdI))); let zdW := (@zbz (@zcX) (@zbn) (@zbn) (@dc5) (@zdV)); let zdX := (@zdd (@dc43)); let zdY := (@zdJ Nat); let zdZ := (@_root_.Prod.{0, 0} (@zj)); let zea := (@zdZ Nat); let zeb := (@_root_.Prod.snd.{0, 0} (@zj)); let zec := (@zeb Nat); let zed := (@_root_.Function.comp.{1, 1, 1} (@zea) Nat Nat (@_root_.Nat.succ) (@zec)); let zee := (@_root_.Prod.mk.{0, 0} (@zj)); let zef := (@zee Nat); let zeg := (@_root_.Prod.snd.{0, 0} (@zk)); let zeh := (@zeg Nat); let zei := (@zdR Nat); let zej := (@(fun (_pt_v12 : (@zdY)) => (@_root_.List.foldl.{0, 0} Nat (@zj) ((@(fun («b» : Nat) => (@(fun (_pt_v14 : (@zj)) => (@zed (@zef (@_pt_v14) (@«b»))))))) :) (@zeh (@_pt_v12)) (@zei (@_pt_v12))))); let zek := (@_root_.Prod.mk.{0, 0} (@zk)); let zel := (@zek Nat); let zem := (@_root_.id.{1} (@zk)); let zen := (@(fun (_pt_v15 : (@zk)) => (@zel (@zem (@_pt_v15)) (@zp)))); let zeo := (@zdL Nat (@zz) (@dc43)); let zep := (@dc41 (@zj)); let zeq := (@zep Nat (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@dc43)); let zer := (@dc30 (@zj)); let zes := (@zer Nat (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@dc43)); let zet := (@dc11 (@zea) Nat Nat (@zeq) (@dc43) (@dc43) (@zec) (@_root_.Nat.succ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unarySuccessor) (@zes)); let zeu := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listLength._proof_2 (@zj) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals)); let zev := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.foldList (@zj) Nat (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@dc43) (@zed) (@zA) (@zet) (@zW) (@zeu)); let zew := (@(fun (_pt_v16 : (@zk)) => (@zp))); let zex := (@dc16 (@zk) (@zz)); let zey := (@dc12 (@zk) Nat (@zz) (@dc43) (@zp)); let zez := (@dc27 (@zk) (@zk) Nat (@zz) (@zz) (@dc43) (@zem) ((@zew) :) (@zex) (@zey)); let zeA := (@zdX (@_root_.Function.comp.{1, 1, 1} (@zk) (@zdY) Nat ((@zej) :) ((@zen) :)) (@dc11 (@zk) (@zdY) Nat (@zz) (@zeo) (@dc43) ((@zen) :) ((@zej) :) (@zev) (@zez))); let zeB := (@zX (@zeA)); let zeC := (@zV (@zeB)); let zeD := (@zJ (@zeC) (@zbb)); let zeE := (@dc7 Nat); let zeF := (@zeE Nat); let zeG := (@zeF (@dc43)); let zeH := (@zeG Nat.bits); let zeI := (@_root_.id.{1} Nat); let zeJ := (@zeH (@zeI) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unaryToBits)); let zeK := (@zdb (@zdY) (@zz) (@zeo) ((@zen) :) (@zez)); let zeL := (@zX (@zeK)); let zeM := (@zV (@zeL)); let zeN := (@zJ (@zeM) (@zbb)); let zeO := (@dc7 (@zdY)); let zeP := (@zeO Nat (@zeo)); let zeQ := (@zeP (@dc43)); let zeR := (@zeQ ((@zej) :) (@zev)); let zeS := (@zdJ (@zk)); let zeT := (@zdL (@zk) (@zz) (@zz)); let zeU := (@zek (@zk)); let zeV := (@zdb (@zeS) (@zz) (@zeT) ((@(fun (_pt_v17 : (@zk)) => (@zeU (@_pt_v17) (@_pt_v17)))) :) (@dc13 (@zk) (@zz))); let zeW := (@zX (@zeV)); let zeX := (@zV (@zeW)); let zeY := (@zJ (@zeX) (@zbb)); let zeZ := (@dc7 (@zeS)); let zfa := (@zdR (@zk)); let zfb := (@zeg (@zk)); let zfc := (@zeZ (@zdY) (@zeT) (@zeo) ((@(fun (_pt_v18 : (@zeS)) => (@zel (@zem (@zfa (@_pt_v18))) (@zew (@zfb (@_pt_v18)))))) :) (@dc28 (@zk) (@zk) (@zk) (@zz) (@zz) (@zz) (@zem) Nat (@dc43) ((@zew) :) (@zex) (@zey))); let zfd := (@zbz (@zeV) (@zbn) (@zbn) (@dc5) (@zbw)); let zfe := (@zb (@zk)); let zff := (@zu (@zk) (@dc43) (@zz)); let zfg := (@zeZ (@zfe) (@zeT) (@zff)); let zfh := (@_root_.Function.comp.{1, 1, 1} (@zeS) (@zeS)); let zfi := (@zh (@zk)); let zfj := (@(fun (_pt_v19 : (@zeS)) => (@zfi (@zew (@zfa (@_pt_v19))) (@zfb (@_pt_v19))))); let zfk := (@_root_.Prod.swap.{0, 0} (@zk)); let zfl := (@zfk (@zk)); let zfm := (@(fun (_pt_v20 : (@zeS)) => (@zeU (@zem (@zfa (@_pt_v20))) (@zfb (@_pt_v20))))); let zfn := (@zfh (@zeS) (@zfl) ((@zfm) :)); let zfo := (@dc11 (@zeS) (@zeS)); let zfp := (@dc19 (@zk)); let zfq := (@zfp Nat (@zk) (@zz) (@dc43) ((@zew) :) (@zey) (@zz)); let zfr := (@dc33 (@zk)); let zfs := (@zfr (@zk) (@zz) (@zz)); let zft := (@zfp (@zk) (@zk) (@zz) (@zz) (@zem) (@zex) (@zz)); let zfu := (@zfo (@zeS) (@zeT) (@zeT) (@zeT) ((@zfm) :) (@zfl) (@zfs) (@zft)); let zfv := (@zfg (@zfh (@zfe) ((@zfj) :) (@zfn)) (@zfo (@zfe) (@zeT) (@zeT) (@zff) (@zfn) ((@zfj) :) (@zfq) (@zfu))); let zfw := (@zX (@zfv)); let zfx := (@zV (@zfw)); let zfy := (@zJ (@zfx) (@zbb)); let zfz := (@dc7 (@zfe)); let zfA := (@zfz (@zdY) (@zff) (@zeo) (@zcv (@zk)) (@zcC (@zk) (@dc43) (@zz))); let zfB := (@zbe (@zfA)); let zfC := (@zeZ (@zeS) (@zeT) (@zeT)); let zfD := (@zfC (@zfn) (@zfu)); let zfE := (@zX (@zfD)); let zfF := (@zV (@zfE)); let zfG := (@zJ (@zfF) (@zbb)); let zfH := (@zfg ((@zfj) :) (@zfq)); let zfI := (@zfC ((@zfm) :) (@zft)); let zfJ := (@zX (@zfI)); let zfK := (@zV (@zfJ)); let zfL := (@zJ (@zfK) (@zbb)); let zfM := (@zfC (@zfl) (@zfs)); let zfN := (@zdb (@zk) (@zz) (@zz)); let zfO := (@zfN (@zem) (@zex)); let zfP := (@zci (@zfO)); let zfQ := (@StackProcedure.DegreeCertificate.numeral (nat_lit 1)); let zfR := (@dc0 (@zch (@zfP)) (@zcm) (@zbn) (@zp) (@zbr (@zfP) (@zbn) (@zp) (@zbu) (@zcn (@zfO) (@zp) (@zp) (@zbv) (@zfQ))) (@zdD)); let zfS := (@zbz (@zfI) (@zbn) (@zbn) (@dc5) (@zfR)); let zfT := (@dc0 (@zJ (@zfI) (@zfL)) (@zbe (@zfM) (@zfJ)) (@zbn) (@zbn) (@dc0 (@zfI) (@zfL) (@zbn) (@zbn) (@zfR) (@dc0 (@zfK) (@zbb) (@zbn) (@zp) (@zbx (@zfJ) (@zp) (@zbn) (@zby) (@zfS)) (@zbB))) (@dc2 (@zfM) (@zfJ) (@zbn) (@zbn) (@zdE) (@zfS))); let zfU := (@zbz (@zfD) (@zbn) (@zbn) (@dc5) (@zfT)); let zfV := (@zdX ((@zew) :) (@zey)); let zfW := (@zci (@zfV)); let zfX := (@zQ (@zbb) (@zW)); let zfY := (@dc0 (@zfX)); let zfZ := (@_root_.HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@_root_.instHAdd.{0} Nat (@_root_.instAddNat))); let zga := (@_root_.List.length.{0} Bool); let zgb := (@zfZ (@zga (@dc43 (@zp))) (@zba)); let zgc := (@dc3 (@zbb) (@zW) (@zp) (@zbn) (@zbB) (@dc5)); let zgd := (@dc0 (@zJ (@zfD) (@zfG)) (@zbe (@zfH) (@zfE)) (@zbn) (@zbn) (@dc0 (@zfD) (@zfG) (@zbn) (@zbn) (@zfT) (@dc0 (@zfF) (@zbb) (@zbn) (@zp) (@zbx (@zfE) (@zp) (@zbn) (@zby) (@zfU)) (@zbB))) (@dc2 (@zfH) (@zfE) (@zbn) (@zbn) (@dc0 (@zch (@zfW)) (@zcm) (@zbn) (@zp) (@zbr (@zfW) (@zbn) (@zbn) (@zbu) (@zcn (@zfV) (@zp) (@zbn) (@zbv) (@zfY (@zT (@zgb)) (@zbn) (@zp) (@zgc) (@dc1 (@zgb))))) (@zdD)) (@zfU))); let zge := (@zbz (@zfv) (@zbn) (@zbn) (@dc5) (@zgd)); let zgf := (@dc2 (@zfA)); let zgg := (@dc0 (@zJ (@zeV) (@zeY)) (@zbe (@zfc) (@zeW)) (@zbn) (@zbn) (@dc0 (@zeV) (@zeY) (@zbn) (@zbn) (@zbw) (@dc0 (@zeX) (@zbb) (@zbn) (@zp) (@zbx (@zeW) (@zp) (@zbn) (@zby) (@zfd)) (@zbB))) (@dc2 (@zfc) (@zeW) (@zbn) (@zbn) (@dc0 (@zJ (@zfv) (@zfy)) (@zfB (@zfw)) (@zbn) (@zbn) (@dc0 (@zfv) (@zfy) (@zbn) (@zbn) (@zgd) (@dc0 (@zfx) (@zbb) (@zbn) (@zp) (@zbx (@zfw) (@zp) (@zbn) (@zby) (@zge)) (@zbB))) (@zgf (@zfw) (@zbn) (@zbn) (@zdE) (@zge))) (@zfd))); let zgh := (@zbz (@zeK) (@zbn) (@zbn) (@dc5) (@zgg)); let zgi := (@zeO (@zdY)); let zgj := (@zgi (@zeo) (@zeo)); let zgk := (@_root_.Function.comp.{1, 1, 1} (@zdY)); let zgl := (@zb (@zdY)); let zgm := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.listScan (@zj) Nat (@zed)); let zgn := (@_root_.Prod.fst.{0, 0} Nat); let zgo := (@_root_.Prod.snd.{0, 0} Nat); let zgp := (@(fun (_pt_v21 : (@zgl)) => (@_root_.Nat.iterate.{1} (@zdY) (@zgm) (@zgn (@zdY) (@_pt_v21)) (@zgo (@zdY) (@_pt_v21))))); let zgq := (@zh (@zdY)); let zgr := (@zgk (@zk)); let zgs := (@(fun (_pt_v23 : (@zk)) => (@zga (@zz (@_pt_v23))))); let zgt := (@zgr Nat ((@zgs) :) (@zei)); let zgu := (@_root_.id.{1} (@zdY)); let zgv := (@(fun (_pt_v22 : (@zdY)) => (@zgq (@zgt (@_pt_v22)) (@zgu (@_pt_v22))))); let zgw := (@dc11 (@zdY)); let zgx := (@(fun («n» : Nat) => (@_root_.List.replicate.{0} Bool (@«n») Bool.true))); let zgy := (@zu (@zdY) ((@zgx) :) (@zeo)); let zgz := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listScanP (@zj) Nat (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@dc43) (@zed) (@zA) (@zet)); let zgA := (@_root_.OfNat.ofNat.{0} (@zI) (nat_lit 1) (@_root_.One.toOfNat1.{0} (@zI) (@_root_.Polynomial.instOne.{0} Nat (@_root_.Nat.instSemiring)))); let zgB := (@zJ (@zfX) (@zgA)); let zgC := (@zJ (@zgB) (@zW)); let zgD := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.iterate (@zdY) (@zeo) (@zgm) (@zgz) (@zgC) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.foldList._proof_3 (@zj) Nat (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@dc43) (@zed) (@zW) (@zeu))); let zgE := (@dc27 (@zdY)); let zgF := (@zgw (@zk)); let zgG := (@_root_.List.{0} Bool); let zgH := (@_root_.id.{1} (@zgG)); let zgI := (@(fun (_pt_v25 : (@zk)) => (@zgH (@zz (@_pt_v25))))); let zgJ := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.precompose (@zgG) Nat (@zk) (@zgH) ((@zgx) :) (@zga) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.length) (@zz)); let zgK := (@zdS Nat (@zz) (@dc43)); let zgL := (@zgF Nat (@zeo) ((@zgI) :) ((@zgx) :) (@zei) ((@zgs) :) (@zgJ) (@zgK)); let zgM := (@dc16 (@zdY) (@zeo)); let zgN := (@zgE Nat (@zdY) (@zeo) ((@zgx) :) (@zeo) (@zgt) (@zgu) (@zgL) (@zgM)); let zgO := (@zgj (@zgk (@zgl) (@zdY) ((@zgp) :) ((@zgv) :)) (@zgw (@zgl) (@zdY) (@zeo) (@zgy) (@zeo) ((@zgv) :) ((@zgp) :) (@zgD) (@zgN))); let zgP := (@zX (@zgO)); let zgQ := (@zV (@zgP)); let zgR := (@zJ (@zgQ) (@zbb)); let zgS := (@dc30 (@zk) Nat (@zz) (@dc43)); let zgT := (@zeQ (@zeh) (@zgS)); let zgU := (@zeO (@zgl) (@zeo) (@zgy) ((@zgv) :) (@zgN)); let zgV := (@zX (@zgU)); let zgW := (@zV (@zgV)); let zgX := (@zJ (@zgW) (@zbb)); let zgY := (@dc7 (@zgl)); let zgZ := (@zgY (@zdY) (@zgy) (@zeo) ((@zgp) :) (@zgD)); let zha := (@_root_.Prod.{0, 0} (@zdY)); let zhb := (@zha (@zdY)); let zhc := (@dc41 (@zdY)); let zhd := (@zhc (@zdY) (@zeo) (@zeo)); let zhe := (@_root_.Prod.mk.{0, 0} (@zdY)); let zhf := (@zeO (@zhb) (@zeo) (@zhd) ((@(fun (_pt_v26 : (@zdY)) => (@zhe (@zdY) (@_pt_v26) (@_pt_v26)))) :) (@dc13 (@zdY) (@zeo))); let zhg := (@zX (@zhf)); let zhh := (@zV (@zhg)); let zhi := (@zJ (@zhh) (@zbb)); let zhj := (@dc0 (@zJ (@zhf) (@zhi))); let zhk := (@dc7 (@zhb)); let zhl := (@zhk (@zgl) (@zhd) (@zgy)); let zhm := (@_root_.Prod.fst.{0, 0} (@zdY)); let zhn := (@zhm (@zdY)); let zho := (@_root_.Prod.snd.{0, 0} (@zdY)); let zhp := (@zho (@zdY)); let zhq := (@dc28 (@zdY)); let zhr := (@zhl ((@(fun (_pt_v27 : (@zhb)) => (@zgq (@zgt (@zhn (@_pt_v27))) (@zgu (@zhp (@_pt_v27)))))) :) (@zhq Nat (@zdY) (@zeo) ((@zgx) :) (@zeo) (@zgt) (@zdY) (@zeo) (@zgu) (@zgL) (@zgM))); let zhs := (@zbz (@zhf) (@zbn) (@zbn) (@dc5) (@zbw)); let zht := (@dc0 (@zhf) (@zhi) (@zbn) (@zbn) (@zbw) (@dc0 (@zhh) (@zbb) (@zbn) (@zp) (@zbx (@zhg) (@zp) (@zbn) (@zby) (@zhs)) (@zbB))); let zhu := (@zha Nat); let zhv := (@zhc Nat (@zeo) ((@zgx) :)); let zhw := (@zhk (@zhu) (@zhd) (@zhv)); let zhx := (@_root_.Function.comp.{1, 1, 1} (@zhb)); let zhy := (@(fun (_pt_v28 : (@zhu)) => (@zhe Nat (@zgu (@zhm Nat (@_pt_v28))) (@zho Nat (@_pt_v28))))); let zhz := (@zcv (@zdY)); let zhA := (@(fun (_pt_v29 : (@zhb)) => (@zgq (@zgt (@zhn (@_pt_v29))) (@zhp (@_pt_v29))))); let zhB := (@zhx (@zgl) (@zhu) (@zhz) ((@zhA) :)); let zhC := (@dc11 (@zhb)); let zhD := (@dc19 (@zdY)); let zhE := (@zhD (@zdY)); let zhF := (@zhE Nat (@zeo) (@zeo) (@zgu) (@zgM) ((@zgx) :)); let zhG := (@zcC (@zdY) ((@zgx) :) (@zeo)); let zhH := (@zhD Nat); let zhI := (@zhH (@zdY) (@zeo) ((@zgx) :) (@zgt) (@zgL) (@zeo)); let zhJ := (@zhC (@zgl) (@zhu) (@zhd) (@zgy) (@zhv) ((@zhA) :) (@zhz) (@zhG) (@zhI)); let zhK := (@zhw (@zhx (@zhu) (@zhu) ((@zhy) :) (@zhB)) (@zhC (@zhu) (@zhu) (@zhd) (@zhv) (@zhv) (@zhB) ((@zhy) :) (@zhF) (@zhJ))); let zhL := (@zX (@zhK)); let zhM := (@zV (@zhL)); let zhN := (@zJ (@zhM) (@zbb)); let zhO := (@dc7 (@zhu)); let zhP := (@_root_.Prod.swap.{0, 0} (@zdY)); let zhQ := (@dc33 (@zdY)); let zhR := (@zhO (@zgl) (@zhv) (@zgy) (@zhP Nat) (@zhQ Nat (@zeo) ((@zgx) :))); let zhS := (@zhw (@zhB) (@zhJ)); let zhT := (@zX (@zhS)); let zhU := (@zV (@zhT)); let zhV := (@zJ (@zhU) (@zbb)); let zhW := (@zhO (@zhu) (@zhv) (@zhv) ((@zhy) :) (@zhF)); let zhX := (@zhl ((@zhA) :) (@zhI)); let zhY := (@zX (@zhX)); let zhZ := (@zV (@zhY)); let zia := (@zJ (@zhZ) (@zbb)); let zib := (@zgY (@zhu) (@zgy) (@zhv) (@zhz) (@zhG)); let zic := (@zeP ((@zgx) :) (@zgt) (@zgL)); let zid := (@zci (@zic)); let zie := (@zeO (@zk) (@zeo)); let zif := (@zie ((@zgI) :) (@zei) (@zgK)); let zig := (@zX (@zif)); let zih := (@zV (@zig)); let zii := (@zJ (@zih) (@zbb)); let zij := (@zdc ((@zgI) :) ((@zgx) :) ((@zgs) :) (@zgJ)); let zik := (@zbz (@zif) (@zbn) (@zbn) (@dc5) (@zdG)); let zil := (@zfY (@zgA) (@zbn) (@zp) (@zgc) (@zfQ)); let zim := (@dc0 (@zch (@zid)) (@zcm) (@zbn) (@zp) (@zbr (@zid) (@zbn) (@zbn) (@zbu) (@zcn (@zic) (@zp) (@zbn) (@zbv) (@dc0 (@zJ (@zif) (@zii)) (@zbe (@zij) (@zig)) (@zbn) (@zbn) (@dc0 (@zif) (@zii) (@zbn) (@zbn) (@zdG) (@dc0 (@zih) (@zbb) (@zbn) (@zp) (@zbx (@zig) (@zp) (@zbn) (@zby) (@zik)) (@zbB))) (@dc2 (@zij) (@zig) (@zbn) (@zbn) (@zil) (@zik))))) (@zdD)); let zin := (@zbz (@zhX) (@zbn) (@zbn) (@dc5) (@zim)); let zio := (@dc0 (@zJ (@zhX) (@zia)) (@zbe (@zib) (@zhY)) (@zbn) (@zbn) (@dc0 (@zhX) (@zia) (@zbn) (@zbn) (@zim) (@dc0 (@zhZ) (@zbb) (@zbn) (@zp) (@zbx (@zhY) (@zp) (@zbn) (@zby) (@zin)) (@zbB))) (@dc2 (@zib) (@zhY) (@zbn) (@zbn) (@zdE) (@zin))); let zip := (@zbz (@zhS) (@zbn) (@zbn) (@dc5) (@zio)); let ziq := (@zgj (@zgu) (@zgM)); let zir := (@zci (@ziq)); let zis := (@dc0 (@zch (@zir)) (@zcm) (@zbn) (@zp) (@zbr (@zir) (@zbn) (@zp) (@zbu) (@zcn (@ziq) (@zp) (@zp) (@zbv) (@zfQ))) (@zdD)); let zit := (@dc0 (@zJ (@zhS) (@zhV)) (@zbe (@zhW) (@zhT)) (@zbn) (@zbn) (@dc0 (@zhS) (@zhV) (@zbn) (@zbn) (@zio) (@dc0 (@zhU) (@zbb) (@zbn) (@zp) (@zbx (@zhT) (@zp) (@zbn) (@zby) (@zip)) (@zbB))) (@dc2 (@zhW) (@zhT) (@zbn) (@zbn) (@zis) (@zip))); let ziu := (@zbz (@zhK) (@zbn) (@zbn) (@dc5) (@zit)); let ziv := (@zhj (@zbe (@zhr) (@zhg)) (@zbn) (@zbn) (@zht) (@dc2 (@zhr) (@zhg) (@zbn) (@zbn) (@dc0 (@zJ (@zhK) (@zhN)) (@zbe (@zhR) (@zhL)) (@zbn) (@zbn) (@dc0 (@zhK) (@zhN) (@zbn) (@zbn) (@zit) (@dc0 (@zhM) (@zbb) (@zbn) (@zp) (@zbx (@zhL) (@zp) (@zbn) (@zby) (@ziu)) (@zbB))) (@dc2 (@zhR) (@zhL) (@zbn) (@zbn) (@zdE) (@ziu))) (@zhs))); let ziw := (@zbz (@zgU) (@zbn) (@zbn) (@dc5) (@ziv)); let zix := (@zQ (@zcm) (@zW)); let ziy := (@zJ (@zix)); let ziz := (@zQ (@zW)); let ziA := (@zgj (@zgm)); let ziB := (@ziA (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.inplace (@zdY) (@zeo) (@zgm) (@zgz))); let ziC := (@zbe (@ziB) (@zgC)); let ziD := (@zJ (@ziC) (@zgA)); let ziE := (@ziz (@ziD)); let ziF := (@zo (nat_lit 9) (@_root_.instOfNatNat (nat_lit 9))); let ziG := (@zT (@ziF)); let ziH := (@dc0 (@zix)); let ziI := (@dc3 (@zcm) (@zW) (@zp) (@zbn) (@zdD) (@dc5)); let ziJ := (@dc3 (@zW)); let ziK := (@zci (@zW)); let ziL := (@zJ (@ziK)); let ziM := (@zo (nat_lit 5) (@_root_.instOfNatNat (nat_lit 5))); let ziN := (@zT (@ziM)); let ziO := (@zQ (@ziN)); let ziP := (@ziA (@zgz)); let ziQ := (@ziO (@ziP)); let ziR := (@dc0 (@ziK)); let ziS := (@zcn (@zW) (@zp) (@zbn) (@zbv) (@dc5)); let ziT := (@dc3 (@ziN)); let ziU := (@dc1 (@ziM)); let ziV := (@_root_.Prod.{0, 0} Bool (@zdY)); let ziW := (@dc41 Bool (@zdY) (@dc6) (@zeo)); let ziX := (@_root_.Prod.mk.{0, 0} Bool (@zdY)); let ziY := (@_root_.List.isEmpty.{0} (@zj)); let ziZ := (@zgr Bool (@ziY) (@zei)); let zja := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listEmpty (@zj) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals)); let zjb := (@zgF Bool (@zeo) (@zz) (@dc6) (@zei) (@ziY) (@zja) (@zgK)); let zjc := (@zeO (@ziV) (@zeo) (@ziW) ((@(fun (_pt_v30 : (@zdY)) => (@ziX (@ziZ (@_pt_v30)) (@zgu (@_pt_v30))))) :) (@zgE Bool (@zdY) (@zeo) (@dc6) (@zeo) (@ziZ) (@zgu) (@zjb) (@zgM))); let zjd := (@zX (@zjc)); let zje := (@zV (@zjd)); let zjf := (@zJ (@zje) (@zbb)); let zjg := (@dc7 (@ziV)); let zjh := (@zjg (@zdY)); let zji := (@_root_.ite.{1} (@zdY)); let zjj := (@_root_.Eq.{1} Bool); let zjk := (@_root_.Prod.fst.{0, 0} Bool (@zdY)); let zjl := (@_root_.Prod.snd.{0, 0} Bool (@zdY)); let zjm := (@_root_.List.tail.{0} (@zj)); let zjn := (@zgr (@zk) (@zjm) (@zei)); let zjo := (@(fun («xs» : (@zk)) => (@_root_.List.headD.{0} (@zj) (@«xs») (@zA)))); let zjp := (@zgr (@zj) ((@zjo) :) (@zei)); let zjq := (@(fun (_pt_v32 : (@zdY)) => (@zef (@zjp (@_pt_v32)) (@zeh (@_pt_v32))))); let zjr := (@zgk (@zea) Nat (@zed) ((@zjq) :)); let zjs := (@(fun (_pt_v34 : (@zdY)) => (@zel (@zjn (@_pt_v34)) (@zjr (@_pt_v34))))); let zjt := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listTail (@zj) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals)); let zju := (@zgF (@zk) (@zeo) (@zz) (@zz) (@zei) (@zjm) (@zjt) (@zgK)); let zjv := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listHead (@zj) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zA)); let zjw := (@zgF (@zj) (@zeo) (@zz) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zei) ((@zjo) :) (@zjv) (@zgK)); let zjx := (@zgE (@zj) Nat (@zeo) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@dc43) (@zjp) (@zeh) (@zjw) (@zgS)); let zjy := (@zgw (@zea) Nat (@zeo) (@zeq) (@dc43) ((@zjq) :) (@zed) (@zet) (@zjx)); let zjz := (@zgE (@zk) Nat (@zeo) (@zz) (@dc43) (@zjn) (@zjr) (@zju) (@zjy)); let zjA := (@zjh (@ziW) (@zeo) ((@(fun (_pt_v31 : (@ziV)) => (@(let zjB := (@zjk (@_pt_v31)); let zjC := (@zjl (@_pt_v31)); (@zji (@zjj (@zjB) Bool.true) (@_root_.instDecidableEqBool (@zjB) Bool.true) (@zgu (@zjC)) (@zel (@zjn (@zjC)) (@zjr (@zjC)))))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.choose (@zdY) (@zdY) (@zeo) (@zeo) ((@zjs) :) (@zgu) (@zjz) (@zgM))); let zjD := (@zhk (@ziV) (@zhd) (@ziW)); let zjE := (@zjD ((@(fun (_pt_v35 : (@zhb)) => (@ziX (@ziZ (@zhn (@_pt_v35))) (@zgu (@zhp (@_pt_v35)))))) :) (@zhq Bool (@zdY) (@zeo) (@dc6) (@zeo) (@ziZ) (@zdY) (@zeo) (@zgu) (@zjb) (@zgM))); let zjF := (@zha Bool); let zjG := (@zhc Bool (@zeo) (@dc6)); let zjH := (@zhk (@zjF) (@zhd) (@zjG)); let zjI := (@(fun (_pt_v36 : (@zjF)) => (@zhe Bool (@zgu (@zhm Bool (@_pt_v36))) (@zho Bool (@_pt_v36))))); let zjJ := (@_root_.Prod.swap.{0, 0} Bool (@zdY)); let zjK := (@(fun (_pt_v37 : (@zhb)) => (@ziX (@ziZ (@zhn (@_pt_v37))) (@zhp (@_pt_v37))))); let zjL := (@zhx (@ziV) (@zjF) (@zjJ) ((@zjK) :)); let zjM := (@zhE Bool (@zeo) (@zeo) (@zgu) (@zgM) (@dc6)); let zjN := (@dc33 Bool (@zdY) (@dc6) (@zeo)); let zjO := (@zhD Bool (@zdY) (@zeo) (@dc6) (@ziZ) (@zjb) (@zeo)); let zjP := (@zhC (@ziV) (@zjF) (@zhd) (@ziW) (@zjG) ((@zjK) :) (@zjJ) (@zjN) (@zjO)); let zjQ := (@zjH (@zhx (@zjF) (@zjF) ((@zjI) :) (@zjL)) (@zhC (@zjF) (@zjF) (@zhd) (@zjG) (@zjG) (@zjL) ((@zjI) :) (@zjM) (@zjP))); let zjR := (@zX (@zjQ)); let zjS := (@zV (@zjR)); let zjT := (@zJ (@zjS) (@zbb)); let zjU := (@dc7 (@zjF)); let zjV := (@zjU (@ziV) (@zjG) (@ziW) (@zhP Bool) (@zhQ Bool (@zeo) (@dc6))); let zjW := (@zjH (@zjL) (@zjP)); let zjX := (@zX (@zjW)); let zjY := (@zV (@zjX)); let zjZ := (@zJ (@zjY) (@zbb)); let zka := (@zjU (@zjF) (@zjG) (@zjG) ((@zjI) :) (@zjM)); let zkb := (@zjD ((@zjK) :) (@zjO)); let zkc := (@zX (@zkb)); let zkd := (@zV (@zkc)); let zke := (@zJ (@zkd) (@zbb)); let zkf := (@zjg (@zjF) (@ziW) (@zjG) (@zjJ) (@zjN)); let zkg := (@zeO Bool (@zeo) (@dc6) (@ziZ) (@zjb)); let zkh := (@zci (@zkg)); let zki := (@zie (@zz)); let zkj := (@zki (@zei) (@zgK)); let zkk := (@zX (@zkj)); let zkl := (@zV (@zkk)); let zkm := (@zJ (@zkl) (@zbb)); let zkn := (@dc0 (@zJ (@zkj) (@zkm))); let zko := (@zdb Bool (@zz) (@dc6) (@ziY) (@zja)); let zkp := (@zbz (@zkj) (@zbn) (@zbn) (@dc5) (@zdG)); let zkq := (@dc0 (@zkj) (@zkm) (@zbn) (@zbn) (@zdG) (@dc0 (@zkl) (@zbb) (@zbn) (@zp) (@zbx (@zkk) (@zp) (@zbn) (@zby) (@zkp)) (@zbB))); let zkr := (@zdZ (@zk)); let zks := (@_root_.Sum.{0, 0} Unit (@zkr)); let zkt := (@zep (@zk) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zz)); let zku := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.sumCode Unit (@zkr) (@dc37) (@zkt)); let zkv := (@zdb (@zks) (@zz) (@zku) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.listView (@zj)) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listUncons (@zj) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals))); let zkw := (@zX (@zkv)); let zkx := (@zV (@zkw)); let zky := (@zJ (@zkx) (@zbb)); let zkz := (@dc0 (@zJ (@zkv) (@zky))); let zkA := (@dc7 (@zks)); let zkB := (@_root_.Sum.elim.{0, 0, 1} Unit (@zkr)); let zkC := (@(fun (_pt_v38 : Unit) => Bool.true)); let zkD := (@(fun (_pt_v39 : (@zkr)) => Bool.false)); let zkE := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.casesSum Unit (@zkr)); let zkF := (@dc12 Unit); let zkG := (@zkF Bool (@dc37) (@dc6) Bool.true); let zkH := (@dc12 (@zkr) Bool (@zkt) (@dc6) Bool.false); let zkI := (@zkA Bool (@zku) (@dc6) (@zkB Bool ((@zkC) :) ((@zkD) :)) (@zkE Bool (@dc37) (@zkt) (@dc6) ((@zkC) :) ((@zkD) :) (@zkG) (@zkH))); let zkJ := (@zbz (@zkv) (@zbn) (@zp) (@dc5) (@zfQ)); let zkK := (@dc0 (@zkv) (@zky) (@zp) (@zbn) (@zfQ) (@dc0 (@zkx) (@zbb) (@zbn) (@zp) (@zbx (@zkw) (@zp) (@zbn) (@zby) (@zkJ)) (@zbB))); let zkL := (@dc7 Unit); let zkM := (@zkL Bool (@dc37) (@dc6) ((@zkC) :)); let zkN := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.shared Unit); let zkO := (@zkM (@zkN Bool (@dc37) (@dc6) ((@zkC) :) (@zkG))); let zkP := (@dc7 (@zkr)); let zkQ := (@zkP Bool (@zkt) (@dc6) ((@zkD) :)); let zkR := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.shared (@zkr)); let zkS := (@zkQ (@zkR Bool (@zkt) (@dc6) ((@zkD) :) (@zkH))); let zkT := (@zkM (@zkG)); let zkU := (@ziO (@zkT)); let zkV := (@zfZ (@zga (@dc6 Bool.true)) (@zba)); let zkW := (@zkQ (@zkH)); let zkX := (@ziO (@zkW)); let zkY := (@zfZ (@zga (@dc6 Bool.false)) (@zba)); let zkZ := (@dc0 (@zch (@zkh)) (@zcm) (@zbn) (@zp) (@zbr (@zkh) (@zbn) (@zbn) (@zbu) (@zcn (@zkg) (@zp) (@zbn) (@zbv) (@zkn (@zbe (@zko) (@zkk)) (@zbn) (@zbn) (@zkq) (@dc2 (@zko) (@zkk) (@zbn) (@zbn) (@zkz (@zbe (@zkI) (@zkw)) (@zbn) (@zbn) (@zkK) (@dc2 (@zkI) (@zkw) (@zbn) (@zbn) (@dc0 (@zJ (@zkO) (@zkS)) (@zgA) (@zbn) (@zp) (@dc0 (@zkO) (@zkS) (@zbn) (@zbn) (@dc0 (@ziL (@zkU)) (@zU) (@zbn) (@zp) (@ziR (@zkU) (@zbn) (@zbn) (@ziS) (@ziT (@zkT) (@zp) (@zbn) (@ziU) (@zfY (@zT (@zkV)) (@zbn) (@zp) (@zgc) (@dc1 (@zkV))))) (@zby)) (@dc0 (@ziL (@zkX)) (@zU) (@zbn) (@zp) (@ziR (@zkX) (@zbn) (@zbn) (@ziS) (@ziT (@zkW) (@zp) (@zbn) (@ziU) (@zfY (@zT (@zkY)) (@zbn) (@zp) (@zgc) (@dc1 (@zkY))))) (@zby))) (@zfQ)) (@zkJ))) (@zkp))))) (@zdD)); let zla := (@zbz (@zkb) (@zbn) (@zbn) (@dc5) (@zkZ)); let zlb := (@dc0 (@zJ (@zkb) (@zke)) (@zbe (@zkf) (@zkc)) (@zbn) (@zbn) (@dc0 (@zkb) (@zke) (@zbn) (@zbn) (@zkZ) (@dc0 (@zkd) (@zbb) (@zbn) (@zp) (@zbx (@zkc) (@zp) (@zbn) (@zby) (@zla)) (@zbB))) (@dc2 (@zkf) (@zkc) (@zbn) (@zbn) (@zdE) (@zla))); let zlc := (@zbz (@zjW) (@zbn) (@zbn) (@dc5) (@zlb)); let zld := (@dc0 (@zJ (@zjW) (@zjZ)) (@zbe (@zka) (@zjX)) (@zbn) (@zbn) (@dc0 (@zjW) (@zjZ) (@zbn) (@zbn) (@zlb) (@dc0 (@zjY) (@zbb) (@zbn) (@zp) (@zbx (@zjX) (@zp) (@zbn) (@zby) (@zlc)) (@zbB))) (@dc2 (@zka) (@zjX) (@zbn) (@zbn) (@zis) (@zlc))); let zle := (@zbz (@zjQ) (@zbn) (@zbn) (@dc5) (@zld)); let zlf := (@zhj (@zbe (@zjE) (@zhg)) (@zbn) (@zbn) (@zht) (@dc2 (@zjE) (@zhg) (@zbn) (@zbn) (@dc0 (@zJ (@zjQ) (@zjT)) (@zbe (@zjV) (@zjR)) (@zbn) (@zbn) (@dc0 (@zjQ) (@zjT) (@zbn) (@zbn) (@zld) (@dc0 (@zjS) (@zbb) (@zbn) (@zp) (@zbx (@zjR) (@zp) (@zbn) (@zby) (@zle)) (@zbB))) (@dc2 (@zjV) (@zjR) (@zbn) (@zbn) (@zdE) (@zle))) (@zhs))); let zlg := (@zbz (@zjc) (@zbn) (@zbn) (@dc5) (@zlf)); let zlh := (@_root_.List.cons.{0} Bool); let zli := (@zlh Bool.false); let zlj := (@(fun (_pt_v41 : (@ziV)) => (@zlh (@zjk (@_pt_v41)) (@zli (@zeo (@zjl (@_pt_v41))))))); let zlk := (@zjg (@ziV) ((@(fun (_pt_v40 : (@ziV)) => (@zlh Bool.true (@zlh (@zjk (@_pt_v40)) (@zli (@zeo (@zjl (@_pt_v40)))))))) :) ((@zlj) :) (@_root_.id.{1} (@ziV)) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unprefix (@ziV) ((@zlj) :) Bool.true)); let zll := (@zX (@zlk)); let zlm := (@zV (@zll)); let zln := (@zJ (@zlm) (@zbb)); let zlo := (@zgk (@zdY) (@zdY)); let zlp := (@zlo (@zgu) (@zgu)); let zlq := (@zlo ((@zjs) :) (@zgu)); let zlr := (@(fun (_pt_v43 : (@zdY)) => (@zli (@zeo (@_pt_v43))))); let zls := (@zgw (@zdY) (@zdY) ((@zlr) :) (@zeo) (@zeo) (@zgu)); let zlt := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unprefix (@zdY) (@zeo) Bool.false); let zlu := (@zls ((@zjs) :) (@zjz) (@zlt)); let zlv := (@zls (@zgu) (@zgM) (@zlt)); let zlw := (@zjh ((@zlj) :) (@zeo) ((@(fun (_pt_v42 : (@ziV)) => (@(let zlx := (@zjk (@_pt_v42)); let zly := (@zjl (@_pt_v42)); (@zji (@zjj (@zlx) Bool.true) (@_root_.instDecidableEqBool (@zlx) Bool.true) (@zlp (@zly)) (@zlq (@zly))))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.chooseBit (@zdY) (@zdY) ((@zlr) :) (@zeo) (@zlq) (@zlp) (@zlu) (@zlv))); let zlz := (@zbz (@zlk) (@zbn) (@zp) (@dc5) (@zbB)); let zlA := (@zgi ((@zlr) :) (@zeo)); let zlB := (@zlA (@zlq)); let zlC := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.shared (@zdY) (@zdY) ((@zlr) :) (@zeo)); let zlD := (@zlB (@zlC (@zlq) (@zlu))); let zlE := (@zlA (@zlp)); let zlF := (@zlE (@zlC (@zlp) (@zlv))); let zlG := (@zlB (@zlu)); let zlH := (@ziO (@zlG)); let zlI := (@zlA (@zgu) (@zlt)); let zlJ := (@zX (@zlI)); let zlK := (@zV (@zlJ)); let zlL := (@zJ (@zlK) (@zbb)); let zlM := (@dc0 (@zJ (@zlI) (@zlL))); let zlN := (@zgj ((@zjs) :) (@zjz)); let zlO := (@zbz (@zlI) (@zbn) (@zp) (@dc5) (@zbB)); let zlP := (@dc0 (@zlI) (@zlL) (@zp) (@zbn) (@zbB) (@dc0 (@zlK) (@zbb) (@zbn) (@zp) (@zbx (@zlJ) (@zp) (@zbn) (@zby) (@zlO)) (@zbB))); let zlQ := (@zhk (@zdY) (@zhd) (@zeo) ((@(fun (_pt_v44 : (@zhb)) => (@zel (@zjn (@zhn (@_pt_v44))) (@zjr (@zhp (@_pt_v44)))))) :) (@zhq (@zk) (@zdY) (@zeo) (@zz) (@zeo) (@zjn) Nat (@dc43) (@zjr) (@zju) (@zjy))); let zlR := (@zha (@zk)); let zlS := (@(fun (_pt_v45 : (@zlR)) => (@zfi (@zjr (@zhm (@zk) (@_pt_v45))) (@zho (@zk) (@_pt_v45))))); let zlT := (@zdJ (@zdY)); let zlU := (@zfk (@zdY)); let zlV := (@(fun (_pt_v46 : (@zhb)) => (@zek (@zdY) (@zjn (@zhn (@_pt_v46))) (@zhp (@_pt_v46))))); let zlW := (@zhx (@zlT) (@zlR) (@zlU) ((@zlV) :)); let zlX := (@zhc (@zk) (@zeo) (@zz)); let zlY := (@zhH (@zk) (@zeo) (@dc43) (@zjr) (@zjy) (@zz)); let zlZ := (@zdL (@zdY) (@zz) (@zeo)); let zma := (@zfr (@zdY) (@zz) (@zeo)); let zmb := (@zhD (@zk) (@zdY) (@zeo) (@zz) (@zjn) (@zju) (@zeo)); let zmc := (@zhC (@zlT) (@zlR) (@zhd) (@zlZ) (@zlX) ((@zlV) :) (@zlU) (@zma) (@zmb)); let zmd := (@zhk (@zfe) (@zhd) (@zff) (@zhx (@zlR) (@zfe) ((@zlS) :) (@zlW)) (@zhC (@zlR) (@zfe) (@zhd) (@zlX) (@zff) (@zlW) ((@zlS) :) (@zlY) (@zmc))); let zme := (@zX (@zmd)); let zmf := (@zV (@zme)); let zmg := (@zJ (@zmf) (@zbb)); let zmh := (@zhk (@zlR) (@zhd) (@zlX) (@zlW) (@zmc)); let zmi := (@zX (@zmh)); let zmj := (@zV (@zmi)); let zmk := (@zJ (@zmj) (@zbb)); let zml := (@dc7 (@zlR) (@zfe) (@zlX) (@zff) ((@zlS) :) (@zlY)); let zmm := (@zhk (@zlT) (@zhd) (@zlZ) ((@zlV) :) (@zmb)); let zmn := (@zX (@zmm)); let zmo := (@zV (@zmn)); let zmp := (@zJ (@zmo) (@zbb)); let zmq := (@dc7 (@zlT) (@zlR) (@zlZ) (@zlX) (@zlU) (@zma)); let zmr := (@zki (@zjn) (@zju)); let zms := (@zci (@zmr)); let zmt := (@zfN (@zjm) (@zjt)); let zmu := (@_root_.List.nil.{0} (@zj)); let zmv := (@(fun (_pt_v47 : Unit) => (@zmu))); let zmw := (@zeb (@zk)); let zmx := (@zkF (@zk) (@dc37) (@zz) (@zmu)); let zmy := (@zer (@zk) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zz)); let zmz := (@zkA (@zk) (@zku) (@zz) (@zkB (@zk) ((@zmv) :) (@zmw)) (@zkE (@zk) (@dc37) (@zkt) (@zz) ((@zmv) :) (@zmw) (@zmx) (@zmy))); let zmA := (@zkL (@zk) (@dc37) (@zz) ((@zmv) :)); let zmB := (@zmA (@zkN (@zk) (@dc37) (@zz) ((@zmv) :) (@zmx))); let zmC := (@zkP (@zk) (@zkt) (@zz) (@zmw)); let zmD := (@zmC (@zkR (@zk) (@zkt) (@zz) (@zmw) (@zmy))); let zmE := (@zmA (@zmx)); let zmF := (@ziO (@zmE)); let zmG := (@zfZ (@zga (@zz (@zmu))) (@zba)); let zmH := (@zmC (@zmy)); let zmI := (@ziO (@zmH)); let zmJ := (@zdJ (@zj)); let zmK := (@zdL (@zj) (@zz) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals)); let zmL := (@_root_.Prod.swap.{0, 0} (@zj)); let zmM := (@dc33 (@zj)); let zmN := (@zkP (@zmJ) (@zkt) (@zmK) (@zmL (@zk)) (@zmM (@zk) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zz))); let zmO := (@zX (@zmN)); let zmP := (@zV (@zmO)); let zmQ := (@zJ (@zmP) (@zbb)); let zmR := (@dc7 (@zmJ) (@zk) (@zmK) (@zz) (@zdR (@zj)) (@zdS (@zj) (@zz) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals))); let zmS := (@zbz (@zmN) (@zbn) (@zbn) (@dc5) (@zdE)); let zmT := (@dc0 (@zch (@zms)) (@zcm) (@zbn) (@zp) (@zbr (@zms) (@zbn) (@zbn) (@zbu) (@zcn (@zmr) (@zp) (@zbn) (@zbv) (@zkn (@zbe (@zmt) (@zkk)) (@zbn) (@zbn) (@zkq) (@dc2 (@zmt) (@zkk) (@zbn) (@zbn) (@zkz (@zbe (@zmz) (@zkw)) (@zbn) (@zbn) (@zkK) (@dc2 (@zmz) (@zkw) (@zbn) (@zbn) (@dc0 (@zJ (@zmB) (@zmD)) (@zgA) (@zbn) (@zp) (@dc0 (@zmB) (@zmD) (@zbn) (@zbn) (@dc0 (@ziL (@zmF)) (@zU) (@zbn) (@zp) (@ziR (@zmF) (@zbn) (@zbn) (@ziS) (@ziT (@zmE) (@zp) (@zbn) (@ziU) (@zfY (@zT (@zmG)) (@zbn) (@zp) (@zgc) (@dc1 (@zmG))))) (@zby)) (@dc0 (@ziL (@zmI)) (@zU) (@zbn) (@zp) (@ziR (@zmI) (@zbn) (@zbn) (@ziS) (@ziT (@zmH) (@zp) (@zbn) (@ziU) (@dc0 (@zJ (@zmN) (@zmQ)) (@zbe (@zmR) (@zmO)) (@zbn) (@zbn) (@dc0 (@zmN) (@zmQ) (@zbn) (@zbn) (@zdE) (@dc0 (@zmP) (@zbb) (@zbn) (@zp) (@zbx (@zmO) (@zp) (@zbn) (@zby) (@zmS)) (@zbB))) (@dc2 (@zmR) (@zmO) (@zbn) (@zbn) (@zdG) (@zmS))))) (@zby))) (@zfQ)) (@zkJ))) (@zkp))))) (@zdD)); let zmU := (@zbz (@zmm) (@zbn) (@zbn) (@dc5) (@zmT)); let zmV := (@dc0 (@zJ (@zmm) (@zmp)) (@zbe (@zmq) (@zmn)) (@zbn) (@zbn) (@dc0 (@zmm) (@zmp) (@zbn) (@zbn) (@zmT) (@dc0 (@zmo) (@zbb) (@zbn) (@zp) (@zbx (@zmn) (@zp) (@zbn) (@zby) (@zmU)) (@zbB))) (@dc2 (@zmq) (@zmn) (@zbn) (@zbn) (@zdE) (@zmU))); let zmW := (@zbz (@zmh) (@zbn) (@zbn) (@dc5) (@zmV)); let zmX := (@zeQ (@zjr) (@zjy)); let zmY := (@zci (@zmX)); let zmZ := (@zeO (@zea) (@zeo) (@zeq) ((@zjq) :) (@zjx)); let zna := (@zX (@zmZ)); let znb := (@zV (@zna)); let znc := (@zJ (@znb) (@zbb)); let znd := (@dc7 (@zea)); let zne := (@znd Nat (@zeq) (@dc43)); let znf := (@zne (@zed) (@zet)); let zng := (@zhk (@zea) (@zhd) (@zeq) ((@(fun (_pt_v48 : (@zhb)) => (@zef (@zjp (@zhn (@_pt_v48))) (@zeh (@zhp (@_pt_v48)))))) :) (@zhq (@zj) (@zdY) (@zeo) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zeo) (@zjp) Nat (@dc43) (@zeh) (@zjw) (@zgS))); let znh := (@zb (@zj)); let zni := (@zu (@zj) (@dc43) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals)); let znj := (@zha (@zj)); let znk := (@(fun (_pt_v49 : (@znj)) => (@zh (@zj) (@zeh (@zhm (@zj) (@_pt_v49))) (@zho (@zj) (@_pt_v49))))); let znl := (@zdZ (@zdY)); let znm := (@zmL (@zdY)); let znn := (@(fun (_pt_v50 : (@zhb)) => (@zee (@zdY) (@zjp (@zhn (@_pt_v50))) (@zhp (@_pt_v50))))); let zno := (@zhx (@znl) (@znj) (@znm) ((@znn) :)); let znp := (@zhc (@zj) (@zeo) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals)); let znq := (@zhH (@zj) (@zeo) (@dc43) (@zeh) (@zgS) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals)); let znr := (@zep (@zdY) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zeo)); let zns := (@zmM (@zdY) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zeo)); let znt := (@zhD (@zj) (@zdY) (@zeo) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zjp) (@zjw) (@zeo)); let znu := (@zhC (@znl) (@znj) (@zhd) (@znr) (@znp) ((@znn) :) (@znm) (@zns) (@znt)); let znv := (@zhk (@znh) (@zhd) (@zni) (@zhx (@znj) (@znh) ((@znk) :) (@zno)) (@zhC (@znj) (@znh) (@zhd) (@znp) (@zni) (@zno) ((@znk) :) (@znq) (@znu))); let znw := (@zX (@znv)); let znx := (@zV (@znw)); let zny := (@zJ (@znx) (@zbb)); let znz := (@dc7 (@znh)); let znA := (@znz (@zea) (@zni) (@zeq) (@zcv (@zj)) (@zcC (@zj) (@dc43) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals))); let znB := (@zhk (@znj) (@zhd) (@znp) (@zno) (@znu)); let znC := (@zX (@znB)); let znD := (@zV (@znC)); let znE := (@zJ (@znD) (@zbb)); let znF := (@dc7 (@znj) (@znh) (@znp) (@zni) ((@znk) :) (@znq)); let znG := (@zhk (@znl) (@zhd) (@znr) ((@znn) :) (@znt)); let znH := (@zX (@znG)); let znI := (@zV (@znH)); let znJ := (@zJ (@znI) (@zbb)); let znK := (@dc7 (@znl) (@znj) (@znr) (@znp) (@znm) (@zns)); let znL := (@zeO (@zj) (@zeo) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zjp) (@zjw)); let znM := (@zci (@znL)); let znN := (@zdb (@zj) (@zz) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) ((@zjo) :) (@zjv)); let znO := (@(fun (_pt_v51 : Unit) => (@zA))); let znP := (@_root_.Prod.fst.{0, 0} (@zj) (@zk)); let znQ := (@zkF (@zj) (@dc37) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zA)); let znR := (@dc14 (@zj) (@zk) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zz)); let znS := (@zkA (@zj) (@zku) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@zkB (@zj) ((@znO) :) (@znP)) (@zkE (@zj) (@dc37) (@zkt) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) ((@znO) :) (@znP) (@znQ) (@znR))); let znT := (@zkL (@zj) (@dc37) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) ((@znO) :)); let znU := (@znT (@zkN (@zj) (@dc37) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) ((@znO) :) (@znQ))); let znV := (@zkP (@zj) (@zkt) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@znP)); let znW := (@znV (@zkR (@zj) (@zkt) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@znP) (@znR))); let znX := (@znT (@znQ)); let znY := (@ziO (@znX)); let znZ := (@zfZ (@zga (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals (@zA))) (@zba)); let zoa := (@znV (@znR)); let zob := (@ziO (@zoa)); let zoc := (@dc0 (@zch (@znM)) (@zcm) (@zbn) (@zp) (@zbr (@znM) (@zbn) (@zbn) (@zbu) (@zcn (@znL) (@zp) (@zbn) (@zbv) (@zkn (@zbe (@znN) (@zkk)) (@zbn) (@zbn) (@zkq) (@dc2 (@znN) (@zkk) (@zbn) (@zbn) (@zkz (@zbe (@znS) (@zkw)) (@zbn) (@zbn) (@zkK) (@dc2 (@znS) (@zkw) (@zbn) (@zbn) (@dc0 (@zJ (@znU) (@znW)) (@zgA) (@zbn) (@zp) (@dc0 (@znU) (@znW) (@zbn) (@zbn) (@dc0 (@ziL (@znY)) (@zU) (@zbn) (@zp) (@ziR (@znY) (@zbn) (@zbn) (@ziS) (@ziT (@znX) (@zp) (@zbn) (@ziU) (@zfY (@zT (@znZ)) (@zbn) (@zp) (@zgc) (@dc1 (@znZ))))) (@zby)) (@dc0 (@ziL (@zob)) (@zU) (@zbn) (@zp) (@ziR (@zob) (@zbn) (@zbn) (@ziS) (@ziT (@zoa) (@zp) (@zbn) (@ziU) (@zdG))) (@zby))) (@zfQ)) (@zkJ))) (@zkp))))) (@zdD)); let zod := (@zbz (@znG) (@zbn) (@zbn) (@dc5) (@zoc)); let zoe := (@dc0 (@zJ (@znG) (@znJ)) (@zbe (@znK) (@znH)) (@zbn) (@zbn) (@dc0 (@znG) (@znJ) (@zbn) (@zbn) (@zoc) (@dc0 (@znI) (@zbb) (@zbn) (@zp) (@zbx (@znH) (@zp) (@zbn) (@zby) (@zod)) (@zbB))) (@dc2 (@znK) (@znH) (@zbn) (@zbn) (@zdE) (@zod))); let zof := (@zbz (@znB) (@zbn) (@zbn) (@dc5) (@zoe)); let zog := (@zci (@zgT)); let zoh := (@zeO (@zfe) (@zeo) (@zff) (@zfk Nat) (@zfr Nat (@zz) (@dc43))); let zoi := (@zX (@zoh)); let zoj := (@zV (@zoi)); let zok := (@zJ (@zoj) (@zbb)); let zol := (@dc14 Nat); let zom := (@zfz Nat (@zff) (@dc43) (@zgn (@zk)) (@zol (@zk) (@dc43) (@zz))); let zon := (@zbz (@zoh) (@zbn) (@zbn) (@dc5) (@zdE)); let zoo := (@dc0 (@zJ (@zoh) (@zok)) (@zbe (@zom) (@zoi)) (@zbn) (@zbn) (@dc0 (@zoh) (@zok) (@zbn) (@zbn) (@zdE) (@dc0 (@zoj) (@zbb) (@zbn) (@zp) (@zbx (@zoi) (@zp) (@zbn) (@zby) (@zon)) (@zbB))) (@dc2 (@zom) (@zoi) (@zbn) (@zbn) (@zdG) (@zon))); let zop := (@dc0 (@zJ (@znB) (@znE)) (@zbe (@znF) (@znC)) (@zbn) (@zbn) (@dc0 (@znB) (@znE) (@zbn) (@zbn) (@zoe) (@dc0 (@znD) (@zbb) (@zbn) (@zp) (@zbx (@znC) (@zp) (@zbn) (@zby) (@zof)) (@zbB))) (@dc2 (@znF) (@znC) (@zbn) (@zbn) (@dc0 (@zch (@zog)) (@zcm) (@zbn) (@zp) (@zbr (@zog) (@zbn) (@zbn) (@zbu) (@zcn (@zgT) (@zp) (@zbn) (@zbv) (@zoo))) (@zdD)) (@zof))); let zoq := (@zbz (@znv) (@zbn) (@zbn) (@dc5) (@zop)); let zor := (@zhj (@zbe (@zng) (@zhg)) (@zbn) (@zbn) (@zht) (@dc2 (@zng) (@zhg) (@zbn) (@zbn) (@dc0 (@zJ (@znv) (@zny)) (@zbe (@znA) (@znw)) (@zbn) (@zbn) (@dc0 (@znv) (@zny) (@zbn) (@zbn) (@zop) (@dc0 (@znx) (@zbb) (@zbn) (@zp) (@zbx (@znw) (@zp) (@zbn) (@zby) (@zoq)) (@zbB))) (@dc2 (@znA) (@znw) (@zbn) (@zbn) (@zdE) (@zoq))) (@zhs))); let zos := (@zbz (@zmZ) (@zbn) (@zbn) (@dc5) (@zor)); let zot := (@zne (@zec) (@zes)); let zou := (@zX (@zot)); let zov := (@zV (@zou)); let zow := (@zJ (@zov) (@zbb)); let zox := (@zeG (@dc43)); let zoy := (@zox (@_root_.Nat.succ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unarySuccessor)); let zoz := (@znd (@znh) (@zeq) (@zni) (@zmL Nat) (@zmM Nat (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals) (@dc43))); let zoA := (@zX (@zoz)); let zoB := (@zV (@zoA)); let zoC := (@zJ (@zoB) (@zbb)); let zoD := (@znz Nat (@zni) (@dc43) (@zgn (@zj)) (@zol (@zj) (@dc43) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.naturals))); let zoE := (@zbz (@zoz) (@zbn) (@zbn) (@dc5) (@zdE)); let zoF := (@dc0 (@zJ (@zoz) (@zoC)) (@zbe (@zoD) (@zoA)) (@zbn) (@zbn) (@dc0 (@zoz) (@zoC) (@zbn) (@zbn) (@zdE) (@dc0 (@zoB) (@zbb) (@zbn) (@zp) (@zbx (@zoA) (@zp) (@zbn) (@zby) (@zoE)) (@zbB))) (@dc2 (@zoD) (@zoA) (@zbn) (@zbn) (@zdG) (@zoE))); let zoG := (@zbz (@zot) (@zbn) (@zbn) (@dc5) (@zoF)); let zoH := (@dc0 (@zJ (@zmh) (@zmk)) (@zbe (@zml) (@zmi)) (@zbn) (@zbn) (@dc0 (@zmh) (@zmk) (@zbn) (@zbn) (@zmV) (@dc0 (@zmj) (@zbb) (@zbn) (@zp) (@zbx (@zmi) (@zp) (@zbn) (@zby) (@zmW)) (@zbB))) (@dc2 (@zml) (@zmi) (@zbn) (@zbn) (@dc0 (@zch (@zmY)) (@zcm) (@zbn) (@zp) (@zbr (@zmY) (@zbn) (@zbn) (@zbu) (@zcn (@zmX) (@zp) (@zbn) (@zbv) (@dc0 (@zJ (@zmZ) (@znc)) (@zbe (@znf) (@zna)) (@zbn) (@zbn) (@dc0 (@zmZ) (@znc) (@zbn) (@zbn) (@zor) (@dc0 (@znb) (@zbb) (@zbn) (@zp) (@zbx (@zna) (@zp) (@zbn) (@zby) (@zos)) (@zbB))) (@dc2 (@znf) (@zna) (@zbn) (@zbn) (@dc0 (@zJ (@zot) (@zow)) (@zbe (@zoy) (@zou)) (@zbn) (@zp) (@dc0 (@zot) (@zow) (@zbn) (@zbn) (@zoF) (@dc0 (@zov) (@zbb) (@zbn) (@zp) (@zbx (@zou) (@zp) (@zbn) (@zby) (@zoG)) (@zbB))) (@dc2 (@zoy) (@zou) (@zp) (@zbn) (@zfQ) (@zoG))) (@zos))))) (@zdD)) (@zmW))); let zoI := (@zbz (@zmd) (@zbn) (@zbn) (@dc5) (@zoH)); let zoJ := (@zlE (@zlv)); let zoK := (@ziO (@zoJ)); let zoL := (@dc1 (@ziF)); let zoM := (@dc0 (@zJ (@zgU) (@zgX)) (@zbe (@zgZ) (@zgV)) (@zbn) (@zba) (@dc0 (@zgU) (@zgX) (@zbn) (@zbn) (@ziv) (@dc0 (@zgW) (@zbb) (@zbn) (@zp) (@zbx (@zgV) (@zp) (@zbn) (@zby) (@ziw)) (@zbB))) (@dc2 (@zgZ) (@zgV) (@zba) (@zbn) (@dc0 (@ziy (@ziE)) (@ziG) (@zba) (@zp) (@ziH (@ziE) (@zbn) (@zba) (@ziI) (@ziJ (@ziD) (@zbn) (@zbn) (@dc5) (@dc0 (@ziC) (@zgA) (@zbn) (@zp) (@dc2 (@ziB) (@zgC) (@zbn) (@zbn) (@dc0 (@ziL (@ziQ)) (@zU) (@zbn) (@zp) (@ziR (@ziQ) (@zbn) (@zbn) (@ziS) (@ziT (@ziP) (@zp) (@zbn) (@ziU) (@dc0 (@zJ (@zjc) (@zjf)) (@zbe (@zjA) (@zjd)) (@zbn) (@zbn) (@dc0 (@zjc) (@zjf) (@zbn) (@zbn) (@zlf) (@dc0 (@zje) (@zbb) (@zbn) (@zp) (@zbx (@zjd) (@zp) (@zbn) (@zby) (@zlg)) (@zbB))) (@dc2 (@zjA) (@zjd) (@zbn) (@zbn) (@dc0 (@zJ (@zlk) (@zln)) (@zbe (@zlw) (@zll)) (@zbn) (@zbn) (@dc0 (@zlk) (@zln) (@zp) (@zbn) (@zbB) (@dc0 (@zlm) (@zbb) (@zbn) (@zp) (@zbx (@zll) (@zp) (@zbn) (@zby) (@zlz)) (@zbB))) (@dc2 (@zlw) (@zll) (@zbn) (@zbn) (@dc0 (@zJ (@zlD) (@zlF)) (@zgA) (@zbn) (@zp) (@dc0 (@zlD) (@zlF) (@zbn) (@zbn) (@dc0 (@ziL (@zlH)) (@zU) (@zbn) (@zp) (@ziR (@zlH) (@zbn) (@zbn) (@ziS) (@ziT (@zlG) (@zp) (@zbn) (@ziU) (@zlM (@zbe (@zlN) (@zlJ)) (@zbn) (@zbn) (@zlP) (@dc2 (@zlN) (@zlJ) (@zbn) (@zbn) (@zhj (@zbe (@zlQ) (@zhg)) (@zbn) (@zbn) (@zht) (@dc2 (@zlQ) (@zhg) (@zbn) (@zbn) (@dc0 (@zJ (@zmd) (@zmg)) (@zfB (@zme)) (@zbn) (@zbn) (@dc0 (@zmd) (@zmg) (@zbn) (@zbn) (@zoH) (@dc0 (@zmf) (@zbb) (@zbn) (@zp) (@zbx (@zme) (@zp) (@zbn) (@zby) (@zoI)) (@zbB))) (@zgf (@zme) (@zbn) (@zbn) (@zdE) (@zoI))) (@zhs))) (@zlO))))) (@zby)) (@dc0 (@ziL (@zoK)) (@zU) (@zbn) (@zp) (@ziR (@zoK) (@zbn) (@zbn) (@ziS) (@ziT (@zoJ) (@zp) (@zbn) (@ziU) (@zlM (@zbe (@ziq) (@zlJ)) (@zbn) (@zp) (@zlP) (@dc2 (@ziq) (@zlJ) (@zp) (@zbn) (@zfQ) (@zlO))))) (@zby))) (@zfQ)) (@zlz))) (@zlg))))) (@zby)) (@dc0 (@zgB) (@zW) (@zbn) (@zbn) (@zil) (@dc5))) (@zfQ)))) (@zoL)) (@ziw))); let zoN := (@zbz (@zgO) (@zbn) (@zba) (@dc5) (@zoM)); let zoO := (@dc0 (@zJ (@zeK) (@zeN)) (@zbe (@zeR) (@zeL)) (@zbn) (@zba) (@dc0 (@zeK) (@zeN) (@zbn) (@zbn) (@zgg) (@dc0 (@zeM) (@zbb) (@zbn) (@zp) (@zbx (@zeL) (@zp) (@zbn) (@zby) (@zgh)) (@zbB))) (@dc2 (@zeR) (@zeL) (@zba) (@zbn) (@dc0 (@zJ (@zgO) (@zgR)) (@zbe (@zgT) (@zgP)) (@zba) (@zba) (@dc0 (@zgO) (@zgR) (@zba) (@zba) (@zoM) (@dc0 (@zgQ) (@zbb) (@zba) (@zp) (@zbx (@zgP) (@zp) (@zba) (@zby) (@zoN)) (@zbB))) (@dc2 (@zgT) (@zgP) (@zbn) (@zba) (@zoo) (@zoN))) (@zgh))); let zoP := (@zbz (@zeA) (@zbn) (@zba) (@dc5) (@zoO)); let zoQ := (@zeE (@zc) (@dc43)); let zoR := (@zv ((@zgx) :) Nat.bits); let zoS := (@(fun (_pt_v53 : Nat) => (@zp))); let zoT := (@dc16 Nat (@dc43)); let zoU := (@dc12 Nat Nat (@dc43) Nat.bits (@zp)); let zoV := (@zoQ (@zoR) ((@(fun (_pt_v52 : Nat) => (@zn (@zeI (@_pt_v52)) (@zp)))) :) (@dc27 Nat Nat Nat (@dc43) (@dc43) Nat.bits (@zeI) ((@zoS) :) (@zoT) (@zoU))); let zoW := (@zX (@zoV)); let zoX := (@zV (@zoW)); let zoY := (@zJ (@zoX) (@zbb)); let zoZ := (@dc7 (@zc)); let zpa := (@zgn Nat); let zpb := (@zgo Nat); let zpc := (@zX (@zgA)); let zpd := (@zoZ Nat (@zoR) Nat.bits ((@(fun (_pt_v54 : (@zc)) => (@_root_.Nat.iterate.{1} Nat (@_root_.Nat.succ) (@zpa (@_pt_v54)) (@zpb (@_pt_v54))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.iterate Nat Nat.bits (@_root_.Nat.succ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.successor) (@zpc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unaryToBits._proof_2))); let zpe := (@zv (@dc43)); let zpf := (@zpe (@dc43)); let zpg := (@zoQ (@zpf) ((@(fun (_pt_v55 : Nat) => (@zn (@_pt_v55) (@_pt_v55)))) :) (@dc13 Nat (@dc43))); let zph := (@zX (@zpg)); let zpi := (@zV (@zph)); let zpj := (@zJ (@zpi) (@zbb)); let zpk := (@zoZ (@zc)); let zpl := (@zpk (@zpf)); let zpm := (@zpe Nat.bits); let zpn := (@zpl (@zpm) ((@(fun (_pt_v56 : (@zc)) => (@zn (@zeI (@zpa (@_pt_v56))) (@zoS (@zpb (@_pt_v56)))))) :) (@dc28 Nat Nat Nat (@dc43) (@dc43) (@dc43) (@zeI) Nat Nat.bits ((@zoS) :) (@zoT) (@zoU))); let zpo := (@zbz (@zpg) (@zbn) (@zbn) (@dc5) (@zbw)); let zpp := (@zw (@dc43)); let zpq := (@zpl (@zpp)); let zpr := (@_root_.Function.comp.{1, 1, 1} (@zc) (@zc) (@zc)); let zps := (@(fun (_pt_v57 : (@zc)) => (@zn (@zoS (@zpa (@_pt_v57))) (@zpb (@_pt_v57))))); let zpt := (@zcv Nat); let zpu := (@(fun (_pt_v58 : (@zc)) => (@zn (@zeI (@zpa (@_pt_v58))) (@zpb (@_pt_v58))))); let zpv := (@zpr (@zpt) ((@zpu) :)); let zpw := (@dc11 (@zc) (@zc) (@zc) (@zpf) (@zpf)); let zpx := (@dc19 Nat Nat Nat (@dc43)); let zpy := (@zpx Nat.bits ((@zoS) :) (@zoU) (@dc43)); let zpz := (@zcC Nat); let zpA := (@zpz (@dc43) (@dc43)); let zpB := (@zpx (@dc43) (@zeI) (@zoT) (@dc43)); let zpC := (@zpw (@zpf) ((@zpu) :) (@zpt) (@zpA) (@zpB)); let zpD := (@zpq (@zpr ((@zps) :) (@zpv)) (@zpw (@zpp) (@zpv) ((@zps) :) (@zpy) (@zpC))); let zpE := (@zX (@zpD)); let zpF := (@zV (@zpE)); let zpG := (@zJ (@zpF) (@zbb)); let zpH := (@zpk (@zpp) (@zpm) (@zpt) (@zpz Nat.bits (@dc43))); let zpI := (@zpl (@zpf)); let zpJ := (@zpI (@zpv) (@zpC)); let zpK := (@zX (@zpJ)); let zpL := (@zV (@zpK)); let zpM := (@zJ (@zpL) (@zbb)); let zpN := (@zpq ((@zps) :) (@zpy)); let zpO := (@zpI ((@zpu) :) (@zpB)); let zpP := (@zX (@zpO)); let zpQ := (@zV (@zpP)); let zpR := (@zJ (@zpQ) (@zbb)); let zpS := (@zpI (@zpt) (@zpA)); let zpT := (@zox (@zeI) (@zoT)); let zpU := (@zci (@zpT)); let zpV := (@dc0 (@zch (@zpU)) (@zcm) (@zbn) (@zp) (@zbr (@zpU) (@zbn) (@zp) (@zbu) (@zcn (@zpT) (@zp) (@zp) (@zbv) (@zfQ))) (@zdD)); let zpW := (@zbz (@zpO) (@zbn) (@zbn) (@dc5) (@zpV)); let zpX := (@dc0 (@zJ (@zpO) (@zpR)) (@zbe (@zpS) (@zpP)) (@zbn) (@zbn) (@dc0 (@zpO) (@zpR) (@zbn) (@zbn) (@zpV) (@dc0 (@zpQ) (@zbb) (@zbn) (@zp) (@zbx (@zpP) (@zp) (@zbn) (@zby) (@zpW)) (@zbB))) (@dc2 (@zpS) (@zpP) (@zbn) (@zbn) (@zdE) (@zpW))); let zpY := (@zbz (@zpJ) (@zbn) (@zbn) (@dc5) (@zpX)); let zpZ := (@zeH ((@zoS) :) (@zoU)); let zqa := (@zci (@zpZ)); let zqb := (@zfZ (@zga (@_root_.Nat.bits (@zp))) (@zba)); let zqc := (@dc0 (@zJ (@zpJ) (@zpM)) (@zbe (@zpN) (@zpK)) (@zbn) (@zbn) (@dc0 (@zpJ) (@zpM) (@zbn) (@zbn) (@zpX) (@dc0 (@zpL) (@zbb) (@zbn) (@zp) (@zbx (@zpK) (@zp) (@zbn) (@zby) (@zpY)) (@zbB))) (@dc2 (@zpN) (@zpK) (@zbn) (@zbn) (@dc0 (@zch (@zqa)) (@zcm) (@zbn) (@zp) (@zbr (@zqa) (@zbn) (@zbn) (@zbu) (@zcn (@zpZ) (@zp) (@zbn) (@zbv) (@zfY (@zT (@zqb)) (@zbn) (@zp) (@zgc) (@dc1 (@zqb))))) (@zdD)) (@zpY))); let zqd := (@zbz (@zpD) (@zbn) (@zbn) (@dc5) (@zqc)); let zqe := (@dc0 (@zJ (@zpg) (@zpj)) (@zbe (@zpn) (@zph)) (@zbn) (@zbn) (@dc0 (@zpg) (@zpj) (@zbn) (@zbn) (@zbw) (@dc0 (@zpi) (@zbb) (@zbn) (@zp) (@zbx (@zph) (@zp) (@zbn) (@zby) (@zpo)) (@zbB))) (@dc2 (@zpn) (@zph) (@zbn) (@zbn) (@dc0 (@zJ (@zpD) (@zpG)) (@zbe (@zpH) (@zpE)) (@zbn) (@zbn) (@dc0 (@zpD) (@zpG) (@zbn) (@zbn) (@zqc) (@dc0 (@zpF) (@zbb) (@zbn) (@zp) (@zbx (@zpE) (@zp) (@zbn) (@zby) (@zqd)) (@zbB))) (@dc2 (@zpH) (@zpE) (@zbn) (@zbn) (@zdE) (@zqd))) (@zpo))); let zqf := (@zbz (@zoV) (@zbn) (@zbn) (@dc5) (@zqe)); let zqg := (@zeF Nat.bits Nat.bits (@_root_.Nat.succ)); let zqh := (@zqg (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.inplace Nat Nat.bits (@_root_.Nat.succ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.successor))); let zqi := (@zbe (@zqh) (@zpc)); let zqj := (@zJ (@zqi) (@zgA)); let zqk := (@ziz (@zqj)); let zql := (@zqg (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.successor)); let zqm := (@ziO (@zql)); let zqn := (@zo (nat_lit 6) (@_root_.instOfNatNat (nat_lit 6))); let zqo := (@zT (@zqn)); let zqp := (@dc1 (@zqn)); let zqq := (@dc0 (@zch (@zcW)) (@zcm) (@zG) (@zp) (@zbr (@zcW) (@zbn) (@zG) (@zbu) (@zcn (@zcV) (@zp) (@zG) (@zbv) (@dc0 (@zJ (@zcX) (@zda)) (@zbe (@zde) (@zcY)) (@zbn) (@zG) (@dc0 (@zcX) (@zda) (@zbn) (@zbn) (@zdV) (@dc0 (@zcZ) (@zbb) (@zbn) (@zp) (@zbx (@zcY) (@zp) (@zbn) (@zby) (@zdW)) (@zbB))) (@dc2 (@zde) (@zcY) (@zG) (@zbn) (@dc0 (@zJ (@zeA) (@zeD)) (@zbe (@zeJ) (@zeB)) (@zba) (@zG) (@dc0 (@zeA) (@zeD) (@zba) (@zba) (@zoO) (@dc0 (@zeC) (@zbb) (@zba) (@zp) (@zbx (@zeB) (@zp) (@zba) (@zby) (@zoP)) (@zbB))) (@dc2 (@zeJ) (@zeB) (@zba) (@zba) (@dc0 (@zJ (@zoV) (@zoY)) (@zbe (@zpd) (@zoW)) (@zbn) (@zba) (@dc0 (@zoV) (@zoY) (@zbn) (@zbn) (@zqe) (@dc0 (@zoX) (@zbb) (@zbn) (@zp) (@zbx (@zoW) (@zp) (@zbn) (@zby) (@zqf)) (@zbB))) (@dc2 (@zpd) (@zoW) (@zba) (@zbn) (@dc0 (@ziy (@zqk)) (@ziG) (@zba) (@zp) (@ziH (@zqk) (@zbn) (@zba) (@ziI) (@ziJ (@zqj) (@zbn) (@zbn) (@dc5) (@dc0 (@zqi) (@zgA) (@zbn) (@zp) (@dc2 (@zqh) (@zpc) (@zbn) (@zbn) (@dc0 (@ziL (@zqm)) (@zU) (@zbn) (@zp) (@ziR (@zqm) (@zbn) (@zbn) (@ziS) (@ziT (@zql) (@zp) (@zbn) (@ziU) (@dc0 (@zQ (@zqo) (@zW)) (@zqo) (@zbn) (@zp) (@dc3 (@zqo) (@zW) (@zp) (@zbn) (@zqp) (@dc5)) (@zqp)))) (@zby)) (@zbz (@zgA) (@zbn) (@zp) (@dc5) (@zfQ))) (@zfQ)))) (@zoL)) (@zqf))) (@zoP))) (@zdW))))) (@zdD)); let zqr := (@zbz (@zcQ) (@zbn) (@zG) (@dc5) (@zqq)); let zqs := (@dc0 (@zJ (@zcQ) (@zcT)) (@zbe (@zcU) (@zcR)) (@zG) (@zG) (@dc0 (@zcQ) (@zcT) (@zG) (@zG) (@zqq) (@dc0 (@zcS) (@zbb) (@zG) (@zp) (@zbx (@zcR) (@zp) (@zG) (@zby) (@zqr)) (@zbB))) (@dc2 (@zcU) (@zcR) (@zbn) (@zG) (@zdE) (@zqr))); let zqt := (@zbz (@zcL) (@zbn) (@zG) (@dc5) (@zqs)); let zqu := (@za (@zc) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@zx) ((@zy) :) (@zD)); let zqv := (@zci (@zqu)); let zqw := (@zfZ (@zga (@zx (@zq))) (@zba)); let zqx := (@dc0 (@zJ (@zcL) (@zcO)) (@zbe (@zcP) (@zcM)) (@zG) (@zG) (@dc0 (@zcL) (@zcO) (@zG) (@zG) (@zqs) (@dc0 (@zcN) (@zbb) (@zG) (@zp) (@zbx (@zcM) (@zp) (@zG) (@zby) (@zqt)) (@zbB))) (@dc2 (@zcP) (@zcM) (@zbn) (@zG) (@dc0 (@zch (@zqv)) (@zcm) (@zbn) (@zp) (@zbr (@zqv) (@zbn) (@zbn) (@zbu) (@zcn (@zqu) (@zp) (@zbn) (@zbv) (@zfY (@zT (@zqw)) (@zbn) (@zp) (@zgc) (@dc1 (@zqw))))) (@zdD)) (@zqt))); let zqy := (@zbz (@zcG) (@zbn) (@zG) (@dc5) (@zqx)); let zqz := (@dc0 (@zch (@zck)) (@zcm) (@zG) (@zp) (@zbr (@zck) (@zbn) (@zG) (@zbu) (@zcn (@zcj) (@zp) (@zG) (@zbv) (@zbd (@zbe (@zcp) (@zY)) (@zbn) (@zG) (@zbC) (@dc2 (@zcp) (@zY) (@zG) (@zbn) (@dc0 (@zJ (@zcG) (@zcJ)) (@zbe (@zcK) (@zcH)) (@zG) (@zG) (@dc0 (@zcG) (@zcJ) (@zG) (@zG) (@zqx) (@dc0 (@zcI) (@zbb) (@zG) (@zp) (@zbx (@zcH) (@zp) (@zG) (@zby) (@zqy)) (@zbB))) (@dc2 (@zcK) (@zcH) (@zbn) (@zG) (@zdE) (@zqy))) (@zbA))))) (@zdD)); let zqA := (@zbz (@zcc) (@zbn) (@zG) (@dc5) (@zqz)); let zqB := (@dc0 (@zJ (@zcc) (@zcf)) (@zbe (@zcg) (@zcd)) (@zG) (@zG) (@dc0 (@zcc) (@zcf) (@zG) (@zG) (@zqz) (@dc0 (@zce) (@zbb) (@zG) (@zp) (@zbx (@zcd) (@zp) (@zG) (@zby) (@zqA)) (@zbB))) (@dc2 (@zcg) (@zcd) (@zbn) (@zG) (@zdE) (@zqA))); let zqC := (@zbz (@zbX) (@zbn) (@zG) (@dc5) (@zqB)); let zqD := (@za (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@zr) (@zF)); let zqE := (@zci (@zqD)); let zqF := (@dc0 (@zJ (@zbX) (@zca)) (@zbe (@zcb) (@zbY)) (@zG) (@zG) (@dc0 (@zbX) (@zca) (@zG) (@zG) (@zqB) (@dc0 (@zbZ) (@zbb) (@zG) (@zp) (@zbx (@zbY) (@zp) (@zG) (@zby) (@zqC)) (@zbB))) (@dc2 (@zcb) (@zbY) (@zbn) (@zG) (@dc0 (@zch (@zqE)) (@zcm) (@zbn) (@zp) (@zbr (@zqE) (@zbn) (@zp) (@zbu) (@zcn (@zqD) (@zp) (@zp) (@zbv) (@zfQ))) (@zdD)) (@zqC))); let zqG := (@zbz (@zbR) (@zbn) (@zG) (@dc5) (@zqF)); let zqH := (@_root_.LE.le.{0} Nat (@_root_.instLENat) (@zG) (@zH)); let zqI := (@_root_.Nat.decLe (@zG) (@zH)); (@_root_.Nat.le_trans (@_root_.Polynomial.natDegree.{0} Nat (@_root_.Nat.instSemiring) (@za (@ze) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@zf) ((@(fun («a» : (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory)) => (@zg (@zi (@zm (@«a»)) (@zq)) (@zr (@«a»))))) :) (@zs (@zd) (@_root_.OAI.Computability.BorderVNP.CellSparse.Directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Emit.Local.paramsCode) (@_root_.OAI.Computability.BorderVNP.CellSparse.Packet.Typed.directory) ((@zt) :) (@zr) (@zE) (@zF)))) (@zG) (@zH) (@zbd (@zbe (@zbm) (@zY)) (@zbn) (@zG) (@zbC) (@dc2 (@zbm) (@zY) (@zG) (@zbn) (@dc0 (@zJ (@zbR) (@zbU)) (@zbe (@zbW) (@zbS)) (@zG) (@zG) (@dc0 (@zbR) (@zbU) (@zG) (@zG) (@zqF) (@dc0 (@zbT) (@zbb) (@zG) (@zp) (@zbx (@zbS) (@zp) (@zG) (@zby) (@zqG)) (@zbB))) (@dc2 (@zbW) (@zbS) (@zbn) (@zG) (@zdE) (@zqG))) (@zbA))) (@_root_.of_decide_eq_true (@zqH) (@zqI) (@_root_.id.{0} (@zjj (@_root_.Decidable.decide (@zqH) (@zqI)) Bool.true) (@_root_.Eq.refl.{1} Bool Bool.true)))))))) (H:=1) (by simp [blockSpan])
  · intro D p U h
    change D.reportedCounts.length.size+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1
    simpa using Nat.size_le_size h.lengths.2.2

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
set_option linter.all false
set_option autoImplicit false
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.CellSparse
open OAI.Computability.BorderVNP.CellSparse.Packet
open OAI.Computability.BorderVNP.CellSparse.Packet.Emit
open ExactQuantumFactoring.BitStackProgram
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000
theorem solution (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      rangeSweep.meter D ≤ C*(M+1)^62*L^k := by
  first
  | exact @OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reductionHelper90efe6e90513
  | apply OAI.Computability.BorderVNP.CellSparse.Packet.Emit.reductionHelper90efe6e90513 <;> assumption
end
