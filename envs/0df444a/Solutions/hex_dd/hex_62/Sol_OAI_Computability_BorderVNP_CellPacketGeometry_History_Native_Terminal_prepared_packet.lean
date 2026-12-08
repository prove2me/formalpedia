-- Prove2me | solution 1 for OAI.Computability.BorderVNP.CellPacketGeometry.History.Native.Terminal.prepared_packet
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T21:04:14.566879+00:00
-- url     : https://prove2.me/submissions/cbc0989b-da0e-4dd8-b9b4-de6adf675f6d

import Definitions.hex_9a.hex_f8.Def_BorderTerminalPreparedClaim433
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
-- OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteOrder

open scoped Classical

private theorem higher_score {s M : ℕ} {tag : Fin M → Fin s} {i j : Fin M} (h : tag i < tag j) :
    score tag i < score tag j := by
  have hi := i.isLt
  calc
    score tag i < ((tag i).val+1)*(2*M) := by unfold score; rw [Nat.add_mul]; omega
    _ ≤ (tag j).val*(2*M) := Nat.mul_le_mul_right _ h
    _ ≤ score tag j := Nat.le_add_right _ _

private theorem score_injective {s M : ℕ} (tag : Fin M → Fin s) : Function.Injective (score tag) := by
  intro i j he
  have hi : i.val < 2*M := by have := i.isLt; omega
  have hj : j.val < 2*M := by have := j.isLt; omega
  apply Fin.ext
  simpa [score,Nat.add_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg (· % (2*M)) he

private theorem bucket_sorted {s M : ℕ} (tag : Fin M → Fin s) :
    ((List.finRange s).flatMap (bucket tag)).Pairwise (fun i j => score tag i < score tag j) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro site _
    apply ((List.pairwise_lt_finRange M).filter _).imp_of_mem
    intro i j hi hj h
    have hi' : tag i = site := by simpa [bucket] using (List.mem_filter.mp hi).2
    have hj' : tag j = site := by simpa [bucket] using (List.mem_filter.mp hj).2
    simp only [score,hi',hj',Nat.add_lt_add_iff_left]
    exact h
  · apply (List.pairwise_lt_finRange s).imp
    intro a b hab i hi j hj
    have hi' : tag i = a := by simpa [bucket] using (List.mem_filter.mp hi).2
    have hj' : tag j = b := by simpa [bucket] using (List.mem_filter.mp hj).2
    exact higher_score (hi' ▸ hj' ▸ hab)

/-- A genuine sorting permutation with the physical radix key enumerates
the same row IDs as the site-by-site stable grouping. -/
theorem sorted_ordinals {s M : ℕ} (tag : Fin M → Fin s) (π : Equiv.Perm (Fin M))
    (sorted : Monotone fun i => 2*(tag (π i)).val*M+(π i).val) :
    List.ofFn π = (List.finRange s).flatMap (fun t => (List.finRange M).filter fun i => decide (tag i = t)) := by
  let out := (List.finRange s).flatMap (bucket tag)
  have hstrict := bucket_sorted tag
  have hp : (List.ofFn π).Perm out := by
    apply (List.perm_ext_iff_of_nodup ?_ ?_).mpr
    · intro i
      have hin : i ∈ List.ofFn π := List.mem_ofFn.mpr ⟨π.symm i,π.apply_symm_apply i⟩
      have hout : i ∈ out := List.mem_flatMap.mpr ⟨tag i,List.mem_finRange _,by simp [bucket]⟩
      exact iff_of_true hin hout
    · rw [List.ofFn_eq_map]
      exact (List.nodup_finRange _).map π.injective
    · exact hstrict.imp (fun h he => by subst he; exact (lt_irrefl _ h))
  apply hp.eq_of_pairwise (le := fun i j => score tag i ≤ score tag j)
  · intro i j _ _ h₁ h₂
    exact score_injective tag (le_antisymm h₁ h₂)
  · apply List.pairwise_ofFn.mpr
    intro i j h
    simpa only [score,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using sorted h.le
  · exact hstrict.imp le_of_lt

/-- Carry any payload through the stable index sort, without needing it to be
comparable or injective. -/
theorem sorted_payloads {X : Type*} {s M : ℕ} (site : X → Fin s) (data : Fin M → X)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*(site (data (π i))).val*M+(π i).val) :
    List.ofFn (fun i => data (π i)) =
      (List.finRange s).flatMap fun t => (List.ofFn data).filter fun x => decide (site x = t) := by
  have h := congrArg (List.map data) (sorted_ordinals (fun i => site (data i)) π sorted)
  simpa only [List.map_ofFn,List.map_flatMap,List.ofFn_eq_map,List.filter_map,List.map_map,Function.comp_def] using h

end CellPacketGeometry.SiteOrder

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySitePrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteOrder

open scoped Classical

variable {A : Type*} {sites : ℕ}

private theorem placed_key (raw : List (Fin sites × A)) (i : ℕ) :
    (placedSite raw[i]?).val = rowKey raw i := by
  by_cases h : i < raw.length
  · simp [rowKey,h,placedSite]
  · simp [rowKey,h,placedSite]

private theorem padded_list {X : Type*} (raw : List X) {M : ℕ} (fit : raw.length ≤ M) :
    List.ofFn (fun i : Fin M => raw[i.val]?) = raw.map some ++ List.replicate (M-raw.length) none := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    rw [List.getElem_ofFn]
    by_cases h : i < raw.length
    · simp [List.getElem_append_left (by simpa using h : i < (raw.map some).length),
        List.getElem?_eq_getElem h]
    · simp [List.getElem_append_right (by simpa using Nat.le_of_not_lt h : (raw.map some).length ≤ i),
        List.getElem?_eq_none (by omega : raw.length ≤ i)]

private theorem real_rows (t : Fin sites) (raw : List (Fin sites × A)) (pads : ℕ) :
    (((raw.map some ++ List.replicate pads none).filter (fun x => decide (placedSite x = t.castSucc))).map
      (fun x : Option (Fin sites × A) => x.map Prod.snd)) = (raw.filterMap (fun z => if z.1=t then some z.2 else none)).map some := by
  induction raw with
  | nil => simp [placedSite,Ne.symm (Fin.castSucc_ne_last t)]
  | cons z zs ih =>
    by_cases h : z.1 = t <;> simp_all [placedSite]

private theorem padding_rows (raw : List (Fin sites × A)) (pads : ℕ) :
    (((raw.map some ++ List.replicate pads none).filter (fun x => decide (placedSite x = Fin.last sites))).map
      (fun x : Option (Fin sites × A) => x.map Prod.snd)) = List.replicate pads none := by
  induction raw with
  | nil => simp [placedSite]
  | cons z zs ih =>
    have hz : placedSite (some z) ≠ Fin.last sites := Fin.castSucc_ne_last _
    simpa only [List.map_cons,List.cons_append,List.filter_cons,decide_eq_false hz,
      Bool.false_eq_true,↓reduceIte] using ih

private theorem take_indices {X : Type*} {M k : ℕ} (fit : k ≤ M) (f : Fin M → X) :
    (List.ofFn f).take k = List.ofFn (fun i : Fin k => f (Fin.castLE fit i)) := by
  apply List.ext_getElem
  · simp [fit]
  · intro i hi hj; simp

/-- The real output prefix of a full padded sorting network is the site-major
concatenation of the chronological per-site records. The theorem covers
empty lists, empty sites, and repeated words at the same site. -/
theorem sorted_prefix (raw : List (Fin sites × A)) {M : ℕ} (fit : raw.length ≤ M)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*rowKey raw (π i).val*M+(π i).val) :
    List.ofFn (fun j : Fin raw.length => raw[(π (Fin.castLE fit j)).val]?.map Prod.snd) =
      ((List.finRange sites).flatMap
        (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))).map some := by
  let f := fun i : Fin M => raw[i.val]?
  let proj := fun x : Option (Fin sites × A) => x.map Prod.snd
  let g := fun t : Fin sites => raw.filterMap (fun z => if z.1=t then some z.2 else none)
  have hs : Monotone fun i => 2*(placedSite (f (π i))).val*M+(π i).val := by
    simpa only [f,placed_key] using sorted
  have full := congrArg (List.map proj) (sorted_payloads placedSite f π hs)
  have expanded : List.ofFn (fun i : Fin M => proj (f (π i))) =
      ((List.finRange sites).flatMap g).map some ++ List.replicate (M-raw.length) none := by
    simpa only [f,proj,List.map_ofFn,Function.comp_def,padded_list raw fit,
      List.finRange_succ_last,List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_append,List.map_flatMap,real_rows,padding_rows,g] using full
  have hlen := congrArg List.length expanded
  simp only [List.length_ofFn,List.length_append,List.length_replicate] at hlen
  have hsize : (((List.finRange sites).flatMap g).map some).length = raw.length := by omega
  rw [← take_indices fit (fun i : Fin M => proj (f (π i))),expanded]
  change (((List.finRange sites).flatMap g).map some ++ _).take raw.length = _
  rw [← hsize,List.take_append_of_le_length (le_refl _),List.take_length]

/-- Exactly the original number of real payloads is emitted by the stable sort. -/
theorem sorted_prefix_length (raw : List (Fin sites × A)) {M : ℕ} (fit : raw.length ≤ M)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*rowKey raw (π i).val*M+(π i).val) :
    ((List.finRange sites).flatMap
      (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))).length = raw.length := by
  have eq := congrArg List.length (sorted_prefix raw fit π sorted)
  simpa only [List.length_ofFn,List.length_map] using eq.symm

/-- The row at every real output slot names an actual input row. Its payload
is precisely the word fetched at this ordinal of the site-major stream. -/
theorem sorted_prefix_get (raw : List (Fin sites × A)) {M : ℕ} (fit : raw.length ≤ M)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*rowKey raw (π i).val*M+(π i).val)
    (j : Fin raw.length) :
    let out := (List.finRange sites).flatMap (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))
    ∃ h : (π (Fin.castLE fit j)).val < raw.length,
      out[j.val]? = some (raw[(π (Fin.castLE fit j)).val]'h).2 := by
  let out := (List.finRange sites).flatMap (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))
  have ho : j.val < out.length := (sorted_prefix_length raw fit π sorted).symm ▸ j.isLt
  let read := fun i : Fin raw.length => raw[(π (Fin.castLE fit i)).val]?.map Prod.snd
  have eq : List.ofFn read = out.map some := sorted_prefix raw fit π sorted
  have hget := congrArg (fun l : List (Option A) => l[j.val]?) eq
  have hj : j.val < (List.ofFn read).length := by simp
  have hmap : j.val < (out.map some).length := by simpa using ho
  rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hmap,List.getElem_ofFn,List.getElem_map] at hget
  have hval : raw[(π (Fin.castLE fit j)).val]?.map Prod.snd = some out[j.val] :=
    Option.some.inj hget
  have real : (π (Fin.castLE fit j)).val < raw.length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at hval
    contradiction
  refine ⟨real,?_⟩
  rw [List.getElem?_eq_getElem real] at hval
  exact (List.getElem?_eq_getElem ho).trans hval.symm

end CellPacketGeometry.SiteOrder

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellAddresses
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Function
open scoped Classical BigOperators

variable {D m n s : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Site slab bounds in the complete private part of the assignment stack. -/
theorem siteBase_fits (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ)
    (v : {v : N.Site // cell v = c}) :
    siteBase N cell c siteID aux v + aux v.val ≤ guessedSize N cell c + siteSize N cell c aux := by
  rw [siteBase, Nat.add_assoc]
  exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

variable [Fintype P]

variable {R : Type*} [CommSemiring R]

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open PackedHistogram.Stable (first source code source_word code_rank source_size)

private theorem stamp_eval {b k w : ℕ} (x : Expanded b k w → Bool) (i : Fin (2^b)) (j : Fin (w+b)) :
    (stamped b k w).eval x (i,j) = prepend (fun l => x (i,ordinalPin k w l)) (position w i.val) j := by
  simp only [stamped,Frame.step_eval,stampBits]
  rw [show (Frame.initial (id : Expanded b k w → _)).eval x = x from funext fun v => Frame.initial_eval id x v]
  exact congrFun (prepend_map (fun e : Expr (Expanded b k w) => e.eval x)
    (fun l => .input (i,ordinalPin k w l)) (fun l => .const (position w i.val l))) j

/-- The same permutation describes the ordered payloads and the returned marker
addresses. Equal cell keys retain original ordinal order. -/
theorem sortedFrame_values {b k w : ℕ} (x : Stable.Input b k w → Bool) (fit : 2^b ≤ 2^w) :
    ∃ π : Equiv.Perm (Fin (2^b)),
      Monotone (fun u => 2*Stable.key x (π u)*2^b+(π u).val) ∧
      (∀ u, value (fun j => (sortedFrame b k w).eval x (.inl u,j)) = Stable.weight x (π u)) ∧
      ∀ u, value (fun j => (sortedFrame b k w).eval x (.inr u,j)) = (π.symm u).val := by
  let y := (source b k w).eval x
  let s := (first b k w).eval x
  obtain ⟨π,hπ⟩ := phases_order (expanded b k w) y
  have wire (u j) : s (u,j) = code x (π u) j := by
    rw [show s (u,j) = (phases b le_rfl (expanded b k w)).eval y (u,j) from Frame.subst_eval _ _ _ _,
      hπ,expanded_eval,source_word]
  refine ⟨π,?_,?_,?_⟩
  · intro i j hij
    have hn := Nat.div_le_div_right (c := 2^w) (phases_monotone (expanded b k w) y hij)
    simpa only [hπ,expanded_eval,y,source_word,code_rank] using hn
  · intro u
    unfold Stable.weight
    apply congrArg value
    funext j
    simp only [sortedFrame,Frame.subst_eval,Frame.select_eval,Sum.elim_inl]
    change (inverse b k w).withInput.eval s (.inl (u,weightPin k b j)) = _
    rw [Frame.withInput_eval_inl,wire]
    simp [code]
  · intro u
    have bits (l j) : (stamped b k w).eval s (l,j) =
        prepend ((numberWords b).symm (π l)) (position w l.val) j := by
      rw [stamp_eval]
      simp only [wire,code,record_ordinal]
    have get (j : Fin w) : (sortedFrame b k w).eval x (.inr u,j) = position w (π.symm u).val j := by
      simp only [sortedFrame,Frame.subst_eval,Frame.select_eval,Sum.elim_inr]
      change (inverse b k w).withInput.eval s (.inr (u,j)) = _
      rw [Frame.withInput_eval_inr,inverse,Frame.select_eval]
      exact restore _ s π (fun i => position w i.val) bits u j
    simp only [get,position,value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt ((π.symm u).isLt.trans_le fit)]

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCableTriples
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {s m n C d k w b : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Cable word offset is three times the stable row plus its column. -/
theorem index_val (i : Fin m) (c : Fin 3) : (index i c).val = i.val*3+c.val := by
  change c.val+3*i.val = _
  omega

private theorem zero_value : ∀ a, value (fun _ : Fin a => false) = 0
  | 0 => rfl
  | a+1 => by simp [value,zero_value a]

/-- Every output word has the value specified by the original cable directory. -/
theorem frame_value (hk : k ≤ b) (hw : w ≤ b) (x : σ → Bool) (i : Fin m) (c : Fin 3) :
    value (fun j => (frame F hk hw).eval x (index i c,j)) = get (row F x i) c := by
  let y := (labels F).withInput.eval x
  let a := data F x
  have hl : wordValue y (label i true) = a.loc (.inl (.inl i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have hr : wordValue y (label i false) = a.loc (.inl (.inr i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have he : wordValue y (width F i) = a.edge i := by
    simp [y,a,wordValue,width,StatementCircuit.Expr.eval,data,Function.comp_def]
  have hz : wordValue y (fun _ : Fin w => .const false) = 0 := zero_value w
  have flag : (live F i).eval y = true ↔ ¬ (a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0) := by
    simp only [live,StatementCircuit.Expr.eval,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      OAI.Computability.BorderVNP.ParseRecords.eqWord_eval,hl,hr,he,hz,not_or]
  simp only [frame,Frame.select_eval,index,Equiv.symm_apply_apply,Frame.step_eval,masked,
    StatementCircuit.Expr.eval]
  change value (fun j => (live F i).eval y && (column F hk hw i c j).eval y) = get (row F x i) c
  by_cases h : a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0
  · have hfalse := Bool.eq_false_iff.mpr (fun ht => flag.mp ht h)
    simp only [hfalse,Bool.false_and,zero_value]
    have rowEq : row F x i = ⟨0,0,0⟩ := ite_eq_left h
    simp [rowEq,get]
  · rw [show (live F i).eval y = true from flag.mpr h]
    have rowEq : row F x i = ⟨a.loc (.inl (.inl i)),a.loc (.inl (.inr i)),a.edge i⟩ := ite_eq_right h
    simp only [Bool.true_and,rowEq]
    change wordValue y (column F hk hw i c) = _
    fin_cases c <;> simp [column,get,pad_value,hl,hr,he]

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxOrdinal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankBoxOrdinal

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped BigOperators

variable {s k w : ℕ} {α : Type*}

private theorem source_key (x : Input s k w → Bool) (i : Fin s) :
    Stable.key ((source s k w).eval x) (slot s i) = ownerWord x i := by
  simp [Stable.key,source,slot,pad,ownerWord,i.isLt]

private theorem source_count (x : Input s k w → Bool) (i : Fin s) :
    Stable.weight ((source s k w).eval x) (slot s i) = countWord x i := by
  simp [Stable.weight,source,slot,pad,countWord,i.isLt]

private theorem selected_sum (x : Input s k w → Bool) (pick : Fin (2^Nat.clog 2 s) → Prop) [DecidablePred pick] :
    (∑ i, if pick i then Stable.weight ((source s k w).eval x) i else 0) =
      ∑ u, if pick (slot s u) then countWord x u else 0 := by
  symm
  apply Fintype.sum_of_injective (slot s) (slot s).injective
  · intro i hi
    have hn : ¬ i.val < s := fun h => hi ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    have hzero : ∀ a, value (fun _ : Fin a => false) = 0 := by
      intro a
      induction a with
      | zero => rfl
      | succ a ih => simp [value,ih]
    simp [Stable.weight,source,pad,hn,StatementCircuit.Expr.eval,hzero]
  · intro u
    rw [source_count]

/-- Two stable sorts and a segmented scan give the first ordinal of each input site. -/
theorem frame_value (x : Input s k w → Bool)
    (fits : ∀ c, (∑ i, if ownerWord x i = c then countWord x i else 0) < 2^w) (v : Fin s) :
    value (fun j => (frame s k w).eval x (v,j)) = base (ownerWord x) (countWord x) v := by
  let y := (source s k w).eval x
  have hfit (c : ℕ) : bucket (Stable.key y) (Stable.weight y) c < 2^w := by
    unfold bucket
    rw [selected_sum x (fun i => Stable.key y i = c)]
    simpa only [y,source_key] using fits c
  simp only [frame,Frame.select_eval,Frame.subst_eval]
  rw [Stable.frame_value y hfit,selected_sum x (fun i => Stable.key y i = Stable.key y (slot s v) ∧ i < slot s v)]
  simp only [y,source_key]
  rfl

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort

private theorem key_mono {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) : Monotone (key ∘ π) := by
  intro i j hij
  have h := hrank hij
  change 2*key (π i)*2^b+(π i).val ≤ 2*key (π j)*2^b+(π j).val at h
  change key (π i) ≤ key (π j)
  by_contra! hbad
  have hh := Nat.mul_le_mul_right (2^b) (show 2*key (π j)+1 ≤ 2*key (π i) by omega)
  rw [Nat.succ_mul] at hh
  have := (π j).isLt
  omega

private theorem key_stable {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) {i j : Fin (2^b)}
    (eqn : key (π i) = key (π j)) : i < j ↔ π i < π j := by
  have weak (l r : Fin (2^b)) (hl : l ≤ r) (eq : key (π l) = key (π r)) : π l ≤ π r := by
    have h := hrank hl
    change 2*key (π l)*2^b+(π l).val ≤ 2*key (π r)*2^b+(π r).val at h
    rw [eq,Nat.add_le_add_iff_left] at h
    exact h
  exact ⟨fun h => lt_of_le_of_ne (weak i j h.le eqn) (π.injective.ne h.ne),
    fun h => lt_of_not_ge (fun hn => h.not_ge (weak j i hn eqn.symm))⟩

/-- In the actual sorted table, the rows between the returned marker positions are
exactly the cell's indicated raw words, with no holes and no change of order. -/
theorem inside_sorted {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) (lo hi : Fin (2^b))
    (same : key lo = key hi) :
    List.ofFn (fun j => π (innerIndex (π.symm lo) (π.symm hi) j)) = inside key lo hi := by
  let l := π.symm lo
  let r := π.symm hi
  let pos := innerIndex l r
  let pick := π ∘ pos
  have left : π l = lo := π.apply_symm_apply lo
  have right : π r = hi := π.apply_symm_apply hi
  have eqKey (u : Fin (2^b)) (hu : l < u) (hv : u < r) : key (π u) = key lo := by
    have h₁ := key_mono key π hrank hu.le
    have h₂ := key_mono key π hrank hv.le
    change key (π l) ≤ key (π u) at h₁
    change key (π u) ≤ key (π r) at h₂
    rw [left] at h₁
    rw [right,← same] at h₂
    exact h₂.antisymm h₁
  have bounds (j : Fin (r.val-l.val-1)) : l < pos j ∧ pos j < r := by
    change l.val < l.val+1+j.val ∧ l.val+1+j.val < r.val
    have := j.isLt
    omega
  have strict : StrictMono pick := by
    intro i j h
    apply (key_stable key π hrank ((eqKey _ (bounds i).1 (bounds i).2).trans
      (eqKey _ (bounds j).1 (bounds j).2).symm)).mp
    change l.val+1+i.val < l.val+1+j.val
    omega
  have sameMem (u : Fin (2^b)) : u ∈ List.ofFn pick ↔ u ∈ inside key lo hi := by
    simp only [inside,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_ofFn]
    constructor
    · rintro ⟨j,rfl⟩
      have bds := bounds j
      have hk := eqKey _ bds.1 bds.2
      refine ⟨hk,?_,?_⟩
      · rw [← left]
        exact (key_stable key π hrank (left ▸ hk.symm)).mp bds.1
      · rw [← right]
        exact (key_stable key π hrank (hk.trans (right ▸ same))).mp bds.2
    · rintro ⟨hk,hl,hr⟩
      let i := π.symm u
      have eqn : π i = u := π.apply_symm_apply _
      have a : l < i := (key_stable key π hrank (by rw [left,eqn,hk])).mpr (by rwa [left,eqn])
      have z : i < r := (key_stable key π hrank (by rw [eqn,right,hk,same])).mpr (by rwa [eqn,right])
      let j : Fin (r.val-l.val-1) := ⟨i.val-(l.val+1),by change l.val < i.val at a; change i.val < r.val at z; omega⟩
      have hp : pos j = i := Fin.ext (by change l.val+1+(i.val-(l.val+1)) = i.val; change l.val < i.val at a; omega)
      exact ⟨j,by simp [pick,hp,eqn]⟩
  have hp := (List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective strict.injective)
    ((List.nodup_finRange _).filter _)).mpr sameMem
  have mono : Monotone (id : Fin (2^b) → Fin (2^b)) := monotone_id
  exact hp.eq_of_pairwise' strict.monotone.sortedLE_ofFn.pairwise
    (List.Pairwise.filter _ (List.ofFn_id _ ▸ mono.sortedLE_ofFn.pairwise))

/-- Width read by subtracting the two sorted marker addresses and skipping the
left marker. -/
theorem interval_count {b : ℕ} (key : Fin (2^b) → ℕ) (π : Equiv.Perm (Fin (2^b)))
    (hrank : Monotone fun i => 2*key (π i)*2^b+(π i).val) (lo hi : Fin (2^b))
    (same : key lo = key hi) :
    (π.symm hi).val-(π.symm lo).val-1 = (inside key lo hi).length := by
  simpa only [List.length_ofFn] using congrArg List.length (inside_sorted key π hrank lo hi same)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryMarkers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Markers

open PackedHistogram ParseBatchSort

variable {C N b : ℕ} (fit : C+N+C ≤ 2^b)

/-- The compact source list for a cell, before translating any payload values. -/
theorem inside_rows (owner : Fin N → Fin C) (c : Fin C) :
    inside (fun i => key owner (row C N i.val)) (start fit c) (stop fit c) =
      ((List.finRange N).filter fun j => decide (owner j = c)).map (dataRow fit) := by
  let src := inside (fun i : Fin (2^b) => key owner (row C N i.val)) (start fit c) (stop fit c)
  let inCell := (List.finRange N).filter fun j => decide (owner j = c)
  have inj : Function.Injective (dataRow fit) := fun a z hz => Fin.ext (by
    have h := congrArg Fin.val hz; simp only [dataRow,Nat.add_right_inj] at h; exact h)
  have sortedFin (n : ℕ) : (List.finRange n).Pairwise (· ≤ ·) :=
    List.ofFn_id n ▸ (monotone_id : Monotone (id : Fin n → Fin n)).sortedLE_ofFn.pairwise
  have hpair : (inCell.map (dataRow fit)).Pairwise (· ≤ ·) := by
    apply List.Pairwise.map
    · intro i j hij
      exact Nat.add_le_add_left hij _
    · exact (sortedFin N).filter _
  have mem (i : Fin (2^b)) : i ∈ src ↔ i ∈ inCell.map (dataRow fit) := by
    simp only [src,inside,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,row_start,key,
      inCell,List.mem_map]
    constructor
    · rintro ⟨hkey,hl,hr⟩
      change c.val < i.val at hl
      change i.val < C+N+c.val at hr
      by_cases a : i.val < C
      · simp [row,a] at hkey; omega
      · by_cases z : i.val-C < N
        · let j : Fin N := ⟨i.val-C,z⟩
          have eqn : owner j = c := Fin.ext (by simpa [row,a,z,j] using hkey)
          exact ⟨j,eqn,Fin.ext (by change C+(i.val-C) = i.val; omega)⟩
        · have stopBound : i.val-(C+N) < C := by have := c.isLt; omega
          simp [row,a,z,stopBound] at hkey
          omega
    · rintro ⟨j,hj,rfl⟩
      simp only [row_data,Fin.val_inj]
      exact ⟨hj,by change c.val < C+j.val; have := c.isLt; omega,
        by change C+j.val < C+N+c.val; have := j.isLt; omega⟩
  have hp := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (((List.nodup_finRange _).filter _).map inj)).mpr mem
  exact hp.eq_of_pairwise' ((sortedFin _).filter _) hpair

/-- Payloads inside the physical cell markers have exactly the filtered order of
the original sparse words. No reserved word of an unrelated cell is included. -/
theorem inside_words (owner : Fin N → Fin C) (data : Fin N → ℕ) (c : Fin C) :
    (inside (fun i => key owner (row C N i.val)) (start fit c) (stop fit c)).map
      (fun i => word data (row C N i.val)) =
    ((List.finRange N).filter fun j => decide (owner j = c)).map data := by
  rw [inside_rows, List.map_map]
  simp only [Function.comp_def,row_data,word]

end CellPacketGeometry.Markers

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellAddressOutputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressViews

open Crossing CellAddresses CellAddressPhysical ParseBatchSort CellAddressCircuit

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- The site-view column gives the beginning of the private staging slab in its current cell. -/
theorem site_value (v : N.Site) :
    value (fun j => (frame F).eval x (.inr (.inl (siteID v)),j)) =
      siteBase N cell (cell v) siteID aux ⟨v,rfl⟩ := by
  simp only [frame_eval,row]
  exact frame_absolute N cell aux siteID edgeID portID F (cell v) h fit (.inl (.inr ⟨v,rfl⟩))

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingOutputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressViews ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {s m n C d k w J A o : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private theorem zero_value : ∀ w, value (fun _ : Fin w => false) = 0
  | 0 => rfl
  | w+1 => by simp [value,zero_value w]

/-- Every routing suffix word decodes to the computed placement or offset, including
the concrete zero-initialization of the private prefix pass. -/
theorem tail_value (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) (x : σ → Bool)
    (i : Column m C J A) :
    value (fun j => (tail F hk old ports).eval x (order i,j)) = entry F old ports x i := by
  simp only [tail,Frame.step_eval,Equiv.symm_apply_apply]
  rcases i with ((((⟨i,c⟩ | c) | c) | ⟨i,c⟩) | ⟨i,c⟩)
  · simp [bits,entry,prepared,StatementCircuit.Expr.eval]
  · simp [bits,entry,prepared,StatementCircuit.Expr.eval]
  · exact zero_value w
  · by_cases h : c=0
    · simp only [bits,entry,h,ite_true]
      change wordValue ((prepared F).eval x) (OAI.Computability.BorderVNP.Packing.CableTriples.pad hk _) = _
      rw [OAI.Computability.BorderVNP.Packing.CableTriples.pad_value]
      simp [wordValue,prepared,StatementCircuit.Expr.eval,data,Function.comp_def]
    · simpa only [bits,entry,ite_eq_right h,StatementCircuit.Expr.eval] using zero_value w
  · by_cases h : c=0
    · simp only [bits,entry,h,ite_true]
      change wordValue ((prepared F).eval x) (OAI.Computability.BorderVNP.Packing.CableTriples.pad hk _) = _
      rw [OAI.Computability.BorderVNP.Packing.CableTriples.pad_value]
      simp [wordValue,prepared,StatementCircuit.Expr.eval,data]
    · simp [bits,entry,h,prepared,StatementCircuit.Expr.eval]

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding GeometryAdvice RoutingISA.CellPacket

variable {σ : Type*} [Fintype σ] {b k w u : ℕ}

/-- Reading a selected cell section from any two physical sort-result banks. -/
theorem range_read (key payload : Fin (2^b) → ℕ) (mem : ℕ → ℕ) (dest : ℕ)
    (π : Equiv.Perm (Fin (2^b))) (rank : Monotone fun i => 2*key (π i)*2^b+(π i).val)
    (words : ∀ i, mem (dest+i.val) = payload (π i))
    (locations : ∀ i, mem (dest+(2^b+i.val)) = (π.symm i).val)
    (lo hi : Fin (2^b)) (same : key lo = key hi) :
    (sectionRange mem dest lo hi).2 = (inside (key) lo hi).length ∧
    WordsAt mem (sectionRange mem dest lo hi).1 ((inside (key) lo hi).map (payload)) := by
  simp only [sectionRange,locations]
  refine ⟨interval_count _ π rank lo hi same,?_⟩
  rw [← inside_sorted _ π rank lo hi same,List.map_ofFn]
  intro j
  let i : Fin ((π.symm hi).val-(π.symm lo).val-1) := ⟨j.val,by simpa using j.isLt⟩
  have hw := words (innerIndex (π.symm lo) (π.symm hi) i)
  simpa [innerIndex,i,Nat.add_assoc] using hw

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w : ℕ}

private theorem valuesFrame_eval (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (z : Prepared p d k w E → Bool) (i : Fin (2^d)) :
    let h := fun r => value fun j => z (pin (r,j))
    (expr i).Fits w h → value (fun j => (valuesFrame expr).eval z (i,j)) = (expr i).eval h := by
  intro h fit
  let leaf := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  have get := (Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) leaf).choose_spec.2
  have hw (j) : (valuesFrame expr).eval z (i,j) = ((expr i).frame w).eval (fun r => z (pin r)) j := by
    rw [valuesFrame,Frame.select_eval,get]
    simp only [leaf,Frame.subst_eval]
    congr 1
    funext r
    exact Frame.initial_eval _ _ _
  simp only [hw]
  exact (expr i).frame_value w (fun r => z (pin r)) fit

private theorem pre_value (source : Frame σ (Columns p d k w E)) (x : σ → Bool) (pnt : Bank p × Fin w) :
    (pre source).eval x (.inr pnt) = (sortedFrame p k w).eval (fun i => source.eval x (.inl i)) pnt := by
  simp only [pre,Frame.subst_eval,Frame.withInput_eval_inr]
  congr 1
  funext i
  exact Frame.initial_eval _ _ _

private theorem pre_input (source : Frame σ (Columns p d k w E)) (x : σ → Bool) (pnt : Columns p d k w E) :
    (pre source).eval x (.inl pnt) = source.eval x pnt := by simp [pre]

private theorem joint_first (source : Frame σ (Columns p d k w E)) (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (x : σ → Bool) (r : Bank p) (j : Fin w) :
    (joint source expr).eval x (.inl (outputIndex (.inl r),j)) =
      (sortedFrame p k w).eval (fun i => source.eval x (.inl i)) (r,j) := by
  simp [joint,outputIndex,pre_value]

private theorem joint_second (source : Frame σ (Columns p d k w E)) (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (x : σ → Bool) (r : Bank d) (j : Fin w) :
    (joint source expr).eval x (.inl (outputIndex (.inr r),j)) =
      (sortedFrame d k w).eval ((descRows expr).eval ((pre source).eval x)) (r,j) := by
  simp [joint,outputIndex]

/-- Both actual sorting permutations, payload banks and returned-position banks of
the single shared circuit. The descriptor values use the real first-sort positions. -/
theorem joint_values (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (x : σ → Bool)
    (hp : 2^p ≤ 2^w) (hd : 2^d ≤ 2^w) :
    let up := source.eval x
    let raw := fun i => up (.inl i)
    let key := fun (i : Fin (2^d)) => value fun j => up (.inr (.inl (i,j)))
    let read := fun r => value fun j => (joint source expr).eval x (.inl (outputIndex r,j))
    ∃ π : Equiv.Perm (Fin (2^p)), Monotone (fun u => 2*Stable.key raw (π u)*2^p+(π u).val) ∧
      (∀ u, read (.inl (.inl u)) = Stable.weight raw (π u)) ∧
      (∀ u, read (.inl (.inr u)) = (π.symm u).val) ∧
      ((∀ i, (expr i).Fits w (operands up π)) → ∃ τ : Equiv.Perm (Fin (2^d)),
        Monotone (fun u => 2*key (τ u)*2^d+(τ u).val) ∧
        (∀ u, read (.inr (.inl u)) = (expr (τ u)).eval (operands up π)) ∧
        ∀ u, read (.inr (.inr u)) = (τ.symm u).val) := by
  intro up raw key read
  obtain ⟨π,rank,words,ranks⟩ := sortedFrame_values raw hp
  have first (r : Bank p) : read (.inl r) = value (fun j => (sortedFrame p k w).eval raw (r,j)) :=
    congrArg value (funext fun j => joint_first source expr x r j)
  refine ⟨π,rank,fun u => (first _).trans (words u),fun u => (first _).trans (ranks u),?_⟩
  intro fit
  let z := (pre source).eval x
  let input := (descRows expr).eval z
  have heq : (fun r => value fun j => z (pin (r,j))) = operands up π := by
    funext r
    cases r with
    | inl e => simp [pin,z,operands,pre_input,up]
    | inr i =>
      simp only [pin,Sum.elim_inr,z,pre_value,operands]
      exact ranks i
  have keys (i) : Stable.key input i = key i := by
    simp [Stable.key,input,descRows,z,pre_input,key,up]
  have nums (i) : Stable.weight input i = (expr i).eval (operands up π) := by
    have fit' := heq.symm ▸ fit i
    simpa [Stable.weight,input,descRows,heq] using valuesFrame_eval expr z i fit'
  obtain ⟨τ,order,word,rank'⟩ := sortedFrame_values input hd
  have second (r : Bank d) : read (.inr r) = value (fun j => (sortedFrame d k w).eval input (r,j)) :=
    congrArg value (funext fun j => joint_second source expr x r j)
  exact ⟨τ,by simpa only [keys] using order,fun u => (second _).trans ((word u).trans (nums _)),
    fun u => (second _).trans (rank' u)⟩

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryDescriptors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open Packing.Word RoutingISA.CellPacket CellSparse CellSparse.Packet.Source

variable {C N p d k w : ℕ} {E S : Type*}

-- Only the finite source ordinal is used in the public chunk expressions.

/-- Word-size checks for every descriptor field and each of its intermediates.
The same check works before selecting any private values or actual permutation. -/
theorem Reference.fits (fit : C+N+C ≤ 2^p) (dest H : ℕ) (up : Columns p d k w E → Bool)
    (π : Equiv.Perm (Fin (2^p))) (ref : Reference N E) (i : Fin 3)
    (endFit : dest+2^p < 2^w) (headerFit : H < 2^w) (one : 1 < 2^w) :
    (ref.fields fit dest H i).Fits w (operands up π) := by
  have hw : w ≠ 0 := by rintro rfl; simp at one
  cases ref with
  | words a b =>
    have ha := (π.symm (Markers.dataRow fit a)).isLt
    have hb := (π.symm (Markers.dataRow fit b)).isLt
    fin_cases i <;> simp [Reference.fields,publicDescriptor,addressExpr,extentExpr,
      WidthExpr.Fits,WidthExpr.eval,Op.apply,operands,hw] <;> omega
  | site s =>
    have hs := ParseBatchSort.value_lt (fun j : Fin w => up (.inr (.inr (.inl (s,j)))))
    fin_cases i <;> simp [Reference.fields,privateDescriptor,WidthExpr.Fits,operands,hw,hs,headerFit]
  | blank => exact Nat.two_pow_pos _

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySchema
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open VPVNP.VerifierNetwork PackedHistogram ParseBatchSort ParseBatchCounts Packing.Word

variable {C N M p d k w : ℕ} {E σ : Type*} [Fintype σ] [Fintype E]

/-- Values of the raw words, dynamic keys and retained physical slot operands in
the two geometry sorts. The only semantic inputs concern the actual upstream
pins of the original site and chunk keys. -/
theorem source_values (upstream : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (wordOwner : Fin N → Fin C) (partOwner : Fin M → Fin C) (fit : C < 2^k)
    (pw : ∀ i, value (fun j => upstream.eval x (.inl (i,.inl j))) = (wordOwner i).val)
    (pr : ∀ i, value (fun j => upstream.eval x (.inr (.inl (i,j)))) = (partOwner i).val) :
    let z := (source C p d upstream).eval x
    let raw := fun i => z (.inl i)
    let word := fun i => value fun j => upstream.eval x (.inl (i,.inr j))
    (∀ i, Stable.key raw i = Markers.key wordOwner (Markers.row C N i.val)) ∧
    (∀ i, Stable.weight raw i = Markers.word word (Markers.row C N i.val)) ∧
    (∀ i : Fin (2^d), value (fun j => z (.inr (.inl (i,j)))) =
      Markers.key (fun q => partOwner ((coords M)[q.val]).1) (Markers.row C (coords M).length i.val)) ∧
    ∀ y, z (.inr (.inr y)) = upstream.eval x (.inr (.inr y)) := by
  intro z raw word
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun y => ?_⟩
  · simpa only [Stable.key,raw,z,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun a b => .inl (a,.inl b)) (upstream.eval x) wordOwner pw (Markers.row C N i.val) fit
  · simpa only [Stable.weight,raw,z,source,Frame.step_eval,field,wordValue,word,Function.comp_def] using
      valuePin_value (fun a b => .inl (a,.inr b)) (upstream.eval x) (Markers.row C N i.val)
  · simpa only [z,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun q b => .inr (.inl (((coords M)[q.val]).1,b))) (upstream.eval x)
        (fun q => partOwner ((coords M)[q.val]).1) (fun q => pr _) (Markers.row C (coords M).length i.val) fit
  · simp [z,source,field,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

omit [Fintype E] in
/-- Every raw row expression fits before knowing the first sorting permutation. -/
theorem expression_fits (fit : C+N+C ≤ 2^p) (dest H : ℕ) (ref : Fin M → Reference N E)
    (up : Columns p d k w E → Bool) (π : Equiv.Perm (Fin (2^p))) (r : Fin (2^d))
    (space : dest+2^p < 2^w) (header : H < 2^w) (one : 1 < 2^w) :
    (expression C d fit dest H ref r).Fits w (operands up π) := by
  unfold expression
  cases Markers.row C (coords M).length r.val with
  | data i => exact (ref _).fits fit dest H up π _ space header one
  | _ => exact Nat.two_pow_pos _

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySiteWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box Part boxPart plan)

variable {C : ℕ} {S Orig : Type}

private theorem boxWords_append (xs ys : List (Box Orig)) :
    boxWords (xs++ys) = boxWords xs ++ boxWords ys := by simp [boxWords]

private theorem boxWords_flatMap (box : S → List (Box Orig)) (xs : List S) :
    boxWords (xs.flatMap box) = xs.flatMap fun s => boxWords (box s) := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp only [List.flatMap_cons,boxWords_append,ih]

/-- Stable sorting by cell extracts exactly the natural-word input of the canonical
sparse packet, including its merged lengths, without any private site table. -/
theorem Directory.select_words (D : Directory S Orig C) (c : Fin C) :
    select c D.words = (plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c)
      (D.reports c)).flatMap CellSparse.Packet.Source.Part.publicBuffer := by
  simp only [Directory.words,Directory.headers,Directory.boxRows,Directory.counts,Directory.recordRows,
    Directory.reportRows,select_append,select_cells,select_sites,plan,List.flatMap_cons,List.flatMap_append,
    List.flatMap_nil,List.append_nil,CellSparse.Packet.Source.Part.publicBuffer]
  change [_,_] ++ _ ++ [_] ++ _ ++ _ = [_,_] ++ (boxWords _ ++ _)
  rw [Directory.cellBoxes,boxWords_flatMap]
  simp [Directory.cellRecords,List.flatMap_assoc,fieldList]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryArrays
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort Packing.Word RoutingISA.CellPacket

variable {C N p d k w M : ℕ} {E S Orig : Type}

private theorem get_filter {α β : Type*} (xs : List α) (keep : α → Bool) (v : α → β) :
    (((List.finRange xs.length).filter (fun i => keep xs[i.val])).map (fun i => v xs[i.val])) =
      (xs.filter keep).map v := by
  have h := congrArg (fun ys : List α => (ys.filter keep).map v) (List.map_get_finRange xs)
  simpa only [List.filter_map,List.map_map,Function.comp_def,List.get_eq_getElem] using h

private theorem select_eq (rows : List (Fin C × ℕ)) (c : Fin C) :
    (rows.filter (fun r => decide (r.1=c))).map Prod.snd = SiteWords.select c rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih => by_cases h : r.1=c <;> simp [SiteWords.select,h] at ih ⊢ <;> exact ih

/-- The sorted word section of the typed public shape is precisely the public
portion of the private macro packet for this cell. -/
theorem publicArray (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p) (c : Fin C) :
    let owner := fun i : Fin D.words.length => D.words[i.val].1
    let payload := fun i : Fin D.words.length => D.words[i.val].2
    (inside (fun i => Markers.key owner (Markers.row C D.words.length i.val))
      (Markers.start fit c) (Markers.stop fit c)).map
      (fun i => Markers.word payload (Markers.row C D.words.length i.val)) =
    (CellSparse.Packet.Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      CellSparse.Packet.Source.Part.publicBuffer := by
  intro owner payload
  rw [Markers.inside_words]
  exact (get_filter D.words _ Prod.snd).trans ((select_eq D.words c).trans (D.select_words c))

private theorem coord_values (own : Fin M → Fin C) (ref : Fin M → Reference N E)
    (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ) (c : Fin C) :
    ((Schema.coords M).filter (fun r => decide (own r.1 = c))).map
      (fun r => ((ref r.1).fields fit dest H r.2).eval oper) =
    ((List.finRange M).filter (fun i => decide (own i = c))).flatMap
      (fun i => (ref i).values fit dest H oper) := by
  unfold Schema.coords
  generalize List.finRange M = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases eqn : own a = c <;>
      simp [eqn,Reference.values,List.ofFn_succ,ih]

/-- Stable selection in the descriptor bank yields the three evaluated fields of every
selected chunk, including all explicitly reserved blank rows. -/
theorem descriptorSection (fit : C+N+C ≤ 2^p)
    (space : C+(Schema.coords M).length+C ≤ 2^d) (dest H : ℕ)
    (own : Fin M → Fin C) (ref : Fin M → Reference N E) (c : Fin C) (op : E ⊕ Fin (2^p) → ℕ) :
    let down := fun q : Fin (Schema.coords M).length => own ((Schema.coords M)[q.val]).1
    let key := fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val)
    let value := fun i : Fin (2^d) => (Schema.expression C d fit dest H ref i).eval op
    (inside key (Markers.start space c) (Markers.stop space c)).map value =
      (((List.finRange M).filter fun i => decide (own i=c)).map ref).flatMap (Reference.values fit dest H op) := by
  intro down key value
  let data := fun q : Fin (Schema.coords M).length =>
    let z := (Schema.coords M)[q.val]
    ((ref z.1).fields fit dest H z.2).eval op
  have hv (i) : value i = Markers.word data (Markers.row C (Schema.coords M).length i.val) := by
    dsimp only [value,Schema.expression]
    cases Markers.row C (Schema.coords M).length i.val <;> rfl
  rw [funext hv]
  rw [show key = fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val) from rfl,
    Markers.inside_words]
  have lists := get_filter (Schema.coords M) (fun z => decide (own z.1=c))
    (fun z => ((ref z.1).fields fit dest H z.2).eval op)
  rw [lists,coord_values]
  rw [List.flatMap_map]

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySpanShape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box boxPart)

variable {C : ℕ} {S Orig : Type}

private theorem pos_cast {raw : List (Fin C × ℕ)} {c : Fin C} {a b : ℕ} (ab : a=b)
    (x : Position raw c a) (t : Position raw c a = Position raw c b) :
    (t.mp x).ordinal = x.ordinal := by subst b; rfl

private theorem pos_rec {raw : List (Fin C × ℕ)} {c : Fin C} {a b : ℕ} (h : a=b)
    (x : Position raw c a) : (h ▸ x : Position raw c b).ordinal = x.ordinal := by subst b; rfl

private theorem span_rec {raw : List (Fin C × ℕ)} {c : Fin C} {a b n : ℕ} (h : a=b)
    (x : Span raw c a n) :
    (h ▸ x : Span raw c b n).first.ordinal = x.first.ordinal ∧
    (h ▸ x : Span raw c b n).last.ordinal = x.last.ordinal := by subst b; exact ⟨rfl,rfl⟩

private theorem position_val {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (i : Fin xs.length) :
    (position c pre xs post split i).ordinal.val = pre.length+i.val := by subst raw; rfl

private theorem span_first {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (ne : 0<xs.length) :
    (span c pre xs post split ne).first.ordinal.val = pre.length := by
  exact position_val c pre xs post split ⟨0,ne⟩

private theorem span_last {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (ne : 0<xs.length) :
    (span c pre xs post split ne).last.ordinal.val = pre.length+(xs.length-1) := by
  unfold span
  simp only
  rw [pos_cast (by dsimp only; omega)]
  exact position_val c pre xs post split ⟨xs.length-1,by omega⟩

/-- Each cell header occupies exactly two raw words at its hardwired cell offset. -/
theorem Directory.header_ordinals (D : Directory S Orig C) (c : Fin C) :
    (D.headerSpan c).first.ordinal.val = c.val*2 ∧ (D.headerSpan c).last.ordinal.val = c.val*2+1 := by
  unfold Directory.headerSpan
  simp only
  rw [(span_rec _ _).1,(span_rec _ _).2,span_first,span_last]
  rw [constant_length _ _ _ 2 (fun _ => rfl)]
  simp

/-- A known box always occupies its static public range regardless of its cell. -/
theorem Directory.box_ordinals (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (known : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    (D.boxSpan i j fs known).first.ordinal.val = D.boxOffset i j ∧
    (D.boxSpan i j fs known).last.ordinal.val = D.boxOffset i j + ((fieldList factor fs).length-1) := by
  unfold Directory.boxSpan
  simp only [span_first,span_last,List.length_append,siteRows_length,headers_length,tag,List.length_map,
    Directory.boxOffset,true_and]

/-- The final reference joins raw ordinals in the static count and report sections. -/
theorem Directory.tail_ordinals (D : Directory S Orig C) (c : Fin C) :
    (D.tailSpan c).first.ordinal.val = D.countOffset c ∧
    (D.tailSpan c).last.ordinal.val = D.reportOffset c + ((fieldList vector (D.reports c)).length-1) := by
  unfold Directory.tailSpan
  simp only
  rw [pos_rec,pos_rec,span_first,span_last]
  simp only [List.length_append]
  rw [constant_length id (fun a => [(D.cellRecords a).length]) _ 1 (fun _ => rfl)]
  simp [Directory.countOffset,Directory.reportOffset,headers_length,counts_length,Directory.boxRows,
    Directory.recordRows,siteRows_length]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C p d k w u M : ℕ}

omit [Fintype E] in
private theorem values_length {N : ℕ} (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (op : E ⊕ Fin (2^p) → ℕ) (xs : List (Reference N E)) :
    (xs.flatMap (Reference.values fit dest H op)).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Reference.values]; omega

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryFixedReferences
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

variable {N M : ℕ} {Q : Type}

/-- The public-index transport is the ordinary type cast along the size equality. -/
theorem Reference.reindex_eq_cast (h : N=M) (r : Reference N Q) :
    r.reindex h = cast (congrArg (fun n => Reference n Q) h) r := by
  subst M
  cases r <;> rfl

namespace LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords

variable {E I Orig : Type} {s C : ℕ}

private theorem reindex_span {raw raw' : List (Fin C × ℕ)} {pos pos' n n' K : ℕ} {a b : Fin C}
    (sp : Span raw a pos n) (sp' : Span raw' b pos' n')
    (h : raw.length=K) (h' : raw'.length=K) (first : sp.first.ordinal.val=sp'.first.ordinal.val)
    (last : sp.last.ordinal.val=sp'.last.ordinal.val) :
    (sp.reference (E := Q)).reindex h = sp'.reference.reindex h' :=
  congrArg₂ Reference.words (Fin.ext first) (Fin.ext last)

private theorem original_ref (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) (q : Orig)
    (eqn : (D.boxes D.sites[i.val])[j.val] = Sum.inr q) : D.boxReference pin i j = .site (pin q) := by
  unfold Directory.boxReference
  split <;> rename_i e <;> rw [eqn] at e <;> cases e
  rfl

private theorem known_ref (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (eqn : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    D.boxReference pin i j = (D.boxSpan i j fs eqn).reference := by
  unfold Directory.boxReference
  split <;> rename_i e <;> rw [eqn] at e <;> cases e
  rfl

private theorem report_length (T : Template E I Orig s C) (args : E → ℕ) (c : Fin C) :
    (fieldList vector ((T.reports c).map (List.map args))).length =
      1+((T.reports c).map (fun v => v.length+1)).sum := by
  simp [fieldList,vector,List.length_flatMap,List.map_map,Function.comp_def,Nat.add_comm]

private theorem reference_payloads (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    {K : ℕ} (h : D.words.length=K) :
    (D.referenceRows pin).map (fun x => x.2.reindex h) =
      List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
      (List.ofFn (fun i : Fin D.sites.length => List.ofFn (fun j =>
        (D.boxReference pin i j).reindex h))).flatten ++
      (List.ofFn fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank]).flatten := by
  simp only [Directory.referenceRows,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,
    Directory.siteReferences,List.map_cons,List.map_nil,Reference.reindex,Span.reference]

/-- All public chunk intervals and private operand pins agree across every two
evaluations of the same template. The proof computes their raw source offsets. -/
theorem Template.reference_payloads_eq (T : Template E I Orig s C) (pin : Orig → Q)
    (o o' : Fin s → Fin C) (a a' : E → ℕ) (f f' : Fin s → I → ℕ) :
    ((T.directory o a f).referenceRows pin).map
      (fun x => x.2.reindex (T.wordCapacity o a f)) =
    ((T.directory o' a' f').referenceRows pin).map
      (fun x => x.2.reindex (T.wordCapacity o' a' f')) := by
  let D := T.directory o a f
  let G := T.directory o' a' f'
  let h := T.wordCapacity o a f
  let h' := T.wordCapacity o' a' f'
  have heads (c : Fin C) : (D.headerSpan c).reference.reindex h =
      ((G.headerSpan c).reference (E := Q)).reindex h' :=
    reindex_span _ _ _ _ ((D.header_ordinals c).1.trans (G.header_ordinals c).1.symm)
      ((D.header_ordinals c).2.trans (G.header_ordinals c).2.symm)
  have boxes (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) :
      (D.boxReference pin i j).reindex h = (G.boxReference pin i j).reindex h' := by
    cases eqn : (D.boxes D.sites[i.val])[j.val] with
    | inr q => rw [original_ref D pin i j q eqn,original_ref G pin i j q eqn]; rfl
    | inl fs =>
      rw [known_ref D pin i j fs eqn,known_ref G pin i j fs eqn]
      apply reindex_span
      · exact (D.box_ordinals i j fs eqn).1.trans (G.box_ordinals i j fs eqn).1.symm
      · exact (D.box_ordinals i j fs eqn).2.trans (G.box_ordinals i j fs eqn).2.symm
  have tails (c : Fin C) : (D.tailSpan c).reference.reindex h =
      ((G.tailSpan c).reference (E := Q)).reindex h' := by
    apply reindex_span
    · exact (D.tail_ordinals c).1.trans (G.tail_ordinals c).1.symm
    · rw [(D.tail_ordinals c).2,(G.tail_ordinals c).2]
      simp only [D,G,Directory.reportOffset,Template.directory,row_length,report_length]
  rw [reference_payloads,reference_payloads]
  change (List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
    (List.ofFn (fun i => List.ofFn (fun j => (D.boxReference pin i j).reindex h))).flatten ++
    (List.ofFn (fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank])).flatten) = _
  simp only [heads,boxes,tails]
  rfl

/-- The fixed operands denote the true linked public intervals of every input. -/
theorem Template.fixedReferences_eq (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.fixedReferences baseOwner pin = ((T.directory owner args fields).referenceRows pin).map fun x =>
      x.2.reindex (T.wordCapacity owner args fields) :=
  T.reference_payloads_eq pin baseOwner owner _ _ _ _

end LiveWords
end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryTotals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {C : ℕ} {S Orig : Type} {A : Type*}

/-- Each owned site table contributes its real entries once across all cells.
One may filter for private entries before taking this sum. -/
theorem owned_sum (sites : List S) (owner : S → Fin C) (values : S → List A) :
    (∑ c : Fin C, ((owned c owner sites).flatMap values).length) = (sites.flatMap values).length := by
  induction sites with
  | nil => simp [owned]
  | cons a sites ih =>
    have step (c : Fin C) : ((owned c owner (a::sites)).flatMap values).length =
        (if c=owner a then (values a).length else 0) + ((owned c owner sites).flatMap values).length := by
      by_cases h : c=owner a <;> simp [owned,h,Eq.comm (a:=owner a)]
    simp only [step,Finset.sum_add_distrib,ih,List.flatMap_cons,List.length_append]
    simp

end CellPacketGeometry.SiteWords

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet
variable {s C p d : ℕ} {E I Orig : Type}

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRegroup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {s C : ℕ} {Orig : Type} {A : Type*}

private theorem cell_group_counts (owner : Fin s → Fin C) (atSite : Fin s → Fin s)
    (vals : Fin s → List A) (xs : List (Fin s)) (c : Fin C) :
    (∑ a : Fin s, if owner a=c then ((owned a atSite xs).flatMap vals).length else 0) =
      ((owned c (owner ∘ atSite) xs).flatMap vals).length := by
  induction xs with
  | nil => simp [owned]
  | cons z xs ih =>
    have eqn (a : Fin s) : (if owner a=c then ((owned a atSite (z::xs)).flatMap vals).length else 0) =
        (if a=atSite z then (if owner (atSite z)=c then (vals z).length else 0) else 0) +
        (if owner a=c then ((owned a atSite xs).flatMap vals).length else 0) := by
      by_cases same : a=atSite z
      · subst a; by_cases h : owner (atSite z)=c <;> simp [owned,h]
      · simp [owned,same,Ne.symm same]
    simp only [eqn,Finset.sum_add_distrib,ih]
    by_cases h : owner (atSite z)=c <;> simp [owned,h]

/-- The regrouped directory has exactly the actual original merged number of rows
per cell. The key lookup binds each piece to the cell of its true site anchor. -/
theorem Directory.regroup_counts (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i) = D.owner i) (c : Fin C) :
    ((D.regroup anchor).cellRecords c).length = (D.cellRecords c).length := by
  have ow : D.owner ∘ anchor = D.owner := funext owner
  change ((owned c D.owner D.sites).flatMap (fun a => (owned a anchor D.sites).flatMap D.rows)).length = _
  rw [sites,← LiveWords.merged_length]
  unfold LiveWords.total
  rw [cell_group_counts,ow,←sites]
  rfl

/-- The source suffix and all box/header/count sections are literally preserved. -/
theorem Directory.regroup_sections (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i) = D.owner i) :
    (D.regroup anchor).headers = D.headers ∧ (D.regroup anchor).boxRows = D.boxRows ∧
      (D.regroup anchor).counts = D.counts ∧ (D.regroup anchor).reportRows = D.reportRows := by
  refine ⟨rfl,rfl,?_,rfl⟩
  simp only [Directory.counts,D.regroup_counts anchor sites owner]

private theorem select_piece (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) (a : Fin s)
    (owner : ∀ i, D.owner (anchor i)=D.owner i) :
    ((D.recordPieces anchor).filterMap fun z => if z.1=a then some z.2 else none) =
      tag (D.owner a) (((D.regroup anchor).rows a).flatMap record) := by
  unfold Directory.recordPieces Directory.regroup
  generalize D.sites = xs
  induction xs with
  | nil => simp [owned,tag]
  | cons i xs ih =>
    by_cases h : anchor i=a
    · have ow : D.owner i = D.owner a := (owner i).symm.trans (congrArg D.owner h)
      simp [List.filterMap_map,Function.comp_def,h,owned,tag,ow,List.flatMap_append]
      simpa [tag,owned,Function.comp_def] using ih
    · simp [List.filterMap_map,h,owned,ih]

/-- The exact site-major target of the Batcher pass, with chronological scalar
order within every site and its actual merged cell key. -/
theorem Directory.recordPieces_sorted (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i)=D.owner i) :
    (List.finRange s).flatMap (fun a => (D.recordPieces anchor).filterMap fun z => if z.1=a then some z.2 else none) =
      (D.regroup anchor).recordRows := by
  simp only [select_piece D anchor _ owner,Directory.recordRows,siteRows]
  change _ = D.sites.flatMap _
  rw [sites]
  rfl

/-- Both streams have the same number of scalar row words. -/
theorem Directory.regroup_record_length (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) : (D.regroup anchor).recordRows.length = D.recordRows.length := by
  let vals := fun i => (D.rows i).flatMap record
  have groups := owned_sum D.sites anchor vals
  have all : ((List.finRange s).flatMap (fun a => (owned a anchor D.sites).flatMap vals)).length =
      ∑ a : Fin s, ((owned a anchor D.sites).flatMap vals).length := by
    simp [List.length_flatMap,List.sum_ofFn,←List.ofFn_eq_map]
  simp only [Directory.recordRows,siteRows_length,Directory.regroup,List.flatMap_assoc]
  change (D.sites.map (fun a => ((owned a anchor D.sites).flatMap vals).length)).sum = _
  rw [show (D.sites.map (fun a => ((owned a anchor D.sites).flatMap vals).length)).sum =
      ((List.finRange s).flatMap fun a => (owned a anchor D.sites).flatMap vals).length by simp only [List.length_flatMap]; rw [sites]]
  rw [all,groups,List.length_flatMap]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRegroupRefs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet LiveWords

variable {s C : ℕ} {Orig E : Type}
variable (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
variable (allSites : D.sites = List.finRange s) (owns : ∀ i, D.owner (anchor i)=D.owner i)

include allSites owns in
/-- Sorting only the record block preserves the actual source capacity. -/
theorem Directory.regroup_wordCapacity : (D.regroup anchor).words.length = D.words.length := by
  obtain ⟨h,b,c,r⟩ := D.regroup_sections anchor allSites owns
  simp only [Directory.words,List.length_append,h,b,c,r,D.regroup_record_length anchor allSites]

/-- Every native descriptor belongs to the same real cell after the record sort,
including opaque private boxes and the three supplemental reservations. -/
theorem Directory.regroup_owners (pin : Orig → E) :
    ((D.regroup anchor).referenceRows pin).map Prod.fst = (D.referenceRows pin).map Prod.fst := by
  rw [OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords.referenceOwners,OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords.referenceOwners]
  rfl

include allSites in
/-- Stable reordering preserves every hardwired reference ordinal, the private
slot operand, the owner labels, and the numerical descriptor array capacity. -/
theorem Directory.regroup_refPayloads (pin : Orig → E) {K : ℕ} (h : D.words.length=K)
    (g : (D.regroup anchor).words.length=K) :
    (D.referenceRows pin).map (fun a => a.2.reindex h) =
      ((D.regroup anchor).referenceRows pin).map (fun a => a.2.reindex g) := by
  let G := D.regroup anchor
  have heads (c : Fin C) : (D.headerSpan c).reference.reindex h = ((G.headerSpan c).reference (E := E)).reindex g :=
    reindex_span _ _ _ _ ((D.header_ordinals c).1.trans (G.header_ordinals c).1.symm)
      ((D.header_ordinals c).2.trans (G.header_ordinals c).2.symm)
  have boxes (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) :
      (D.boxReference pin i j).reindex h = (G.boxReference pin i j).reindex g := by
    cases eqn : (D.boxes D.sites[i.val])[j.val] with
    | inr a =>
      rw [original_ref D pin i j a eqn,original_ref G pin i j a eqn]
      rfl
    | inl fs =>
      rw [known_ref D pin i j fs eqn,known_ref G pin i j fs eqn]
      exact reindex_span _ _ _ _ ((D.box_ordinals i j fs eqn).1.trans (G.box_ordinals i j fs eqn).1.symm)
        ((D.box_ordinals i j fs eqn).2.trans (G.box_ordinals i j fs eqn).2.symm)
  have lengths : (G.sites.map (fun i => ((G.rows i).flatMap record).length)).sum =
      (D.sites.map (fun i => ((D.rows i).flatMap record).length)).sum := by
    simpa only [Directory.recordRows,siteRows_length] using D.regroup_record_length anchor allSites
  have tails (c : Fin C) : (D.tailSpan c).reference.reindex h = ((G.tailSpan c).reference (E := E)).reindex g := by
    apply reindex_span
    · exact (D.tail_ordinals c).1.trans (G.tail_ordinals c).1.symm
    · rw [(D.tail_ordinals c).2,(G.tail_ordinals c).2]
      simp only [Directory.reportOffset,lengths]
      rfl
  rw [reference_payloads,reference_payloads]
  change (List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
    (List.ofFn (fun i => List.ofFn (fun j => (D.boxReference pin i j).reindex h))).flatten ++
    (List.ofFn (fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank])).flatten) = _
  simp only [heads,boxes,tails]
  rfl

end CellPacketGeometry.SiteWords

namespace CellPacketGeometry.LiveWords

open SiteWords
variable {s C : ℕ} {E I Orig Q : Type}

/-- The physical descriptor and private-slot gate table from the original fixed
template therefore also agrees exactly with the final site-major physical directory. -/
theorem Template.fixedReference_regroup (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) (anchor : Fin s → Fin s)
    (cell : ∀ i, owner (anchor i) = owner i) (i : Fin T.chunkLabels.length) :
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let nEq := ((D.regroup_wordCapacity anchor rfl cell).trans (T.wordCapacity owner args fields)).symm
    let mEq : T.chunkLabels.length = (G.referenceRows pin).length := by
      simpa only [List.length_map] using congrArg List.length
        ((T.chunkLabels_eval owner args fields pin).trans (D.regroup_owners anchor pin).symm)
    cast (congrArg (fun n => Reference n Q) nEq)
      ((T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)) =
        ((G.referenceRows pin).get (i.cast mEq)).2 := by
  intro D G nEq mEq
  have eqn := (T.fixedReferences_eq baseOwner owner pin args fields).trans
    (D.regroup_refPayloads anchor rfl pin (T.wordCapacity owner args fields) nEq.symm)
  have word := List.getElem_of_eq eqn (i.cast (T.fixedReferences_length baseOwner pin).symm).isLt
  simp only [List.getElem_map,Reference.reindex_eq_cast,Fin.val_cast] at word
  simp only [List.get_eq_getElem,Fin.val_cast,word,cast_cast]
  rfl

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteSort

open PackedHistogram ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {N M R p q k w start : ℕ} {E : Type*} [Fintype E]

private theorem packed_key (room : start+R ≤ N) (pad : Fin (2^q)) (x : Input N M R q k w E → Bool)
    (i : Fin (2^p)) : Stable.key ((packed room pad).eval x) i =
      key pad.val (fun a => value fun j => x (.inr (a,j))) i := by
  by_cases h : i.val<R
  · simp [Stable.key,packed,Frame.step_eval,load,h,key,StatementCircuit.Expr.eval]
  · simp [Stable.key,packed,Frame.step_eval,load,h,key,StatementCircuit.Expr.eval,value_encode]

private theorem packed_payload (room : start+R ≤ N) (pad : Fin (2^q)) (x : Input N M R q k w E → Bool)
    (i : Fin (2^p)) (hi : i.val < R) (j : Fin (w+k)) :
    (packed room pad).eval x (i,.inr j) =
      prepend (fun b => x (.inl (.inl (pos room ⟨i.val,hi⟩,.inl b))))
        (fun b => x (.inl (.inl (pos room ⟨i.val,hi⟩,.inr b)))) j := by
  simp only [packed,Frame.step_eval,load,hi,dite_eq_left,Sum.elim_inr,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq,combined]
  exact congrFun (prepend_map x _ _) j

/-- A single actual sorting permutation controls both the final-cell label and
the numerical word of every real record. Other source and descriptor pins retain
their original values. -/
theorem frame_values (room : start+R ≤ N) (fit : R ≤ 2^p) (pad : Fin (2^q))
    (x : Input N M R q k w E → Bool) (width : 2^p ≤ 2^(w+k)) :
    let out := (frame room fit pad).eval x
    let sites := fun i : Fin R => value fun j => x (.inr (i,j))
    ∃ π : Equiv.Perm (Fin (2^p)),
      Monotone (fun i => 2*key pad.val sites (π i)*2^p+(π i).val) ∧
      (∀ i : Fin R, ∀ h : (π (i.castLE fit)).val < R, ∀ j : Fin k ⊕ Fin w,
        out (.inl (pos room i,j)) = x (.inl (.inl (pos room ⟨(π (i.castLE fit)).val,h⟩,j)))) ∧
      (∀ i : Fin N, (i.val < start ∨ start + R ≤ i.val) → ∀ j : Fin k ⊕ Fin w,
        out (.inl (i,j)) = x (.inl (.inl (i,j)))) ∧
      ∀ z, out (.inr z) = x (.inl (.inr z)) := by
  intro out sites
  let y := (packed (p := p) room pad).eval x
  obtain ⟨π,hπ,word,_⟩ := sortedFrame_values y width
  have keys (i : Fin (2^p)) : Stable.key y i = key pad.val sites i := packed_key room pad x i
  refine ⟨π,?_,?_,?_,?_⟩
  · simpa only [keys] using hπ
  · intro i hi j
    let target := i.castLE fit
    have bits := congrFun (value_injective (w+k) (word target))
    have range : start ≤ (pos room i).val ∧ (pos room i).val-start<R := by simp [pos]
    have back : (⟨(pos room i).val-start,by omega⟩ : Fin (2^p)) = target := Fin.ext (by simp [pos,target])
    have op : output (q := q) (M := M) (E := E) (start := start) fit (.inl (pos room i,j)) =
        .inr (.inl target,j.elim (highPin w) (lowPin k)) := by simp [output,range,back]
    simp only [out,frame,Frame.select_eval,op,Frame.withInput_eval_inr,Frame.subst_eval]
    change (sortedFrame p q (w+k)).eval y (.inl target,_) = _
    rw [bits]
    dsimp only [y]
    rw [packed_payload room pad x (π target) hi]
    cases j <;> simp [target]
  · intro i outside j
    have skip : ¬(start ≤ i.val ∧ i.val-start<R) := by omega
    simp [out,frame,output,skip]
  · intro z; simp [out,frame,output]

end CellPacketGeometry.SiteSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryBufferedOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding RoutingISA.CellPacket

variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C p d k w M N : ℕ}

/-- Decode the two sorted banks in RAM solely from the word-by-word output of
the true joint geometry frame. The header and descriptor positions are taken
from their inverse-permutation banks. -/
theorem buffers_of_output (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (dest H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (upstream : Frame σ (Pins D.words.length M k w E)) (input : σ → Bool)
    (keysFit : C < 2^k) (sourceFit : dest+2^p < 2^w) (hd : 2^d ≤ 2^w) (header : H<2^w) (one : 1<2^w)
    (pw : ∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inl j))) = D.words[i.val].1.val)
    (words : ∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inr j))) = D.words[i.val].2)
    (pr : ∀ i : Fin M, value (fun j => upstream.eval input (.inr (.inl (i,j)))) = (own i).val)
    (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint (source C p d upstream) (expression C d fit dest H refs)).eval input (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^p)), Buffers D fit space dest H refs own
      (fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))) mem π := by
  let sourceFrame := source C p d upstream
  let expr := expression C d fit dest H refs
  let up := sourceFrame.eval input
  let raw := fun i => up (.inl i)
  let owner := fun i : Fin D.words.length => D.words[i.val].1
  let down := fun i : Fin (coords M).length => own ((coords M)[i.val]).1
  let arg := fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))
  obtain ⟨pk,pv,dk,rest⟩ := source_values (p := p) (d := d) upstream input owner own keysFit pw pr
  have hp : 2^p ≤ 2^w := by omega
  obtain ⟨π,rank,wp,rp,second⟩ := joint_values sourceFrame expr input hp hd
  obtain ⟨τ,order,wd,rt⟩ := second (fun i => expression_fits fit dest H refs up π i sourceFit header one)
  let K := fun i : Fin (2^d) => value fun j => up (.inr (.inl (i,j)))
  have pkey : Stable.key raw = fun i => Markers.key owner (Markers.row C D.words.length i.val) := funext pk
  have pword : Stable.weight raw = fun i => Markers.word (fun j : Fin D.words.length => D.words[j.val].2)
      (Markers.row C D.words.length i.val) := funext fun i => (pv i).trans
        (congrArg (fun g => Markers.word g (Markers.row C D.words.length i.val)) (funext words))
  have dkey : K = fun i => Markers.key down (Markers.row C (coords M).length i.val) := funext dk
  have op : operands up π = Sum.elim arg (fun j => (π.symm j).val) := by
    funext e
    cases e with
    | inl v => exact congrArg value (funext fun j => rest (.inl (v,j)))
    | inr j => rfl
  have pos (i : Fin (2^p)) : mem (dest+(2^p+i.val)) = (π.symm i).val :=
    (output (outputIndex (.inl (.inr i)))).trans (rp i)
  change Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) at rank
  refine ⟨π,⟨by simpa only [pkey] using rank,pos,?_,?_⟩⟩
  · intro c
    have same : Stable.key raw (Markers.start fit c) = Stable.key raw (Markers.stop fit c) := by rw [pkey]; simp [Markers.key]
    obtain ⟨size,stored⟩ := range_read (Stable.key raw) (Stable.weight raw) mem dest π rank
      (fun i => (output (outputIndex (.inl (.inl i)))).trans (wp i)) pos _ _ same
    rw [pkey,pword,publicArray] at stored
    rw [pkey] at size
    have len := congrArg List.length (publicArray D fit c)
    simp only [List.length_map] at len
    exact ⟨size.trans len,stored⟩
  · intro c
    have vals (i : Fin (2^d)) : mem (descriptorBank dest p+i.val) = (expr (τ i)).eval (operands up π) := by
      simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,Sum.map_inl,
        finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,Fin.val_natAdd,Fin.val_castAdd] using
        (output (outputIndex (.inr (.inl i)))).trans (wd i)
    have positions (i : Fin (2^d)) : mem (descriptorBank dest p+(2^d+i.val)) = (τ.symm i).val := by
      simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd] using
        (output (outputIndex (.inr (.inr i)))).trans (rt i)
    have same : K (Markers.start space c) = K (Markers.stop space c) := by rw [dkey]; simp [Markers.key]
    obtain ⟨size,stored⟩ := range_read K (fun i => (expr i).eval (operands up π)) mem (descriptorBank dest p)
      τ order vals positions _ _ same
    rw [dkey,op] at stored
    have selected := descriptorSection fit space dest H own refs c (Sum.elim arg (fun j => (π.symm j).val))
    rw [selected] at stored
    rw [dkey] at size
    have len := congrArg List.length selected
    simp only [List.length_map,OAI.Computability.BorderVNP.CellPacketGeometry.Schema.values_length] at len
    exact ⟨by simpa only [List.length_map] using size.trans len,stored⟩

/-- Instantiate a fixed geometry frame on the branch whose source ordinals and
true descriptor operands it represents. The RAM evidence is only the frame's
public output words in their canonical bank order. -/
theorem fixed_buffers_of_output (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (dest H : ℕ) (refs : Fin M → Reference N E) (up : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (keysFit : C<2^k) (sourceFit : dest+2^p<2^w) (hd : 2^d≤2^w) (header : H<2^w) (one : 1<2^w)
    (D : SiteWords.Directory S Orig C) (pin : Orig → E)
    (nEq : N = D.words.length) (mEq : M = (D.referenceRows pin).length)
    (same : ∀ i, cast (congrArg (fun n => Reference n E) nEq) (refs i) = ((D.referenceRows pin).get (i.cast mEq)).2)
    (words : ∀ i : Fin N, (D.words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (value (fun j => up.eval x (.inl (i,.inl j))),value (fun j => up.eval x (.inl (i,.inr j)))))
    (owners : ∀ i, value (fun j => up.eval x (.inr (.inl (i,j)))) = ((D.referenceRows pin).get (i.cast mEq)).1.val)
    (mem : ℕ → ℕ) (output : ∀ i : Fin (Total p d), mem (dest+i.val) =
      value (fun j => (joint (source C p d up) (expression C d fit dest H refs)).eval x (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^p)), Buffers D (nEq ▸ fit) (mEq ▸ space) dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) (fun e => value fun j => up.eval x (.inr (.inr (.inl (e,j))))) mem π := by
  subst N
  subst M
  have href : refs = fun i => ((D.referenceRows pin).get i).2 := funext same
  subst refs
  have both i := words i
  simp only [List.getElem?_eq_getElem (Fin.isLt _),Option.map_some,Option.some.injEq,Prod.mk.injEq] at both
  exact buffers_of_output D fit space dest H _ _ up x keysFit sourceFit hd header one
    (fun i => (both i).1.symm) (fun i => (both i).2.symm) owners mem output

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse BankPacket Word

private theorem plain_move (off id : ℕ) (xs : List ℕ) :
    (plain xs).map (fun w => w.1.move off id w.2) = xs := by
  simp [plain,List.map_map,Function.comp_def,Kind.move]

/-- The final address pass writes the exact canonical words of the relocated row. -/
theorem marked_move (off id : ℕ) (r : Record) :
    (marked r).map (fun w => w.1.move off id w.2) = Packet.record ((r.shift off).rebaseBox id) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [marked,Record.shift,Record.rebaseBox,Packet.record,Packet.fieldList,Packet.vector,
      List.map_append,List.map_cons,plain_move,List.map_flatMap,List.flatMap_map,List.length_map]
    congr 2

variable {I : Type*}

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryBankPlaced
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word Inherited CellSparse

variable {I : Type*}

private theorem port_placed (x : I → ℕ) (off : WidthExpr I) (p : PortCode I) :
    (p.placed off).read x = (p.read x).shift (off.eval x) := rfl

private theorem route_placed (x : I → ℕ) (off : WidthExpr I) (r : RouteCode I) :
    (r.placed off).read x = (r.read x).shift (off.eval x) := rfl

/-- Compiling the final placement is exactly the semantic relocation of the frozen row. -/
theorem RecordCode.placed_read (x : I → ℕ) (off idx : WidthExpr I) (r : RecordCode I) :
    (r.placed off idx).read x = ((r.read x).shift (off.eval x)).rebaseBox (idx.eval x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs => simp [placed,read,Record.shift,Record.rebaseBox,List.map_map,Function.comp_def,port_placed,route_placed]

/-- The scalar address tags are precisely those used by the true physical relocation pass. -/
theorem RecordCode.placed_words (off idx : WidthExpr I) (r : RecordCode I) :
    (r.placed off idx).words = (markedCode r).map (placedWord off idx) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    have raw (xs : List (WidthExpr I)) : (rawCode xs).map (placedWord off idx) = xs := by
      simp [rawCode,List.map_map,Function.comp_def,placedWord]
    have port (z : PortCode I) : (portCode z).map (placedWord off idx) = OAI.Computability.BorderVNP.Packing.BankPacket.portWords (z.placed off) := rfl
    have route (z : RouteCode I) : (routeCode z).map (placedWord off idx) = OAI.Computability.BorderVNP.Packing.BankPacket.routeWords (z.placed off) := rfl
    simp [placed,words,markedCode,List.map_flatMap,List.flatMap_map,raw,port,route,placedWord]

end Packing.BankPacket

namespace Packing.BankJoint

open BankPacket Crossing Shortening.StaticRows CellSparse Word

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedEndpointViews
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews
open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

omit [Fintype σ] in
/-- A complete physical directory supplies every field consumed by the virtual scan. -/
theorem EndpointData.of_rep {cell : N.Site → Fin C} {aux : N.Site → ℕ} {x : σ → Bool}
    (h : Represents N cell aux siteID edgeID portID F x) : EndpointData N F siteID edgeID portID x :=
  ⟨h.src,h.dst,h.attach,h.edge,h.port,h.edgeHole,h.portHole⟩

variable {x : σ → Bool} (h : EndpointData N F siteID edgeID portID x)

variable [Fintype P] (fit : ∀ v, incoming N v < 2^w)
include h fit

/-- The exact incoming width is available before any per-site auxiliary width has been installed. -/
theorem input_size (v : N.Site) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,siteID v)),j)) = incoming N v := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (OAI.Computability.BorderVNP.Packing.Inherited.Views.capacity N siteID fit) (siteID v) 2
  simpa [Views.frame,incoming,siteSize,guessed_relabel,supplied_relabel] using hv

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySiteSplice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteSort

open ParseBatchSort VPVNP.VerifierNetwork
variable {s C N M R p q k w start : ℕ} {E : Type*} [Fintype E]

private theorem middle {A : Type*} (pre body post : List A) (j : ℕ) (hj : j<body.length) :
    (pre++body++post)[pre.length+j]? = body[j]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

private theorem outer {A : Type*} (pre old new post : List A) (same : old.length=new.length) (i : ℕ)
    (outside : i < pre.length ∨ pre.length + old.length ≤ i) :
    (pre++old++post)[i]? = (pre++new++post)[i]? := by
  rcases outside with early | late
  · rw [List.append_assoc,List.append_assoc,List.getElem?_append_left early,List.getElem?_append_left early]
  · rw [List.getElem?_append_right (by simp only [List.length_append]; omega),
      List.getElem?_append_right (by simp only [List.length_append]; omega)]
    simp [same]

/-- Reconstruct the whole actual source column after the site sort, including
the unchanged source prefix and suffix. Only site IDs and the original physical
scalar words enter the table. The stable permutation is computed by its gates. -/
theorem splice_values (pre post : List (Fin C × ℕ)) (raw : List (Fin s × (Fin C × ℕ)))
    (nPre : pre.length=start) (nRaw : raw.length=R) (room : start+R ≤ N) (fit : R ≤ 2^p)
    (pad : s < 2^q) (x : Input N M R q k w E → Bool) (width : 2^p ≤ 2^(w+k))
    (fields : ∀ i : Fin N, (pre++raw.map Prod.snd++post)[i.val]?.map (fun z => (z.1.val,z.2)) =
      some (pair (fun z => x (.inl z)) i))
    (sites : ∀ i : Fin R, (raw[i.val]?).map (fun z => z.1.val) = some (value fun j => x (.inr (i,j)))) :
    let result := (frame room fit ⟨s,pad⟩).eval x
    let sorted := (List.finRange s).flatMap fun a => raw.filterMap fun z => if z.1=a then some z.2 else none
    (∀ i : Fin N, (pre++sorted++post)[i.val]?.map (fun z => (z.1.val,z.2)) = some (pair result i)) ∧
      ∀ z, result (.inr z) = x (.inl (.inr z)) := by
  subst start R
  intro result sorted
  obtain ⟨π,order,moved,kept,rest⟩ := frame_values room fit ⟨s,pad⟩ x width
  have row (i : Fin raw.length) : value (fun j => x (.inr (i,j))) = raw[i.val].1.val := by
    simpa only [List.getElem?_eq_getElem i.isLt,Option.map_some,Option.some.injEq] using (sites i).symm
  have keys (i : Fin (2^p)) : key s (fun a => value fun j => x (.inr (a,j))) i = SiteOrder.rowKey raw i.val := by
    simp only [key,SiteOrder.rowKey,row]
  simp only [keys] at order
  have len : sorted.length = raw.length := SiteOrder.sorted_prefix_length raw fit π order
  refine ⟨fun i => ?_,rest⟩
  by_cases h : pre.length ≤ i.val ∧ i.val-pre.length < raw.length
  · let j : Fin raw.length := ⟨i.val-pre.length,h.2⟩
    have dest : pos room j = i := Fin.ext (by simp [pos,j]; omega)
    obtain ⟨hi,selected⟩ := SiteOrder.sorted_prefix_get raw fit π order j
    let src : Fin raw.length := ⟨(π (j.castLE fit)).val,hi⟩
    have source := fields (pos room src)
    change (pre++raw.map Prod.snd++post)[pre.length+src.val]?.map _ = _ at source
    rw [middle _ _ _ _ (by simp),List.getElem?_map,List.getElem?_eq_getElem src.isLt,
      Option.map_some,Option.map_some,Option.some.injEq] at source
    rw [← dest]
    change (pre++sorted++post)[pre.length+j.val]?.map _ = _
    rw [middle _ _ _ _ (j.isLt.trans_le len.ge),selected,Option.map_some,Option.some.injEq]
    have eqn : pair result (pos room j) = pair (fun z => x (.inl z)) (pos room src) :=
      Prod.ext (congrArg value (funext fun a => moved j hi (.inl a)))
        (congrArg value (funext fun a => moved j hi (.inr a)))
    exact source.trans eqn.symm
  · have outside : i.val < pre.length ∨ pre.length+raw.length ≤ i.val := by omega
    have old := fields i
    rw [outer pre (raw.map Prod.snd) sorted post (by simpa using len.symm) i.val (by simpa using outside)] at old
    have eqn : pair result i = pair (fun z => x (.inl z)) i :=
      Prod.ext (congrArg value (funext fun a => kept i outside (.inl a)))
        (congrArg value (funext fun a => kept i outside (.inr a)))
    exact old.trans (congrArg some eqn.symm)

end CellPacketGeometry.SiteSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryOrderedPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork SiteWords
variable {s C k w q b : ℕ} {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I]

/-- Each physical word is now the word of the true final site-major directory.
Only the original public numerical fields, real site ID pins and live cell
labels are needed. The record block may contain repeated equal words. -/
theorem Template.orderedPins_values (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (wide : 2^b ≤ 2^(w+k))
    (x : σ → Bool) (owner : Fin s → Fin C) (anchor : Fin s → Fin s)
    (linked : ∀ i, owner (anchor i) = owner i)
    (real : ∀ i, value (fun j => anchors.eval x (i,j)) = (anchor i).val) :
    let g := up.eval x
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let f := (T.orderedPins up anchors baseOwner fit pad).eval x
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) → C < 2^k →
    (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    (∀ i : Fin T.atoms.length, (G.words[i.val]?).map (fun z => (z.1.val,z.2)) = some (SiteSort.pair f i)) ∧
      ∀ z, f (.inr z) = (T.sourcePins up).eval x (.inr z) := by
  intro g args fields D G f keys keysFit boxes rows fits literals
  let data := (withAnchors T up anchors).eval x
  let pre := D.headers++D.boxRows++D.counts
  let raw := D.recordPieces anchor
  have left (z) : data (.inl z) = (T.sourcePins up).eval x z := by simp [data,withAnchors]
  have right (i : Fin T.recordSlots.length) (j) :
      data (.inr (i,j)) = anchors.eval x (T.recordSlots.get i,j) := by simp [data,withAnchors]
  have trueWord := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2 x owner keys keysFit boxes rows fits literals
  have nums (i : Fin T.atoms.length) :
      (pre++raw.map Prod.snd++D.reportRows)[i.val]?.map (fun z => (z.1.val,z.2)) =
        some (SiteSort.pair (fun z => data (.inl z)) i) := by
    simp only [raw,D.recordPieces_words,pre,SiteSort.pair,left]
    exact trueWord.1 i
  have ids (i : Fin T.recordSlots.length) : (raw[i.val]?).map (fun z => z.1.val) =
      some (value fun j => data (.inr (i,j))) := by
    have key := congrArg (fun ys : List (Fin s) => ys[i.val]?) (T.recordSlots_keys (cells := owner) anchor args fields)
    have bound : i.val < raw.length := (T.recordSlots_length (owner := owner) anchor args fields).symm ▸ i.isLt
    change (raw[i.val]?).map _ = _
    change (T.recordSlots.map anchor)[i.val]? = (raw.map Prod.fst)[i.val]? at key
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,Option.map_some,
      Option.some.injEq] at key
    simp only [List.getElem?_eq_getElem bound,Option.map_some,right,real,List.get_eq_getElem,key]
  obtain ⟨ordered,rest⟩ := SiteSort.splice_values pre D.reportRows raw (T.recordStart_eq owner args fields)
    (T.recordSlots_length anchor args fields) (T.recordRoom baseOwner) fit pad data wide nums ids
  obtain ⟨headers,boxRows,counts,report⟩ := D.regroup_sections anchor rfl linked
  have words : pre++((List.finRange s).flatMap (fun a => raw.filterMap (fun z => if z.1=a then some z.2 else none)))++
      D.reportRows = G.words := by
    rw [D.recordPieces_sorted anchor rfl linked]
    simp only [G,Directory.words,headers,boxRows,counts,report,pre]
  have ef : f = (SiteSort.frame (T.recordRoom baseOwner) fit ⟨s,pad⟩).eval data := by
    funext z
    exact Frame.subst_eval _ _ _ _
  rw [ef]
  refine ⟨?_,fun z => (rest z).trans (left (.inr z))⟩
  intro i
  have read := ordered i
  rw [words] at read
  exact read

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedTieFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
    (v : {v : N.Site // cell v = c})

/-- The physical cable or port word ends within the owning cell's three allocated regions. -/
theorem physicalStart_end_le (r : Row N v.val) :
    physicalStart N cell c edgeID portID state v r + width N v.val r ≤
      guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c := by
  let aux := fun u => (state u).size
  cases r with
  | inl e =>
    change wireBase N cell c edgeID portID aux v e + N.width e.val ≤
      externalBase N cell c aux + suppliedSize N cell c
    unfold wireBase
    split
    · apply (CellSlabs.end_le_capacity _ _ _).trans
      change guessedSize N cell c ≤ guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c
      omega
    · rw [Nat.add_assoc]
      exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _
  | inr p =>
    change portBase N cell c edgeID portID aux v p + bits p.val ≤
      externalBase N cell c aux + suppliedSize N cell c
    rw [portBase,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- The staged copy of the row ends within the site's actual allocated slab. -/
theorem stagedStart_end_le (hin : (state v.val).incoming = incoming N v.val) (r : Row N v.val) :
    siteBase N cell c siteID (fun u => (state u).size) v + (state v.val).work +
      localStart N edgeID portID v.val r + width N v.val r ≤
      guessedSize N cell c + siteSize N cell c (fun u => (state u).size) := by
  have localEnd : localStart N edgeID portID v.val r + width N v.val r ≤ incoming N v.val := by
    cases r with
    | inl e => exact wireEnd_le N edgeID portID v.val e
    | inr p => exact portEnd_le N edgeID portID v.val p
  have h := siteBase_fits N cell c siteID (fun u => (state u).size) v
  change siteBase N cell c siteID (fun u => (state u).size) v + ((state v.val).work+(state v.val).incoming) ≤ _ at h
  rw [hin] at h
  omega

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankSortedCell
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse InheritedBank CellAddresses BankBoxOrdinal
open scoped Classical

variable {V : Type} {s : ℕ} (row : V ↪ Fin s) (owner : Fin s → ℕ)

/-- Sorting the padded physical slots gives precisely the fragments of the
occupied sites selected at this cell. -/
theorem sorted_fragments {α : Type*} (data : V → List α) (c : ℕ) :
    table owner (slots row data) c = (sites row owner c).flatMap data := by
  rw [table_eq_filtered,sites]
  generalize (List.finRange s).filter (fun i => decide (owner i = c)) = is
  induction is with
  | nil => rfl
  | cons i is ih => cases he : Function.partialInv row i <;> simp [slots,he] at ih ⊢ <;> exact ih

variable {D n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (state : N.Site → Site)

/-- The exact private table of the final packet is the stable owner table
computed from the padded site rows. -/
theorem directory_boxes (c : ℕ) (reports : List (List ℕ)) :
    (directory owner N cell siteID edgeID portID state c reports).boxes =
      table owner (slots siteID fun u => (state u).boxes) c :=
  (sorted_fragments siteID owner _ c).symm

/-- The final packet's records have the actual padded public row order. -/
theorem directory_rows (c : ℕ) (reports : List (List ℕ)) :
    (directory owner N cell siteID edgeID portID state c reports).records =
      table owner (slots siteID fun v => (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++
        binding N cell siteID edgeID portID state v) c :=
  (sorted_fragments siteID owner _ c).symm

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRecordTags
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word

private theorem route_tags (r : Route) : (OAI.Computability.BorderVNP.Packing.Inherited.route r).map Prod.fst = routeTags := rfl

/-- The previously verified frozen-site scalar annotation is exactly this fixed format. -/
theorem marked_tags (r : Record) : (marked r).map Prod.fst = (shape r).tags := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    have routes : (rs.flatMap OAI.Computability.BorderVNP.Packing.Inherited.route).map Prod.fst = (List.replicate rs.length routeTags).flatten := by
      simp only [List.map_flatMap,route_tags]
      rw [List.flatMap_def]
      simp
    simp [marked,shape,Shape.tags,List.map_append,OAI.Computability.BorderVNP.Packing.Inherited.plain,OAI.Computability.BorderVNP.Packing.Inherited.port,List.map_map,Function.comp_def,routes]

private theorem route_count (n : ℕ) :
    (List.replicate n routeTags).flatten.count Kind.bitAddress = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.count_append,ih]
    change 2+2*n = 2*(n+1)
    omega

private theorem plain_count (n : ℕ) : (List.replicate n Kind.plain).count Kind.bitAddress = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.count_cons]
    exact ih

/-- Every legal canonical sparse format is decoded correctly, including empty
histograms and empty route lists. -/
theorem decode_tags (s : Shape) : decodeShape s.tags = s := by
  cases s with
  | zero | equal | box => rfl
  | profile h r =>
    let ts := (Shape.profile h r).tags
    have len : ts.length = 8+h+8*r := by simp [ts,Shape.tags,routeTags,Nat.mul_comm]; omega
    have count : ts.count .bitAddress = 1+2*r := by
      simp only [ts,Shape.tags,List.count_append,plain_count,route_count]
      rfl
    have first : ts[1]? = some .plain := rfl
    have third : ts[2]? = some .bitAddress := rfl
    change decodeShape ts = _
    rw [decodeShape]
    simp only [first,third,reduceCtorEq,Option.some.injEq,ite_false,ite_true,count,len]
    congr 1 <;> omega

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddressCircuit PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {s m np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s m np C d k w σ) (work : Fin s → Fin w → σ)

variable (occupied : Fin m → σ) (portUsed : Fin np → Bool)

/-- The native enable test uses the true live flag and suppresses only a second endpoint of a loop. -/
theorem input_flag (x : σ → Bool) (r : Row m np) :
    (inputs F work occupied portUsed).eval x (r,.inl ()) = true ↔
    r.elim (fun p => x (occupied p.1) = true ∧ (p.2 = true ∨
      value (x ∘ F.ptr (Layer.edgeEnd p.1 true)) ≠ value (x ∘ F.ptr (Layer.edgeEnd p.1 false))))
      (fun p => portUsed p = true) := by
  have diff (i : Fin m) : (different F i).eval ((pins F work).eval x) = true ↔
      value (x ∘ F.ptr (Layer.edgeEnd i true)) ≠ value (x ∘ F.ptr (Layer.edgeEnd i false)) := by
    simp only [different,StatementCircuit.Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
    apply not_congr
    rw [OAI.Computability.BorderVNP.ParseRecords.eqWord_eval]; simp [wordValue,ptr,pins,front,StatementCircuit.Expr.eval,Function.comp_def]
  rcases r with ⟨i,side⟩ | p
  · have read : (pins F work).eval x (.inl (.inl (occupied i))) = x (occupied i) := by simp [pins,front]
    cases side <;> simp [inputs,select,active,StatementCircuit.Expr.eval,diff,read]
  · simp [inputs,select,active,StatementCircuit.Expr.eval]

/-- The owner field is the actual site pointer, retained for stable site-major ordering. -/
theorem input_owner (x : σ → Bool) (r : Row m np) :
    value (fun j => (inputs F work occupied portUsed).eval x (r,.inr (.inl j))) =
      value (x ∘ F.ptr (Subdivision.Gates.oldEnd r)) := by
  simp [inputs,select,ptr,pins,front,StatementCircuit.Expr.eval,Function.comp_def]

/-- The computed site prefix at a real endpoint reads the same physical scan as its canonical word. -/
theorem stage_read (x : σ → Bool) (r : Row m np) (v : Fin s)
    (hv : value (x ∘ F.ptr (Subdivision.Gates.oldEnd r)) = (F.sites v).val) :
    args F work occupied portUsed x r .work =
      value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl v),j)) := by
  let u := Subdivision.Gates.oldEnd r
  have h := PackedLookup.lookup_value (layout (Fin s) (End m np)) F.sites
    (fun (v : Fin s) (j : Fin w) => StatementCircuit.Expr.input (.inr (.inr (.inl (.inr (.inl v),j)))))
    (fun u j => .input (.inl (F.ptr u j))) ((front F work).eval x) (Subdivision.Gates.oldEnd r) v
  have hp : wordValue ((front F work).eval x) (fun j => .input (.inl (F.ptr u j))) = (F.sites v).val := by
    simpa [front,wordValue,StatementCircuit.Expr.eval,Function.comp_def,u] using hv
  simpa only [args,inputs,Frame.step_eval,select,operand,StatementCircuit.Expr.eval,pins,Frame.subst_eval,
    Frame.withInput_eval_inr,sitePrefixes,wordValue,front,parallelFrame_eval_inr,parallelFrame_eval_inl] using h hp

/-- Reading the five remaining inputs uses the work lookup and the two shared
scans. No per-lane circuit appears in this row. -/
theorem other_reads (x : σ → Bool) (r : Row m np) :
    let a := args F work occupied portUsed x r
    let u := Subdivision.Gates.oldEnd r
    a .oldBase = value (fun j => (Layer.prefixFrame F work).eval x (u,j)) ∧
    a .clip = value (fun j => (Views.frame F).eval x (.inl u,j)) ∧
    a .extent = 0 ∧
    a .newBase = value (fun j => (CellAddressViews.frame F).eval x (.inl u,j)) ∧
    a .width = value (fun j => x (r.elim (fun t => F.edgeWidth t.1 j) (fun p => F.portWidth p j))) := by
  simp only [args,inputs,select,operand,pins,front,Frame.step_eval,Frame.subst_eval,
    StatementCircuit.Expr.eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr,parallelFrame_eval_inl,
    parallelFrame_eval_inr,OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value,true_and]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRecordPositions
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open CellSparse Word Inherited
variable {I : Type*}

private theorem routeAt_read (f : Fin 8 → WidthExpr I) (x : I → ℕ) (r : Route)
    (h : ∀ j, (f j).eval x = (Packet.route r)[j.val]?.getD 0) : (routeAt f).read x = r := by
  simp only [routeAt,RouteCode.read,PortCode.read,h]
  cases r with
  | mk t l a b => cases a; cases b; rfl

private theorem block_field {A B : Type*} (xs : List A) (block : A → List B) (n : ℕ)
    (size : ∀ a, (block a).length=n) (i : Fin xs.length) (j : Fin n) :
    (xs.flatMap block)[i.val*n+j.val]? = (block xs[i.val])[j.val]? := by
  induction xs with
  | nil => exact i.elim0
  | cons a xs ih =>
    refine Fin.cases ?_ (fun b => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [size]; exact j.isLt)]
    · simp only [Fin.val_succ,List.flatMap_cons,List.getElem_cons_succ,Nat.succ_mul]
      rw [List.getElem?_append_right (by rw [size]; omega),size]
      convert ih b using 2; omega

/-- The positional wire template reconstructs the complete true row from its
canonical scalar fields, in particular every histogram and both ports of each route. -/
theorem code_read (r : Record) (f : ℕ → WidthExpr I) (x : I → ℕ)
    (fields : ∀ j, (f j).eval x = (Packet.record r)[j]?.getD 0) :
    ((shape r).code f).read x = r := by
  cases r with
  | zero n w p => simp only [shape,Shape.code,portAt,RecordCode.read,PortCode.read,fields]; cases p; rfl
  | equal n w a b => simp only [shape,Shape.code,portAt,RecordCode.read,PortCode.read,fields]; cases a; cases b; rfl
  | box i b n d => simp only [shape,Shape.code,RecordCode.read,fields]; rfl
  | profile n p w hist rs =>
    let r := Record.profile n p w hist rs
    let lead := [3,n,p.base,p.copyStride,p.laneStride,w,hist.length]
    have data : Packet.record r = lead++hist++([rs.length]++rs.flatMap Packet.route) := by
      simp [r,lead,Packet.record,Packet.port,Packet.vector,Packet.fieldList]
    have hHist (i : Fin hist.length) : (f (7+i.val)).eval x = hist[i.val] := by
      rw [fields]
      change ((Packet.record r)[7+i.val]?).getD 0 = _
      rw [data,List.append_assoc,List.getElem?_append_right (by simp [lead]),show 7+i.val-lead.length=i.val by simp [lead],
        List.getElem?_append_left i.isLt,List.getElem?_eq_getElem i.isLt,Option.getD_some]
    have histogram : (List.ofFn fun j : Fin hist.length => f (7+j.val)).map (WidthExpr.eval x) = hist := by
      apply List.ext_getElem
      · simp
      · intro j hj h; simp only [List.getElem_map,List.getElem_ofFn]; exact hHist ⟨j,h⟩
    have hRoute (i : Fin rs.length) (j : Fin 8) :
        (f (8+hist.length+i.val*8+j.val)).eval x = (Packet.route rs[i.val])[j.val]?.getD 0 := by
      rw [fields]
      change ((Packet.record r)[8+hist.length+i.val*8+j.val]?).getD 0 = _
      rw [data,List.getElem?_append_right (by simp [lead]; omega)]
      have ix : 8+hist.length+i.val*8+j.val-(lead++hist).length = 1+(i.val*8+j.val) := by simp [lead]; omega
      rw [ix,List.getElem?_append_right (by simp),show 1+(i.val*8+j.val)-[rs.length].length=i.val*8+j.val by simp,
        block_field rs Packet.route 8 (fun _ => rfl) i j]
    have routes : (List.ofFn fun i : Fin rs.length => routeAt (fun j => f (8+hist.length+i.val*8+j.val))).map
        (RouteCode.read x) = rs := by
      apply List.ext_getElem
      · simp
      · intro j hj h; simp only [List.getElem_map,List.getElem_ofFn]; exact routeAt_read _ x rs[j] (hRoute ⟨j,h⟩)
    simp only [shape,Shape.code,RecordCode.read,portAt,PortCode.read,fields,histogram,routes]
    cases p
    rfl

/-- Any stored array with the real tagged scalar sequence of a mathematical
row yields exactly that row, including when different roles have equal values. -/
theorem fromTags_read (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ) (r : Record)
    (trueRow : List.ofFn (fun i : Fin ts.length => (ts[i.val],x (pin i))) = marked r) :
    (fromTags ts pin).read x = r := by
  have tagged := congrArg (List.map Prod.fst) trueRow
  simp only [List.map_ofFn,Function.comp_def,marked_tags,List.ofFn_getElem] at tagged
  have hwords : (marked r).map Prod.snd = Packet.record r := by
    have h := marked_move 0 0 r
    have move (a : Kind × ℕ) : a.1.move 0 0 a.2 = a.2 := by cases a with | mk t v => cases t <;> simp [Kind.move]
    rw [show (fun a : Kind × ℕ => a.1.move 0 0 a.2) = Prod.snd from funext move] at h
    have zero : (r.shift 0).rebaseBox 0=r := by
      cases r with
      | zero n w p => cases p; simp [Record.shift,Port.shift,Record.rebaseBox]
      | equal n w p q => cases p; cases q; simp [Record.shift,Port.shift,Record.rebaseBox]
      | box => simp [Record.shift,Record.rebaseBox]
      | profile n p w h rs =>
        cases p
        have rt (u : Route) : u.shift 0 = u := by cases u; simp [Route.shift,Port.shift]
        simp [Record.shift,Record.rebaseBox,Port.shift,rt]
    simpa only [zero] using h
  have vals := congrArg (List.map Prod.snd) trueRow
  simp only [List.map_ofFn,Function.comp_def,hwords] at vals
  unfold fromTags
  rw [(congrArg decodeShape tagged).trans (decode_tags (shape r))]
  apply code_read
  intro j
  have hv := congrArg (fun xs : List ℕ => xs[j]?.getD 0) vals
  by_cases h : j<ts.length <;> simpa [fieldOf,h,WidthExpr.eval,List.getElem?_ofFn] using hv

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse BankPacket Word ParseBatchSort
variable {R B V I : Type*} {d : ℕ}

/-- The selected real records are precisely the stored image of this site. -/
theorem Schema.selected_read (S : Schema R B) (x : Pins R B d → Bool) (k : ℕ) :
    (S.selected x k).map (S.read x) = S.atSite x k := by
  unfold Schema.selected Schema.atSite
  generalize S.rows = xs
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    cases h : x (.inl (r,.inl ())) <;> by_cases live : owner x r=k <;> simp [h,live,ih]

private theorem map_pair {A Q U : Type*} (f : R → A) (g : Q → A) (p : R → U) (q : Q → U)
    (h : ∀ a b, f a=g b → p a=q b) (xs : List R) (ys : List Q)
    (equal : xs.map f=ys.map g) : xs.map p=ys.map q := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at equal
    | cons b ys =>
      simp only [List.map_cons,List.cons.injEq] at equal ⊢
      exact ⟨h a b equal.1,ih ys equal.2⟩

/-- A true selected tagged row section determines its entire typed record list. -/
theorem Schema.typed_section (S : Schema R B) (x : Pins R B d → Bool) (key : ℕ) (rows : List Record)
    (physical : S.atSite x key = rows.map marked) : (S.selected x key).map (S.typed x) = rows := by
  have reads := (S.selected_read x key).trans physical
  simpa only [List.map_id] using
    map_pair (S.read x) marked (S.typed x) id
      (fun r a h => Stored.fromTags_read (S.tags r) id (S.scalar x r) a h) _ _ reads

/-- The complete program of every live site is read from the literal history
output, including all prior birth, terminal-hook, retained and subdivision rows.
The image assumption is the one proved inductively by the shared tape producer. -/
theorem Schema.typed_atSite (S : Schema R B) (x : Pins R B d → Bool) (names : V ↪ ℕ)
    (states : V → Site) (image : S.Image x names states) (v : V) :
    (S.selected x (names v)).map (S.typed x) = (states v).rows := by
  exact S.typed_section x (names v) _ (image.records v)

/-- The actual typed row section after final physical bit and merged-box prefixes
are applied to every historical row of this site. -/
theorem Schema.placed_atSite (S : Schema R B) (x : Pins R B d → Bool) (names : V ↪ ℕ)
    (states : V → Site) (image : S.Image x names states) (v : V) (off idx : ℕ) :
    (S.selected x (names v)).map (fun r => ((S.typed x r).shift off).rebaseBox idx) =
      (states v).placedRows off idx := by
  rw [Site.placedRows,←S.typed_atSite x names states image v]
  simp only [List.map_map,Function.comp_def]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryTemplate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

theorem anchorSlot_get (S : Schema R B) (L : Schema U V) (j : Fin a) :
    (roster a S L).get (anchorSlot S L j) = Sum.inl j := by
  simp [anchorSlot,roster,List.get_eq_getElem,List.append_assoc,List.getElem_append_left]

theorem holeSlot_get (a : ℕ) (S : Schema R B) (L : Schema U V) :
    (roster a S L).get (holeSlot a S L) = Sum.inr none := by
  simp [holeSlot,roster,List.get_eq_getElem,List.append_assoc,List.getElem_append_right]

/-- A real index is selected exactly when both native source columns select it. -/
theorem name_eq (x : Pins R B d → Bool) (r : R) (j : Fin a) :
    name a x r = some j ↔ x (.inl (r,.inl ())) = true ∧ owner x r=j.val := by
  unfold name
  split <;> rename_i h
  · simp [h.1,Fin.ext_iff]
  · simp only [reduceCtorEq,false_iff]
    rintro ⟨yes,key⟩
    exact h ⟨yes,key ▸ j.isLt⟩

/-- The actual global cell key agrees with that of its regrouping anchor for
both live and inactive rows. -/
theorem anchored (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (i : Fin (roster a S L).length) :
    cellOf S L x y cells (anchor S L x y i) = cellOf S L x y cells i := by
  unfold anchor cellOf
  cases h : siteOf x y ((roster a S L).get i) with
  | none => simp only [Option.elim_none,holeSlot_get,siteOf]
  | some j => simp only [Option.elim_some,anchorSlot_get,siteOf]

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryStoredCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word

variable {I : Type*}

private theorem field_nodes (ts : List Kind) (pin : Fin ts.length → I) (j : ℕ) :
    (fieldOf ts pin j).nodes = 1 := by
  unfold fieldOf
  split <;> rfl

private theorem shape_nodes (s : Shape) (f : ℕ → WidthExpr I) (nodes : ∀ i, (f i).nodes=1) :
    ∀ e ∈ (s.code f).words, e.nodes=1 := by
  cases s <;>
    simp [Shape.code,RecordCode.words,OAI.Computability.BorderVNP.Packing.BankPacket.portWords,OAI.Computability.BorderVNP.Packing.BankPacket.routeWords,portAt,routeAt,WidthExpr.nodes,nodes]
  intro e he
  rcases he with ⟨i,rfl⟩ | rfl | ⟨i,hi⟩
  · exact nodes _
  · rfl
  · rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact nodes _

/-- Every original immutable scalar compiles to a single field or constant leaf. -/
theorem fromTags_nodes (ts : List Kind) (pin : Fin ts.length → I) :
    ∀ e ∈ (fromTags ts pin).words, e.nodes=1 :=
  shape_nodes _ _ (field_nodes ts pin)

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryStoredFits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word

variable {I : Type*} {w : ℕ}

private theorem nodes_pos (e : WidthExpr I) : 0<e.nodes := by cases e <;> simp [WidthExpr.nodes]

private theorem leaf_fits (e : WidthExpr I) (x : I → ℕ) (leaf : e.nodes=1) :
    e.Fits w x ↔ e.eval x < 2^w := by
  cases e with
  | const | field => rfl
  | binary op l r =>
    have := nodes_pos l
    simp only [WidthExpr.nodes] at leaf
    omega

private theorem shape_bounded (s : Shape) (f : ℕ → WidthExpr I) (x : I → ℕ)
    (operands : ∀ i, (f i).eval x < 2^w) (three : 3<2^w)
    (arities : ∀ h r, s=.profile h r → h<2^w ∧ r<2^w) :
    ∀ e ∈ (s.code f).words, e.eval x < 2^w := by
  have h₀ : 0 < 2^w := by omega
  have h₁ : 1 < 2^w := by omega
  have h₂ : 2 < 2^w := by omega
  cases s with
  | zero | equal | box =>
    simp [Shape.code,RecordCode.words,portAt,OAI.Computability.BorderVNP.Packing.BankPacket.portWords,WidthExpr.eval,operands,h₁,h₂]
  | profile h r =>
    obtain ⟨hh,hr⟩ := arities h r rfl
    simp [Shape.code,RecordCode.words,portAt,OAI.Computability.BorderVNP.Packing.BankPacket.portWords,routeAt,OAI.Computability.BorderVNP.Packing.BankPacket.routeWords,WidthExpr.eval,three,operands,hh]
    intro e he
    rcases he with ⟨j,rfl⟩ | rfl | ⟨j,hj⟩
    · exact operands _
    · exact hr
    · rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact operands _

private theorem decoded_arities (ts : List Kind) (h r : ℕ) (eqn : decodeShape ts = .profile h r) :
    h ≤ ts.length ∧ r ≤ ts.length := by
  unfold decodeShape at eqn
  split at eqn
  · cases eqn
  · split at eqn
    · cases eqn
      have := List.count_le_length (a := Kind.bitAddress) (l := ts)
      omega
    · split at eqn <;> cases eqn

/-- Decoding any tag stream reads bounded input fields and bounded constructor
constants. The fallback for malformed tags has the same width bound. -/
theorem fromTags_bounded (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ)
    (inputs : ∀ j, x (pin j) < 2^w) (three : 3<2^w) (len : ts.length < 2^w) :
    ∀ e ∈ (fromTags ts pin).words, e.eval x < 2^w := by
  apply shape_bounded
  · intro i
    unfold fieldOf
    split
    · exact inputs _
    · exact Nat.two_pow_pos _
  · exact three
  · intro h r eqn
    obtain ⟨hh,hr⟩ := decoded_arities ts h r eqn
    exact ⟨hh.trans_lt len,hr.trans_lt len⟩

/-- An unplaced row consists of leaves, so its bounded evaluated words fit at
every intermediate arithmetic node. -/
theorem fromTags_word_fits (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ)
    (inputs : ∀ j, x (pin j) < 2^w) (three : 3<2^w) (len : ts.length < 2^w) :
    ∀ e ∈ (fromTags ts pin).words, e.Fits w x := fun e he =>
  (leaf_fits e x (fromTags_nodes ts pin e he)).mpr (fromTags_bounded ts pin x inputs three len e he)

/-- Each relocated word is a leaf or one addition of two nonnegative leaves.
A bound on its actual serialized value therefore bounds all of its intermediates. -/
theorem placed_word_fits (ts : List Kind) (pin : Fin ts.length → I) (off box : I) (x : I → ℕ)
    (e : WidthExpr I) (he : e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words)
    (output : e.eval x < 2^w) : e.Fits w x := by
  rw [RecordCode.placed_words] at he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have hv : v ∈ (fromTags ts pin).words := by rw [←markedCode_words]; exact List.mem_map_of_mem hm
  have leaf := leaf_fits (w := w) v x (fromTags_nodes ts pin v hv)
  cases k <;> simp only [OAI.Computability.BorderVNP.Packing.BankPacket.placedWord,WidthExpr.eval,WidthExpr.Fits,Op.apply,leaf] at output ⊢ <;> omega

/-- Zero offsets leave every evaluated scalar at its unplaced value. Inactive
slots thus need only the original raw word and immutable schema widths. -/
theorem placed_zero_fits (ts : List Kind) (pin : Fin ts.length → I) (off box : I) (x : I → ℕ)
    (hz : x off=0) (hb : x box=0) (inputs : ∀ j, x (pin j)<2^w) (three : 3<2^w) (len : ts.length<2^w) :
    ∀ e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words, e.Fits w x := by
  intro e he
  apply placed_word_fits _ _ _ _ _ e he
  rw [RecordCode.placed_words] at he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have hv : v ∈ (fromTags ts pin).words := by rw [←markedCode_words]; exact List.mem_map_of_mem hm
  cases k <;> simpa only [OAI.Computability.BorderVNP.Packing.BankPacket.placedWord,WidthExpr.eval,Op.apply,hz,hb,Nat.zero_add] using
    fromTags_bounded ts pin x inputs three len v hv

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryFinalDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open Crossing Shortening CellSparse CellSparse.Packet Packing Packing.Inherited RoutingISA.CellPacket

variable {s C : ℕ} {Orig A : Type}

private theorem actual_table (owner : Fin s → Fin C) (c : Fin C) (xs ys : Fin s → List A)
    (cells : ∀ i, owner i = c → xs i = ys i) :
    (owned c owner (List.finRange s)).flatMap xs = BankBoxOrdinal.table (fun i => (owner i).val) ys c.val := by
  rw [BankBoxOrdinal.table_eq_filtered]
  simp only [Fin.val_inj]
  apply List.flatMap_congr
  intro i hi
  exact cells i (of_decide_eq_true (List.mem_filter.mp hi).2)

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

end CellPacketGeometry.SiteWords

namespace RoutingISA.CellPacket.Supplement

open CellSparse
variable {Orig : Type}

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingCompiled
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open RoutingISA GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort CellAddressCircuit

variable {s m n C d k w J A o u W : ℕ} {σ γ : Type*} [Fintype σ] [Fintype γ]
    (F : Fields s m n C d k w σ)

/-- Select the precise compiled image from all native result words. -/
theorem of_packed_words (hk : k ≤ w) (width : w ≤ W) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (y : σ → Bool) (origin : ℕ) (mz : Memory W)
    (raw : ∀ i : Fin (m*3+(count m C J A+o)), mz (origin+i.val) =
      word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j)))) :
    Image F old ports y origin (readings mz) ∧
      ∀ i : Fin o, mz (origin+m*3+count m C J A+i.val) = word W (value fun j => rest.eval y (.inl (i,j))) := by
  have convert (v : Fin w → Bool) : (word W (value v)).val = value v :=
    word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i c
    have a := raw ((CableTriples.index i c).castAdd _)
    simp only [full,GeometryOutput.prepend_first,Fin.val_castAdd,CableTriples.index_val] at a
    simpa only [readings,Nat.add_assoc] using ((congrArg Fin.val a).trans (convert _)).trans
      (CableTriples.frame_value F hk le_rfl y i c)
  · intro col
    have a := raw (Fin.natAdd (m*3) ((order col).castAdd o))
    simp only [full,GeometryOutput.prepend_rest,GeometryOutput.prepend_first,Fin.val_castAdd,Fin.val_natAdd] at a
    simpa only [readings,bases,Nat.add_assoc] using ((congrArg Fin.val a).trans (convert _)).trans
      (tail_value F hk old ports y col)
  · intro i
    simpa only [full,GeometryOutput.prepend_rest,Fin.val_natAdd,Nat.add_assoc] using
      raw (Fin.natAdd (m*3) (Fin.natAdd (count m C J A) i))

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords

variable {a C cap d t : ℕ} {R B U V E Orig I J : Type}

private theorem code_congr (s : Stored.Shape) (f : ℕ → WidthExpr I) (g : ℕ → WidthExpr J) (x : I → ℕ) (y : J → ℕ)
    (eqn : ∀ n, (f n).eval x = (g n).eval y) :
    (s.code f).read x = (s.code g).read y := by
  cases s <;> simp [Stored.Shape.code,RecordCode.read,OAI.Computability.BorderVNP.Packing.BankPacket.Stored.portAt,OAI.Computability.BorderVNP.Packing.BankPacket.Stored.routeAt,PortCode.read,RouteCode.read,eqn,
    List.map_ofFn,Function.comp_def]

private theorem decoded (S : Schema R B) (x : Pins R B d → Bool) (r : R) (sh : (S.tags r).length≤cap)
    (v : Field cap → ℕ) (vals : ∀ i : Fin (S.tags r).length, v (pin _ sh i) = S.scalar x r i) :
    (Stored.fromTags (S.tags r) (pin _ sh)).read v = S.typed x r := by
  apply code_congr
  intro j
  by_cases h : j<(S.tags r).length <;> simp [Stored.fieldOf,h,WidthExpr.eval,vals]

/-- Every native piece's geometry format has exactly its actual stored values.
All the old arithmetic intermediate operands were eliminated by freezing the row. -/
theorem format_read (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ u, (L.tags u).length≤cap) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) (r : Slot a R U) :
    (format S L sh lh r).map (RecordCode.read (scalarArgs S L x y off box r)) = rowRecords S L x y off box r := by
  rcases r with j | _ | r | u
  · rfl
  · rfl
  · have hr : (Stored.fromTags (S.tags r) (pin _ (sh r))).read
        (scalarArgs S L x y off box (.inr (some (.inl r)))) = S.typed x r :=
      decoded S x r _ _ (fun i => by simp [scalarArgs,pin,readScalar,i.isLt])
    simp only [format,List.map_cons,List.map_nil,RecordCode.placed_read,hr,rowRecords,WidthExpr.eval,scalarArgs,siteOf,
      Bool.false_eq_true,ite_false,ite_true]
  · have hu : (Stored.fromTags (L.tags u) (pin _ (lh u))).read
        (scalarArgs S L x y off box (.inr (some (.inr u)))) = L.typed y u :=
      decoded L y u _ _ (fun i => by simp [scalarArgs,pin,readScalar,i.isLt])
    simp only [format,List.map_cons,List.map_nil,hu,rowRecords]

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryAnchors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

private theorem filter_flat {X A : Type*} (xs : List X) (test : X → Bool) (f : X → List A) :
    (xs.filter test).flatMap f = xs.flatMap (fun z => if test z then f z else []) := by
  induction xs with
  | nil => rfl
  | cons z xs ih => cases h : test z <;> simp [h,ih]

private theorem filter_single {X A : Type*} (xs : List X) (test : X → Bool) (f : X → A) :
    xs.flatMap (fun z => if test z then [f z] else []) = (xs.filter test).map f := by
  induction xs with
  | nil => rfl
  | cons z xs ih => cases h : test z <;> simp [h,ih]

private theorem addr_eq (S : Schema R B) (L : Schema U V) (z : Option (Fin a)) (j : Fin a) :
    z.elim (holeSlot a S L) (anchorSlot S L) = anchorSlot S L j ↔ z=some j := by
  cases z with
  | none =>
    simp only [Option.elim_none,reduceCtorEq,iff_false,Fin.ext_iff,holeSlot,anchorSlot]
    omega
  | some i =>
    simp [anchorSlot,Fin.ext_iff]

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 (prettyPrint := false) "G₀" => directory S L boxes sh lh priv rep args x y cells off box

/-- A real site's true historical rows precede all of its final absolute
cable/port bindings, regardless of their physical input rectangle positions. -/
theorem rows_at_anchor (j : Fin a) :
    (G₀).rows (anchorSlot S L j) =
      (S.selected x j.val).map (fun r => ((S.typed x r).shift (off j)).rebaseBox (box j)) ++
        (L.selected y j.val).map (L.typed y) := by
  let feed := fun z : Slot a R U => if siteOf x y z=some j then rowRecords S L x y off box z else []
  have slot (i : Fin (roster a S L).length) :
      (if decide (anchor S L x y i=anchorSlot S L j) then
        (format S L sh lh ((roster a S L).get i)).map
          (RecordCode.read (scalarArgs S L x y off box ((roster a S L).get i))) else []) =
        feed ((roster a S L).get i) := by
    simp [anchor,addr_eq,format_read,feed]
  change ((List.finRange _).filter _).flatMap _ = _
  rw [filter_flat]
  change (List.finRange _).flatMap (fun i => if decide (anchor S L x y i=anchorSlot S L j) then _ else []) = _
  refine (List.flatMap_congr (l := List.finRange (roster a S L).length) (fun i _ => slot i)).trans ?_
  have eqn := congrArg (List.flatMap feed) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at eqn
  rw [eqn]
  have aRows : ((List.finRange a).map Sum.inl).flatMap feed = [] :=
    List.flatMap_eq_nil_iff.mpr (fun z hz => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; simp [feed,rowRecords])
  have hole : feed (.inr none) = [] := by simp [feed,rowRecords]
  have hist (r : R) : feed (.inr (some (.inl r))) =
      if x (.inl (r,.inl ())) && decide (owner x r=j.val) then
        [((S.typed x r).shift (off j)).rebaseBox (box j)] else [] := by
    by_cases h : name a x r=some j
    · obtain ⟨live,atJ⟩ := (name_eq x r j).mp h
      simp [feed,siteOf,h,rowRecords,live,atJ]
    · have skip := (name_eq x r j).not.mp h
      simp [feed,siteOf,h,skip]
  have bind (u : U) : feed (.inr (some (.inr u))) =
      if y (.inl (u,.inl ())) && decide (owner y u=j.val) then [L.typed y u] else [] := by
    simp [feed,siteOf,rowRecords,name_eq]
  simp only [roster,List.flatMap_append,aRows,List.nil_append,List.flatMap_singleton,hole,List.flatMap_map,
     hist,bind,filter_single,Schema.selected]

/-- All true records at a live physical site coincide with the installed
network state and its genuine emitted final incidence bindings. -/
theorem rows_at_image {A : Type} (siteID : A ↪ Fin a) (states : A → Site) (binding : A → List Record)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) states)
    (final : ∀ v, L.atSite y (siteID v).val = (binding v).map marked) (v : A) :
    (G₀).rows (anchorSlot S L (siteID v)) =
      (states v).placedRows (off (siteID v)) (box (siteID v)) ++ binding v := by
  rw [rows_at_anchor]
  have first := S.placed_atSite x (siteID.trans Fin.valEmbedding) states historical v (off (siteID v)) (box (siteID v))
  exact congrArg₂ List.append first (L.typed_section y (siteID v).val _ (final v))

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryCells
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

private theorem truncate {A : Type*} {n : ℕ} (room : a≤n) (f : Fin n → List A) (g : Fin a → List A)
    (small : ∀ i : Fin a, f (i.castLE room)=g i) (large : ∀ i : Fin n, (a ≤ i.val) → f i=[]) :
    (List.finRange n).flatMap f = (List.finRange a).flatMap g := by
  obtain ⟨tail,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [List.flatMap_def,List.flatMap_def,← List.ofFn_eq_map,← List.ofFn_eq_map,List.ofFn_add,List.flatten_append]
  have head : (fun i : Fin a => f (i.castLE room)) = g := funext small
  have rest : (fun i : Fin tail => f (Fin.natAdd a i)) = fun _ => [] := by
    funext i
    apply large
    simp
  rw [head,rest]
  simp

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 (prettyPrint := false) "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem anchor_owner (j : Fin a) : (G₀).owner (anchorSlot S L j) = (cells j).castSucc := by
  change (siteOf x y ((roster a S L).get (anchorSlot S L j))).elim _ _ = _
  rw [anchorSlot_get]
  rfl

private theorem hole_owner : (G₀).owner (holeSlot a S L) = Fin.last C := by
  change (siteOf x y ((roster a S L).get (holeSlot a S L))).elim _ _ = _
  rw [holeSlot_get]
  rfl

private theorem rows_beyond (i : Fin (roster a S L).length) (hi : a < i.val) : (G₀).rows i=[] := by
  change ((List.finRange _).filter _).flatMap _ = _
  have empty : ((List.finRange (roster a S L).length).filter fun z => decide (anchor S L x y z=i))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro z _ eqn
    have h := congrArg Fin.val (of_decide_eq_true eqn)
    unfold anchor at h
    cases key : siteOf x y ((roster a S L).get z) with
    | none => simp only [key,Option.elim_none,holeSlot] at h; omega
    | some j => simp only [key,Option.elim_some,anchorSlot] at h; omega
  rw [empty,List.flatMap_nil]

/-- At a real cell only anchor rows contribute, in exactly the original
physical site-ID order. All dynamically assigned chronological piece slots
have been emptied by regrouping. -/
theorem cell_rows (c : Fin C) :
    (G₀).cellRecords c.castSucc =
      (owned c cells (List.finRange a)).flatMap (fun j => (G₀).rows (anchorSlot S L j)) := by
  let G := G₀
  change ((List.finRange (roster a S L).length).filter (fun i => decide (G.owner i=c.castSucc))).flatMap G.rows =
    ((List.finRange a).filter (fun i => decide (cells i=c))).flatMap _
  rw [filter_flat,filter_flat]
  have room : a ≤ (roster a S L).length := by simp [roster]
  apply truncate room
  · intro j
    change (if decide (G.owner (anchorSlot S L j)=c.castSucc) then _ else []) = _
    rw [anchor_owner]
    simp only [Fin.castSucc_inj,decide_eq_true_eq]
    rfl
  · intro i hi
    by_cases hole : i.val=a
    · have eqn : i=holeSlot a S L := Fin.ext hole
      rw [eqn,hole_owner]
      have ne : Fin.last C ≠ c.castSucc := by intro h; have h' := congrArg Fin.val h; simp at h'; omega
      simp [ne]
    · have past : a < i.val := by omega
      rw [rows_beyond S L boxes sh lh priv rep args x y cells off box i past]
      simp

/-- Real cells retain exactly the anchor box tables. Opaque original keys and
known paid factors therefore use the same ordinal prefix as the final network. -/
theorem cell_boxes (c : Fin C) :
    (G₀).cellBoxes c.castSucc = (owned c cells (List.finRange a)).flatMap boxes := by
  let G := G₀
  change ((List.finRange (roster a S L).length).filter (fun i => decide (G.owner i=c.castSucc))).flatMap G.boxes = _
  rw [filter_flat]
  let feed (z : Slot a R U) : List (Source.Box Orig) :=
    if (siteOf x y z).elim (Fin.last C) (fun j => (cells j).castSucc) = c.castSucc
    then z.elim boxes (fun _ => []) else []
  change (List.finRange (roster a S L).length).flatMap (fun i => if decide _ then _ else []) = _
  have same (i : Fin (roster a S L).length) :
      (if decide (G.owner i=c.castSucc) then G.boxes i else []) = feed ((roster a S L).get i) := by
    change (if decide _ then _ else []) = if _ then _ else []
    simp only [decide_eq_true_eq]
    rfl
  refine (List.flatMap_congr (fun i _ => same i)).trans ?_
  have he := congrArg (List.flatMap feed) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at he
  rw [he]
  have skip (z : Option (R ⊕ U)) : feed (.inr z) = [] := by simp [feed]
  have take (j : Fin a) : feed (.inl j) = if cells j=c then boxes j else [] := by simp [feed,siteOf]
  simp [roster,List.flatMap_map,skip,take,owned,filter_flat]

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalRetainedEmitter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs GeometryFrameEncoding VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {Z H Γ A : Type*} [Fintype Z] [Fintype H] [Fintype Γ] [Fintype A]
variable {s m n C d k w J P o u v : ℕ}

private theorem prepended {l : ℕ} (f : Frame Z (Fin l × Fin w)) (rest : Frame (Z ⊕ H) (Outputs o w))
    (r : Frame Z (Outputs o w)) (z : Z → Bool) (h : H → Bool)
    (same : ∀ j, rest.eval (Sum.elim z h) j = r.eval z j) (i : Outputs (l+o) w) :
    (GeometryOutput.prepend (lift f) rest).eval (Sum.elim z h) i = (GeometryOutput.prepend f r).eval z i := by
  rcases i with ⟨i,j⟩ | ⟨⟩
  · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp [same]
  · exact (GeometryOutput.prepend_valid ..).trans ((same _).trans (GeometryOutput.prepend_valid ..).symm)

variable (F : Fields s m n C d k w Z) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
variable (rest : Frame (Z ⊕ H) (Outputs o w)) (src : Frame Γ Z) (keep : Frame Γ H)

/-- The native retained emitter has the ordinary routing prefix and exactly
the new packet suffix evaluated on the same branch's real historical outputs. -/
theorem emitter_eval (y : Γ → Bool) (i : Fin (m*3+(RoutingOutputs.count m C J P+o)) × Fin w) :
    (emitter F hk old ports rest src keep).eval y i =
      (full F hk old ports (atExtra rest (keep.eval y))).eval (src.eval y) (.inl i) := by
  have joined : (parallelFrame src keep).eval y = Sum.elim (src.eval y) (keep.eval y) := by
    funext z; cases z <;> simp
  simp only [emitter,Frame.subst_eval,Frame.select_eval,joined,full]
  apply prepended
  intro c
  apply prepended
  intro j
  exact (atExtra_eval ..).symm

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGatePhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)

variable {x : σ → Bool}

variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

omit [Fintype σ] in
private theorem ptr {S M n V a t u : ℕ} {T : Type*} {pbits : T → ℕ} (A : Network D T pbits)
    (f : CellAddressCircuit.Fields S M n V a t u σ) (sites : A.Site ↪ Fin S) (edges : A.Edge ↪ Fin M)
    (ports : T ↪ Fin n) (data : Views.EndpointData A f sites edges ports x) (v : A.Site) (z : Incident A v) :
    value (x ∘ f.ptr (Layer.edgeEnd (edges z.val) (decide (A.src z.val=v)))) = (f.sites (sites v)).val := by
  by_cases hs : A.src z.val=v
  · simpa [Layer.edgeEnd,hs] using data.src z.val
  · simpa [Layer.edgeEnd,hs,z.property.resolve_left hs] using data.dst z.val

omit [Fintype P] [Fintype σ] in
include oldData in
private theorem old_ptr (v : N.Site) (r : Placement.Row N v) :
    value (x ∘ oldF.ptr (oldEnd (nameOld old portID v r))) = (oldF.sites (old.site v)).val := by
  cases r with
  | inl e => exact ptr N oldF old.site old.edge portID oldData v e
  | inr p => exact (oldData.attach p.val).trans (congrArg (fun u => (oldF.sites (old.site u)).val) p.property)

variable (j : (e : N.Edge) × Fin (route.interior e))

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieActive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity Subdivision CellAddressCircuit ParseBatchSort
open scoped Classical

variable {ns m np C d k w : ℕ} {σ : Type*} (F : CellAddressCircuit.Fields ns m np C d k w σ)
variable (occupied : Fin m → σ) (portUsed : Fin np → Bool)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable (rows : Rows ⟨ns,m⟩ N) (portID : P ↪ Fin np)
variable {x : σ → Bool} (data : Views.EndpointData N F rows.site rows.edge portID x)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
variable (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID)

include data in
/-- Every genuine physical row's owner bits are the actual final-site pointer. -/
theorem incidence_owner (v : N.Site) (r : Placement.Row N v) :
    owner F x (Subdivision.Gates.nameOld rows portID v r) = (F.sites (rows.site v)).val := by
  rcases r with e | p
  · change value (x ∘ F.ptr (Layer.edgeEnd (rows.edge e.val) (decide (N.src e.val=v)))) = _
    by_cases h : N.src e.val = v
    · rw [decide_eq_true h]
      exact (data.src e.val).trans (congrArg (fun u => (F.sites (rows.site u)).val) h)
    · rw [decide_eq_false h]
      exact (data.dst e.val).trans (congrArg (fun u => (F.sites (rows.site u)).val) (e.property.resolve_left h))
  · exact (data.attach p.val).trans (congrArg (fun u => (F.sites (rows.site u)).val) p.property)

include data used ports in
/-- True presence is exactly membership in the stable names of all real site incidences. -/
theorem enabled_iff (t : Subdivision.Gates.Old m np) :
    enabled F occupied portUsed x t = true ↔ ∃ v, ∃ r : Placement.Row N v, Subdivision.Gates.nameOld rows portID v r = t := by
  rcases t with ⟨i,side⟩ | i
  · simp only [enabled,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,used]
    constructor
    · rintro ⟨⟨e,rfl⟩,hs⟩
      cases side
      · have diff := hs.resolve_left (by decide)
        have ne : N.src e ≠ N.dst e := fun eqn =>
          diff ((data.src e).trans ((congrArg (fun v => (F.sites (rows.site v)).val) eqn).trans (data.dst e).symm))
        refine ⟨N.dst e,.inl ⟨e,.inr rfl⟩,?_⟩
        change Sum.inl (rows.edge e,decide (N.src e=N.dst e)) = _
        rw [decide_eq_false ne]
      · refine ⟨N.src e,.inl ⟨e,.inl rfl⟩,?_⟩
        change Sum.inl (rows.edge e,decide (N.src e=N.src e)) = _
        simp
    · rintro ⟨v,e | p,h⟩
      · change Sum.inl (rows.edge e.val,decide (N.src e.val=v)) = Sum.inl (i,side) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
        refine ⟨⟨e.val,rfl⟩,?_⟩
        by_cases src : N.src e.val=v
        · exact .inl (decide_eq_true src)
        · refine .inr (fun eqn => src ?_)
          have same := (data.src e.val).symm.trans (eqn.trans (data.dst e.val))
          exact (rows.site.injective (F.sites.injective (Fin.ext same))).trans (e.property.resolve_left src)
      · cases h
  · change portUsed i = true ↔ _
    rw [ports]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨N.attach u,.inr ⟨u,rfl⟩,rfl⟩
    · rintro ⟨v,e | p,h⟩
      · cases h
      · exact ⟨p.val,Sum.inr.inj h⟩

include data used ports in
/-- The stable physical owner test selects exactly the names incident to that site. -/
theorem atKey_iff (v : N.Site) (t : Subdivision.Gates.Old m np) :
    atKey F occupied portUsed x (F.sites (rows.site v)).val t = true ↔
      ∃ a, Subdivision.Gates.nameOld rows portID v a = t := by
  rw [atKey,Bool.and_eq_true,decide_eq_true_eq,enabled_iff F occupied portUsed rows portID data used ports]
  constructor
  · rintro ⟨⟨u,r,rfl⟩,key⟩
    obtain rfl := rows.site.injective (F.sites.injective (Fin.ext ((incidence_owner F rows portID data u r).symm.trans key)))
    exact ⟨r,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨⟨v,r,rfl⟩,incidence_owner F rows portID data v r⟩

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity Placement Subdivision
open OAI.Computability.BorderVNP.Packing.Inherited.Subdivision.Gates (order_facts increasing)
open scoped Classical

variable {D np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- Filtering real enabled owners retains precisely their named incidences in their canonical
order. Zero-width cables and ports participate in the same ordering proof. -/
theorem selected_names (v : N.Site) (keep : Gates.Old s.edges np → Bool)
    (correct : ∀ t, keep t = true ↔ ∃ r : Placement.Row N v, Gates.nameOld old portID v r = t) :
    (staticRows s.edges np).filter keep = (ordered N old.edge portID v).map (Gates.nameOld old portID v) := by
  let xs := (List.finRange (s.edges*2+np)).filter fun i => keep (ordinal.symm i)
  let names := Gates.nameOld old portID v
  let f := ordinal ∘ names
  obtain ⟨dup,order,all⟩ := order_facts old portID v
  have inject : Function.Injective f := ordinal.injective.comp names.injective
  have mem (i) : i ∈ xs ↔ i ∈ (ordered N old.edge portID v).map f := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,correct,List.mem_map,all,true_and]
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨r,(congrArg ordinal hr).trans (ordinal.apply_symm_apply i)⟩
    · rintro ⟨r,hr⟩
      exact ⟨r,((ordinal.symm_apply_apply (names r)).symm.trans (congrArg ordinal.symm hr))⟩
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (dup.map inject)).mpr mem
  have source : (List.finRange (s.edges*2+np)).Pairwise (· ≤ ·) :=
    List.ofFn_id _ ▸ (monotone_id : Monotone (id : Fin (s.edges*2+np) → _)).sortedLE_ofFn.pairwise
  have target : ((ordered N old.edge portID v).map f).Pairwise (· ≤ ·) :=
    List.Pairwise.map f (fun a b h => (increasing (extra := 0) old portID v a b h).le) order
  have same : xs = (ordered N old.edge portID v).map f := perm.eq_of_pairwise' (source.filter _) target
  rw [staticRows,List.filter_map]
  change xs.map ordinal.symm = _
  rw [same,List.map_map]
  simp only [f,names,Function.comp_def,Equiv.symm_apply_apply]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTiePhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork Subdivision.Gates
open OAI.Computability.BorderVNP.Packing.Inherited.Subdivision.Gates (old_ptr)
open scoped Classical

variable {D np C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    {σ : Type*} [Fintype σ] (F : Fields s.sites s.edges np C d k w σ)
    (work : Fin s.sites → Fin w → σ) (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)
    {x : σ → Bool}

local notation3 (prettyPrint := false) "aux" => fun u => (state u).size

variable (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (hw : ∀ v, value (x ∘ work (rows.site v)) = (state v).work)
    (v : N.Site) (r : Placement.Row N v)
local notation3 (prettyPrint := false) "here" => (⟨v,rfl⟩ : {t : N.Site // cell t = cell v})
local notation3 (prettyPrint := false) "name" => nameOld rows ports v r
local notation3 (prettyPrint := false) "a" => args F work occupied portUsed x (nameOld rows ports v r)

omit [Fintype P] [Fintype σ] in
include rep in
/-- The public slot names its true site, with source-first interpretation on loops. -/
theorem named_owner : value (x ∘ F.ptr (oldEnd name)) = (F.sites (rows.site v)).val :=
  old_ptr rows ports F (Views.EndpointData.of_rep N F rows.site rows.edge ports rep) v r

omit [Fintype σ] in
include rep hin in
private theorem incoming_fit (u : N.Site) : incoming N u < 2^w := by
  have h : (state u).size < 2^w := (rep.stage u).symm.trans_lt (value_lt _)
  change (state u).work + (state u).incoming < 2^w at h
  rw [← hin u]; omega

include rep fit in
private theorem physical_read :
    value (fun j => (CellAddressViews.frame F).eval x (.inl (oldEnd name),j)) =
      Placement.physicalStart N cell (cell v) rows.edge ports state here r := by
  cases r with
  | inl e =>
    obtain ⟨e,incident⟩ := e
    by_cases hs : N.src e = v
    · subst v
      change value (fun j => (CellAddressViews.frame F).eval x (.inl (Layer.edgeEnd (rows.edge e)
        (decide (N.src e = N.src e))),j)) = _
      rw [decide_eq_true (rfl : N.src e = N.src e)]
      exact CellAddressViews.source_value N cell aux rows.site rows.edge ports F rep fit e
    · have hd := incident.resolve_left hs
      subst v
      change value (fun j => (CellAddressViews.frame F).eval x (.inl (Layer.edgeEnd (rows.edge e)
        (decide (N.src e = N.dst e))),j)) = _
      rw [decide_eq_false hs]
      exact CellAddressViews.dest_value N cell aux rows.site rows.edge ports F rep fit e
  | inr p =>
    obtain ⟨p,rfl⟩ := p
    exact CellAddressViews.port_value N cell aux rows.site rows.edge ports F rep fit p

include rep fit hin hw in
/-- The six public scalar operands contain both genuine cell addresses and the entire width. -/
theorem operands :
    a .work = siteBase N cell (cell v) rows.site aux here ∧
    a .oldBase = (state v).work ∧
    a .clip = Placement.localStart N rows.edge ports v r ∧
    a .extent = 0 ∧
    a .newBase = Placement.physicalStart N cell (cell v) rows.edge ports state here r ∧
    a .width = Placement.width N v r := by
  have ptr := named_owner rows ports cell state F rep v r
  obtain ⟨workAt,virtual,zero,physical,width⟩ := other_reads F work occupied portUsed x name
  have data := Views.EndpointData.of_rep N F rows.site rows.edge ports rep
  have localFit := incoming_fit rows ports cell state F rep hin
  refine ⟨(stage_read F work occupied portUsed x name (rows.site v) ptr).trans
    (CellAddressViews.site_value N cell aux rows.site rows.edge ports F rep fit v),
    workAt.trans ((Layer.prefix_value F work x _ _ ptr).trans (hw v)),virtual.trans ?_,zero,
    physical.trans (physical_read rows ports cell state F rep fit v r),width.trans ?_⟩
  · cases r with
    | inl e => exact Views.incident_value N F rows.site rows.edge ports data localFit v e
    | inr p => exact Views.attached_value N F rows.site rows.edge ports data localFit v p
  · cases r with
    | inl e => exact rep.edge e.val
    | inr p => exact rep.port p.val

include rep fit hin hw in
/-- No address relocation remains when this serialized row is appended to its owning site. -/
theorem command_eq :
    Layer.command a = Placement.tie N cell (cell v) rows.site rows.edge ports state here r := by
  obtain ⟨base,workAt,localAt,zero,physical,width⟩ :=
    operands rows ports cell state F work occupied portUsed rep fit hin hw v r
  simp only [Layer.command,base,workAt,localAt,zero,physical,width,zero_add,← Nat.add_assoc,Placement.tie]

include rep fit hin hw in
/-- The end of each occupied word fits the corresponding field of the serialized command. -/
theorem address_room :
    a .work + (a .oldBase+a .clip) < 2^w ∧ a .extent+a .newBase < 2^w := by
  obtain ⟨base,workAt,localAt,zero,physical,_⟩ :=
    operands rows ports cell state F work occupied portUsed rep fit hin hw v r
  have staged := Placement.stagedStart_end_le N cell (cell v) rows.site rows.edge ports state here (hin v) r
  have real := Placement.physicalStart_end_le N cell (cell v) rows.edge ports state here r
  have endFit := fit (cell v)
  dsimp only at staged real
  rw [base,workAt,localAt,zero,physical,zero_add]; omega

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryFinal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening CellSparse Packet Packing Packing.Inherited FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig A : Type}

private theorem inactive (S : Schema R B) (x : Pins R B d → Bool) (siteID : A ↪ Fin a)
    (allOwners : ∀ r ∈ S.rows, x (.inl (r,.inl ())) = true → ∃ v, owner x r = (siteID v).val)
    (j : Fin a) (absent : j ∉ Set.range siteID) : S.selected x j.val = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr active
  obtain ⟨live,key⟩ := Bool.and_eq_true_iff.mp active
  obtain ⟨v,hit⟩ := allOwners r hr live
  exact absent ⟨v,Fin.ext (hit.symm.trans (of_decide_eq_true key))⟩

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 (prettyPrint := false) "G₀" => directory S L boxes sh lh priv rep args x y cells off box

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- The native sparse initializer's site-major directory is exactly the
mathematical network directory on every genuine cell. The two actual frozen
tapes provide all records, including empty blocks on unused sparse IDs. -/
theorem placed_directory (c : Fin C) (H : ℕ) (slot : Orig → ℕ) (fs : Orig → List Factor)
    (pub desc ext scratch burst : ℕ) (external : List Bool)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N cell siteID edgeID portID state))
    (table : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v) :
    ((G₀).placed c.castSucc H slot fs pub desc ext scratch burst external).directory =
      FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID portID state c.val ((G₀).reports c.castSucc) := by
  let G := G₀
  let target := FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID portID state c.val (G.reports c.castSucc)
  have bx : (G.cellBoxes c.castSucc).map (Source.factors fs) = target.boxes := by
    rw [FinalCell.directory_boxes,cell_boxes,List.map_flatMap]
    exact OAI.Computability.BorderVNP.CellPacketGeometry.SiteWords.actual_table cells c _ _ fun i _ => table i
  have rs : G.cellRecords c.castSucc = target.records := by
    rw [FinalCell.directory_rows,cell_rows]
    apply OAI.Computability.BorderVNP.CellPacketGeometry.SiteWords.actual_table
    intro i _
    cases key : Function.partialInv siteID i with
    | none =>
      have absent : i ∉ Set.range siteID := by
        rintro ⟨v,rfl⟩
        rw [Function.partialInv_left siteID.injective] at key
        contradiction
      rw [rows_at_anchor,inactive S x siteID historical.owners i absent,inactive L y siteID final.owners i absent]
      simp [FinalCell.slots,key]
    | some v =>
      have eqn : siteID v=i := (siteID.injective.isPartialInv v i).mp key
      subst i
      rw [rows_at_image S L boxes sh lh priv rep args x y cells off box siteID state _ historical final.atSite v]
      simp [FinalCell.slots,key,bitBase,boxBase]
  change CellSparse.Directory.mk ((G.cellBoxes c.castSucc).map (Source.factors fs)) (G.cellRecords c.castSucc)
    (G.reports c.castSucc) = target
  rw [bx,rs]
  rfl

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchLookup PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a k w d t q : ℕ} {R B U V E σ A : Type}

theorem widen_value {s z : ℕ} (h : s≤z) (f : Fin s → Expr σ) (x : σ → Bool) :
    wordValue x (widen h f) = wordValue x f := by
  have cast_value {n m : ℕ} (he : n=m) (v : Fin m → Bool) : value (v ∘ Fin.cast he)=value v := by
    cases he; rfl
  have e := prepend_map (StatementCircuit.Expr.eval x) (fun _ : Fin (z-s) => (StatementCircuit.Expr.const false : Expr σ)) f
  have hc := cast_value (show z=s+(z-s) by omega)
    (fun j => (prepend (fun _ : Fin (z-s) => (StatementCircuit.Expr.const false : Expr σ)) f j).eval x)
  exact hc.trans ((congrArg value e).trans (by simp [value_prepend,OAI.Computability.BorderVNP.Packing.Inherited.zero_value,Function.comp_def,StatementCircuit.Expr.eval,wordValue]))

variable (A₀ : Access R B U V E σ a d t k w) (hd : d≤q) (ht : t≤q) (room : a<2^q)

private theorem name_value {T X : Type} {d' : ℕ} (f : Pins T X d' → σ) (h : d'≤q)
    (x : σ → Bool) (r : T) (live : x (f (.inl (r,.inl ()))) = true → owner (x ∘ f) r < a) :
    wordValue x (fun j => mux (.input (f (.inl (r,.inl ()))))
      (widen h (fun b => .input (f (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)) =
      (name a (x ∘ f) r).elim a Fin.val := by
  by_cases yes : x (f (.inl (r,.inl ()))) = true
  · have bit : (fun j => (mux (.input (f (.inl (r,.inl ()))))
        (widen h (fun b => .input (f (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)).eval x) =
        fun j => (widen h (fun b => .input (f (.inl (r,.inr b)))) j).eval x := by
      funext j; simp [mux_eval,StatementCircuit.Expr.eval,yes]
    rw [wordValue,bit,← wordValue,widen_value]
    have hn : name a (x ∘ f) r = some ⟨owner (x ∘ f) r,live yes⟩ := dite_eq_left ⟨yes,live yes⟩
    rw [hn]
    rfl
  · have bit : (fun j => (mux (.input (f (.inl (r,.inl ()))))
        (widen h (fun b => .input (f (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)).eval x) =
        fun j => (fixed (σ := σ) ⟨a,room⟩ j).eval x := by
      funext j; simp [mux_eval,StatementCircuit.Expr.eval,yes]
    rw [wordValue,bit,← wordValue,fixed_value]
    simp [name,Function.comp_def,yes]

/-- On all actual roster slots the native address is exactly the real grouping
anchor, including every disabled history/binding row. -/
theorem request_value (S : Schema R B) (L : Schema U V) (x : σ → Bool)
    (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
    (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)
    (i : Fin (roster a S L).length) :
    wordValue x (request A₀ hd ht room ((roster a S L).get i)) =
      (anchor S L (x ∘ A₀.history) (x ∘ A₀.binding) i).val := by
  have mem := List.get_mem (roster a S L) i
  unfold anchor
  rcases z : (roster a S L).get i with j | _ | r | u
  · simp [request,siteOf,anchorSlot]
  · simp [request,siteOf,holeSlot]
  · rw [z] at mem
    have rm : r ∈ S.rows := by simpa [roster] using mem
    have key := name_value room A₀.history hd x r (old r rm)
    change _ = ((name a _ _).elim (holeSlot a S L) (anchorSlot S L)).val
    exact key.trans (by cases name a (x ∘ A₀.history) r <;> rfl)
  · rw [z] at mem
    have um : u ∈ L.rows := by simpa [roster] using mem
    have key := name_value room A₀.binding ht x u (last u um)
    change _ = ((name a _ _).elim (holeSlot a S L) (anchorSlot S L)).val
    exact key.trans (by cases name a (x ∘ A₀.binding) u <;> rfl)

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchCounts PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a C k w d t q : ℕ} {R B U V E σ : Type} [Fintype σ]
variable (S : Schema R B) (L : Schema U V) (A₀ : Access R B U V E σ a d t k w)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)

private theorem key_value (u : Option (Fin a)) :
    (siteKey u).val = (u.elim (holeSlot a S L) (anchorSlot S L)).val := by cases u <;> rfl

/-- Every lookup recovers the actual site pin, or the appropriate inactive
cell/zero bits. This result is bitwise even for widths smaller than a machine word. -/
theorem sites_bits (x : σ → Bool)
    (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
    (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)
    (i : Fin (roster a S L).length) (col : Column k w) :
    (sites S L A₀ hd ht room croom).eval x (i,col) =
      (siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i)).elim
        (col.elim ((numberWords k).symm ⟨C,croom⟩) (fun _ => false)) (fun j => x (A₀.table j col)) := by
  let opt := siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i)
  have h := request_value A₀ hd ht room S L x old last i
  have key : wordValue x (request A₀ hd ht room ((roster a S L).get i)) = (siteID room (siteKey opt)).val :=
    h.trans (key_value S L opt).symm
  have atCol := PackedLookup.lookup_bits (layout (Fin (a+1)) (Fin (roster a S L).length)) (siteID room)
    (table A₀ croom) (fun i => request A₀ hd ht room ((roster a S L).get i)) x i (siteKey opt) key (columnID k w col)
  refine (Frame.select_eval ..).trans (atCol.trans ?_)
  change (table A₀ croom (siteKey opt) (columnID k w col)).eval x = opt.elim _ _
  cases opt with
  | none => cases col <;> simp [siteKey,table,fixed,StatementCircuit.Expr.eval]
  | some j => simp [siteKey,table,j.isLt,StatementCircuit.Expr.eval]

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryLiteralFits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open CellSparse CellSparse.Packet Packing.Inherited FrozenTape LiveWords SiteWords

variable {a C cap w d t : ℕ} {R B U V E Orig : Type}

private theorem group_bound {A K X : Type} (xs : List X) (own : X → K) (f : X → List (Atom A C))
    (ok : ∀ i ∈ xs, ∀ z ∈ f i, scalarBound w z) :
    ∀ z ∈ OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords.group xs own f, scalarBound w z.2 := by
  intro z hz
  obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact ok i hi v hv

/-- Only the known-box natural words and the report-list arities enter the fixed
scalar literals. Dynamic site, count, and record pins require no literal width premise. -/
theorem LiveWords.Template.literal_fits {s : ℕ} {I : Type} (T : Template E I Orig s C)
    (boxes : ∀ i n, n ∈ boxWords (T.boxes i) → n<2^w)
    (rep : ∀ c, (T.reports c).length<2^w) (vector : ∀ c r, r∈T.reports c → r.length<2^w) :
    ∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2=.literal n → n<2^w := by
  have ok : ∀ z ∈ T.atoms, scalarBound w z.2 := by
    simp only [Template.atoms,List.forall_mem_append]
    refine ⟨⟨⟨⟨group_bound _ _ _ ?_,group_bound _ _ _ ?_⟩,group_bound _ _ _ ?_⟩,group_bound _ _ _ ?_⟩,
      group_bound _ _ _ ?_⟩
    · simp [scalarBound]
    · intro i _ v hv
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
      exact boxes i n hn
    · simp [scalarBound]
    · intro i _ v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      trivial
    · intro c _ z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact rep c
      · obtain ⟨r,hr,hz⟩ := List.mem_flatMap.mp rest
        rcases List.mem_cons.mp hz with rfl | h
        · exact vector c r hr
        · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
          trivial
  intro i n hn
  have hb := ok _ (List.getElem_mem i.isLt)
  rwa [hn] at hb

namespace History

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 (prettyPrint := false) "T₀" => template S L boxes sh lh priv rep
local notation3 (prettyPrint := false) "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem total_le {n C : ℕ} (own : Fin n → Fin C) (weights : Fin n → ℕ) (c : Fin C) :
    total own weights c ≤ ∑ i, weights i :=
  Finset.sum_le_sum (fun i _ => by split <;> simp)

/-- Every real and skipped cell fits both list-count words once the global
physical box count and the total frozen and final row-slot count fit. -/
theorem cell_counts_fit (boxRoom : (∑ i, (boxes i).length) < 2^w)
    (rowRoom : S.rows.length+L.rows.length < 2^w) (c : Fin (C+1)) :
    ((G₀).cellBoxes c).length<2^w ∧ ((G₀).cellRecords c).length<2^w := by
  let owner := cellOf S L x y cells
  let vals := fun i : Fin (roster a S L).length => scalarArgs (cap := cap) S L x y off box ((roster a S L).get i)
  let D := (T₀).directory owner args vals
  change (D.cellBoxes c).length < _ ∧ ((D.regroup (anchor S L x y)).cellRecords c).length < _
  rw [D.regroup_counts _ rfl (anchored S L x y cells) c]
  constructor
  · change ((owned c owner (List.finRange _)).flatMap (T₀).boxes).length < _
    rw [←merged_length]
    apply (total_le owner _ c).trans_lt
    rwa [OAI.Computability.BorderVNP.CellPacketGeometry.History.box_sum S L boxes sh lh priv rep List.length rfl]
  · change ((owned c owner (List.finRange _)).flatMap D.rows).length < _
    rw [←merged_length]
    apply (total_le owner _ c).trans_lt
    have len (i) : (D.rows i).length = (format (a := a) S L sh lh ((roster a S L).get i)).length := List.length_map ..
    simp only [len]
    rw [OAI.Computability.BorderVNP.CellPacketGeometry.History.roster_sum S L (fun v => (format S L sh lh v).length)]
    simpa [format,List.map_const'] using rowRoom

/-- Literal-fit specialization at the actual chronological site roster; padded row
slots emit no box literals of their own. -/
theorem literal_fits (known : ∀ i n, n ∈ boxWords (boxes i) → n<2^w)
    (reports : ∀ c, (rep c).length<2^w) (vectors : ∀ c r, r∈rep c → r.length<2^w) :
    ∀ i : Fin (T₀).atoms.length, ∀ n, (T₀).atoms[i.val].2=.literal n → n<2^w := by
  apply (T₀).literal_fits _ reports vectors
  intro i n hn
  change n ∈ boxWords (((roster a S L).get i).elim boxes (fun _ => [])) at hn
  cases e : (roster a S L).get i with
  | inl v => rw [e] at hn; exact known v n hn
  | inr v => rw [e] at hn; simp [boxWords] at hn

end History
end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryFits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening Packing CellSparse CellSparse.Packet Packing.Inherited FrozenTape Packing.BankPacket Packing.Word LiveWords SiteWords

variable {a C cap d t w : ℕ} {R B U V E Orig : Type}
variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 (prettyPrint := false) "T₀" => template S L boxes sh lh priv rep
local notation3 (prettyPrint := false) "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem scalar_small {A Q : Type} {d' : ℕ} (F : Schema A Q) (v : Pins A Q d' → Bool) (r : A)
    (width : F.width r ≤ w) (j : ℕ) : OAI.Computability.BorderVNP.CellPacketGeometry.History.readScalar F v r j < 2^w := by
  unfold OAI.Computability.BorderVNP.CellPacketGeometry.History.readScalar
  split
  · exact (ParseBatchSort.value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width)
  · exact Nat.two_pow_pos _

private theorem frozen_member (r : R) (hr : r ∈ S.rows) (j : Fin a) (active : name a x r=some j) :
    ((S.typed x r).shift (off j)).rebaseBox (box j) ∈ (G₀).cellRecords (cells j).castSucc := by
  rw [cell_rows S L boxes sh lh priv rep args x y cells off box]
  refine List.mem_flatMap.mpr ⟨j,by simp [owned],?_⟩
  rw [rows_at_anchor S L boxes sh lh priv rep args x y cells off box]
  apply List.mem_append_left
  apply List.mem_map.mpr
  have h := (name_eq x r j).mp active
  exact ⟨r,by simp [Schema.selected,hr,h.1,h.2],rfl⟩

private theorem historical_word (r : R) (hr : r ∈ S.rows) (width : S.width r≤w)
    (len : cap < 2^w) (three : 3<2^w)
    (small : ∀ c : Fin C, ∀ row ∈ (G₀).cellRecords c.castSucc, ∀ n ∈ record row, n<2^w) :
    let g := scalarArgs (cap := cap) S L x y off box (.inr (some (.inl r)) : Slot a R U)
    let code := (Stored.fromTags (S.tags r) (pin _ (sh r))).placed
      (.field (.inl false : Field cap)) (.field (.inl true))
    ∀ e ∈ code.words, e.Fits w g := by
  intro g code e he
  have inputs (j : Fin (S.tags r).length) : g (pin _ (sh r) j) < 2^w :=
    scalar_small S x r width j.val
  cases active : name a x r with
  | none =>
    apply Stored.placed_zero_fits _ _ (.inl false) (.inl true) g _ _ inputs three ((sh r).trans_lt len) e he
    · simp [g,scalarArgs,siteOf,active]
    · simp [g,scalarArgs,siteOf,active]
  | some j =>
    apply Stored.placed_word_fits _ _ (.inl false) (.inl true) g e he
    apply small (cells j) _ (frozen_member S L boxes sh lh priv rep args x y cells off box r hr j active)
    have read : code.read g = ((S.typed x r).shift (off j)).rebaseBox (box j) := by
      simpa only [format,rowRecords,active,Option.elim_some,List.map_cons,List.map_nil,List.cons.injEq,and_true,
        code,g] using format_read S L sh lh x y off box (.inr (some (.inl r)))
    rw [←read,←code.words_eval g]
    exact List.mem_map_of_mem he

/-- All intermediate arithmetic of every canonical native row-word expression
fits the machine. Active relocated rows use their genuine output values in the
final cells. Ignored history rows use zero offsets and arbitrary bounded input bits. -/
theorem rowPin_fits (widthS : ∀ r, S.width r≤w) (widthL : ∀ r, L.width r≤w)
    (len : cap<2^w) (three : 3<2^w)
    (small : ∀ c : Fin C, ∀ row ∈ (G₀).cellRecords c.castSucc, ∀ n ∈ record row, n<2^w)
    (z : (T₀).RowPin) :
    ((tape ((T₀).format z.1))[z.2.val]).Fits w
      (scalarArgs S L x y off box ((roster a S L).get z.1)) := by
  let v := (roster a S L).get z.1
  let g := scalarArgs (cap := cap) S L x y off box v
  have hm : v ∈ roster a S L := List.get_mem ..
  have all : ∀ e ∈ tape (format S L sh lh v), e.Fits w g := by
    intro e he
    rcases eqn : v with i | _ | r | u
    · simp [eqn,format,tape] at he
      subst e
      exact Nat.two_pow_pos _
    · simp [eqn,format,tape] at he
      subst e
      exact Nat.two_pow_pos _
    · rw [eqn] at hm he
      have hr : r∈S.rows := by simpa [roster] using hm
      simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
      rcases he with rfl | he
      · change 1<2^w; omega
      · change e.Fits w (scalarArgs S L x y off box v)
        rw [eqn]
        exact historical_word S L boxes sh lh priv rep args x y cells off box r hr (widthS r) len three small e he
    · rw [eqn] at he
      simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
      rcases he with rfl | he
      · change 1<2^w; omega
      · change e.Fits w (scalarArgs S L x y off box v)
        rw [eqn]
        exact Stored.fromTags_word_fits (L.tags u) (pin _ (lh u))
          (scalarArgs S L x y off box (.inr (some (.inr u)))) (fun j => scalar_small L y u (widthL u) j.val)
          three ((lh u).trans_lt len) e he
  exact all _ (List.getElem_mem z.2.isLt)

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- Bounds on the fields of the genuine final network directory imply the actual
intermediate-fit obligations of the native history emitter, including all skipped
pieces. Site and final binding sections identify each real cell's physical records. -/
theorem rowPin_fits_final (fs : Orig → List Factor)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N cell siteID edgeID portID state))
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v)
    (widthS : ∀ r, S.width r≤w) (widthL : ∀ r, L.width r≤w) (len : cap<2^w)
    (three : 3<2^w) (limit : Fin C → ℕ) (room : ∀ c, limit c<2^w)
    (bounded : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID
      portID state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (z : (T₀).RowPin) :
    ((tape ((T₀).format z.1))[z.2.val]).Fits w
      (scalarArgs S L x y off box ((roster a S L).get z.1)) := by
  apply rowPin_fits S L boxes sh lh priv rep args x y cells off box widthS widthL len three _ z
  intro c r hr b hb
  have eqn := congrArg CellSparse.Directory.records
    (placed_directory S L boxes sh lh priv rep args x y cells off box N cell siteID edgeID portID state c
      0 (fun _ => 0) fs 0 0 0 0 0 [] historical final resolved bitBase boxBase)
  change (directory S L boxes sh lh priv rep args x y cells off box).cellRecords c.castSucc =
    (FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID portID state c.val ((G₀).reports c.castSucc)).records at eqn
  exact (OAI.Computability.BorderVNP.CellSparse.Packet.record_fields r (bounded c r (eqn ▸ hr)) b hb).trans_lt (max_lt three (room c))

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieNatural
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses

open scoped Classical

variable {D s m np C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (c : Fin C)
local notation3 (prettyPrint := false) "key" => fun v => (cell v).val

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : N.Site → Site)
local notation3 (prettyPrint := false) "size" => fun u => (state u).size

omit [Fintype P] in
private theorem supplied_number (t : Supplied N key c.val) :
    suppliedRow N key c.val edgeID portID t = suppliedRow N cell c edgeID portID (supplied N cell c t) := by
  rcases t with e | p
  · have ends : OAI.Computability.BorderVNP.Packing.CellAddresses.endRow N key c.val edgeID e = OAI.Computability.BorderVNP.Packing.CellAddresses.endRow N cell c edgeID (boundary N cell c e) := by
      simp only [OAI.Computability.BorderVNP.Packing.CellAddresses.endRow,Function.Embedding.coeFn_mk,boundary,Equiv.coe_fn_mk,Fin.val_inj]
      by_cases h : cell (N.src e.val.val) = c <;> simp [h]
    exact congrArg (fun z : Fin m ⊕ Fin m => ((finSumFinEquiv (Sum.inl (finSumFinEquiv z) :
      Fin (m+m) ⊕ Fin np)) : ℕ)) ends
  · rfl

omit [Fintype P] in
private theorem supplied_start (i : Fintype (Supplied N key c.val)) (j : Fintype (Supplied N cell c))
    (t : Supplied N key c.val) :
    @CellSlabs.start _ i (suppliedRow N key c.val edgeID portID) (suppliedWidth N key c.val) t =
      @CellSlabs.start _ j (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (supplied N cell c t) :=
  @start_congr _ _ i j (supplied N cell c) _ _ _ _ (supplied_number N cell c edgeID portID)
    (fun z => by cases z <;> rfl) t

private theorem external : externalBase N key c.val size = externalBase N cell c size := by
  obtain ⟨g,s,_⟩ := FinalReports.bank_sizes N cell state c
  exact congrArg₂ Nat.add g s

private theorem wire (v : {v : N.Site // cell v = c}) (e : Incident N v.val) :
    wireBase N key c.val edgeID portID size ⟨v.val,congrArg Fin.val v.property⟩ e =
      wireBase N cell c edgeID portID size v e := by
  by_cases h : cell (N.src e.val) = cell (N.dst e.val)
  · simp only [wireBase,h,dite_true]
    apply @start_congr _ _ _ _ (inside N cell c) <;> intro _ <;> rfl
  · have hn : (cell (N.src e.val)).val ≠ (cell (N.dst e.val)).val := fun H => h (Fin.ext H)
    simp only [wireBase,h,hn,dite_false]
    apply congrArg₂ Nat.add (external N cell c state)
    apply supplied_start N cell c edgeID portID

private theorem port (v : {v : N.Site // cell v = c}) (p : Attached N v.val) :
    portBase N key c.val edgeID portID size ⟨v.val,congrArg Fin.val v.property⟩ p =
      portBase N cell c edgeID portID size v p := by
  apply congrArg₂ Nat.add (external N cell c state)
  apply supplied_start N cell c edgeID portID

/-- The natural-labelled private cell binding and the finite-labelled physical emitter have
the same entire record list, including empty incidences and both classes of cable endpoints. -/
theorem binding_nat (v : N.Site) :
    Placement.ties N key (cell v).val siteID edgeID portID state ⟨v,rfl⟩ =
      Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩ := by
  unfold Placement.ties
  apply List.map_congr_left
  intro r _
  have hs := site N cell (cell v) siteID state ⟨v,rfl⟩
  rcases r with e | p
  · have hw := wire N cell (cell v) edgeID portID state ⟨v,rfl⟩ e
    simp only [Placement.tie,OAI.Computability.BorderVNP.Packing.Inherited.Placement.offset,Placement.physicalStart,Sum.elim_inl,hs,hw]
  · have hp := port N cell (cell v) edgeID portID state ⟨v,rfl⟩ p
    simp only [Placement.tie,OAI.Computability.BorderVNP.Packing.Inherited.Placement.offset,Placement.physicalStart,Sum.elim_inr,hs,hp]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieFrozen
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical Shortening.PublicCapacity
open FrozenTape Subdivision VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : CellAddressCircuit.Fields s.sites s.edges np C d k w σ) (work : Fin s.sites → Fin w → σ)
variable (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool) (one : 1 < 2^w)

local notation3 (prettyPrint := false) "f" => numeric F work occupied portUsed

private theorem numeric_flag (x : σ → Bool) (r : Row s.edges np) :
    (f).eval x (r,.inl ()) = true ↔ enabled F occupied portUsed x r = true := by
  rw [numeric,(Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.1 x r,input_flag]
  rcases r with ⟨i,side⟩ | p <;> simp [enabled]

private theorem numeric_owner (x : σ → Bool) (r : Row s.edges np) :
    value (fun j => (f).eval x (r,.inr (.inl j))) = FinalTies.owner F x r := by
  simp only [numeric,(Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.2.1]
  exact input_owner F work occupied portUsed x r

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {x : σ → Bool} (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun u => (state u).size)+suppliedSize N cell c < 2^w)
variable (size : ∀ v, (state v).incoming = incoming N v)
variable (hw : ∀ v, value (x ∘ work (rows.site v)) = (state v).work)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
variable (live : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)
local notation3 (prettyPrint := false) "ties" => fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩

include one rep fit size hw used live in
/-- Physical key fields and nine numeric words realize all of the true final bindings,
in stable cable-then-port order. Every enabled row names an attained real site. -/
theorem codeTape_section :
    (tieSchema s.edges np w).Section ((codeTape F work occupied portUsed).eval x)
      ((rows.site.trans F.sites).trans Fin.valEmbedding) ties := by
  let key := fun v => (F.sites (rows.site v)).val
  have data := Views.EndpointData.of_rep N F rows.site rows.edge ports rep
  constructor
  · intro t _ alive
    simp only [codeTape,NineWords.adapt,Frame.select_eval,NineWords.pin] at alive
    obtain ⟨v,r,rfl⟩ := (enabled_iff F occupied portUsed rows ports data used live t).mp
      ((numeric_flag F work occupied portUsed x t).mp alive)
    refine ⟨v,?_⟩
    simp only [FrozenTape.owner,codeTape,NineWords.adapt,Frame.select_eval,NineWords.pin,numeric_owner]
    exact incidence_owner F rows ports data v r
  · intro v
    rw [tieSchema,codeTape,NineWords.atSite]
    let keep := fun r => (f).eval x (r,.inl ()) && decide
      (value (fun j => (f).eval x (r,.inr (.inl j))) = key v)
    have correct (r) : keep r = true ↔ ∃ a, Gates.nameOld rows ports v a = r := by
      simp only [keep,Bool.and_eq_true,decide_eq_true_eq,numeric_flag,numeric_owner]
      simpa only [atKey,Bool.and_eq_true,decide_eq_true_eq,key] using atKey_iff F occupied portUsed rows ports data used live v r
    change ((staticRows s.edges np).filter keep).map _ = _
    rw [selected_names rows ports v keep correct]
    simp only [Placement.ties,List.map_map]
    apply List.map_congr_left
    intro r _
    have room := address_room rows ports cell state F work occupied portUsed rep fit size hw v r
    have cmd := command_eq rows ports cell state F work occupied portUsed rep fit size hw v r
    exact ((Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.2.2
      x (Gates.nameOld rows ports v r) one room.1 room.2).trans (congrArg marked cmd)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieWork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses Word Subdivision.Gates
open scoped Classical

variable {s m np C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m np C d k w σ)

/-- The work-pin prefix leaves all geometry representations available in the same frame. -/
theorem retained_rep {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m)
    (ports : P ↪ Fin np) (f : Frame σ (Fin s × Fin w)) (x : σ → Bool)
    (rep : Represents N cell aux sites edges ports F x) :
    Represents N cell aux sites edges ports (retained F) (f.withInput.eval x) := by
  constructor
  all_goals first
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.owner
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.src
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.dst
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.attach
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.edge
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.stage
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.port
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.edgeHole
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.stageHole
    | simpa only [retained,Function.comp_def,Frame.withInput_eval_inl] using rep.portHole

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin np)
    {x : σ → Bool}

/-- On every represented final network the recovered prefix is the current program's exact work size. -/
theorem recover_value (rep : Represents N cell (fun u => (state u).size) sites edges ports F x)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (f : Frame σ (Fin s × Fin w)) (hf : ∀ i, value (fun j => f.eval x (i,j)) =
      value (x ∘ F.auxWidth i)-value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))) :
    WorkWords.Covers sites (fun u => (state u).work) f x := by
  have h := Views.EndpointData.of_rep N F sites edges ports rep
  have fit (v : N.Site) : incoming N v < 2^w := by
    rw [← hin v]
    exact (Nat.le_add_left (state v).incoming (state v).work).trans_lt
      ((rep.stage v).symm.trans_lt (value_lt _))
  constructor
  · intro v
    rw [hf,rep.stage,Views.input_size N F sites edges ports h fit,← hin v,Site.size,Nat.add_sub_cancel]
  · intro i hi
    rw [hf,rep.stageHole i hi,Nat.zero_sub]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieTerminal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork FrozenTape

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s.sites s.edges np C d k w σ)
    (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    (x : σ → Bool) (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w)
    (hin : ∀ v, (state v).incoming = incoming N v) (one : 1 < 2^w)
    (live : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
    (used : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

include rep fit hin one live used in
/-- Exact native row sequence of absolute final ties at every site, including all
true zero-width incidences, using only the geometry output and true occupancy. -/
theorem terminal_section :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      ((rows.site.trans F.sites).trans Fin.valEmbedding)
      (fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩) := by
  let wf := workFrame F
  let y := wf.withInput.eval x
  have cover := recover_value F N cell state rows.site rows.edge ports rep hin wf
    ((Classical.choose_spec (recover F)).2 x)
  have workRead (v : N.Site) : value (y ∘ recoveredPins (σ := σ) (rows.site v)) = (state v).work := by
    simpa only [y,recoveredPins,Function.comp_def,Frame.withInput_eval_inr] using cover.live v
  have present (i : Fin s.edges) : y ((Sum.inl ∘ occupied) i) = true ↔ i ∈ Set.range rows.edge := by
    simpa only [y,Function.comp_apply,Frame.withInput_eval_inl] using live i
  have image := codeTape_section (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed one
    N rows ports cell state (retained_rep F N cell (fun u => (state u).size) rows.site rows.edge ports wf x rep)
    fit hin workRead present used
  have eqn : (terminalTape F occupied portUsed).eval x =
      (codeTape (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).eval y :=
    funext fun j => Frame.subst_eval _ _ _ _
  rw [eqn]; exact image

include rep fit hin one live used in
/-- With the terminal routing codebook, these true owner keys are exactly the ordinary row IDs. -/
theorem terminal_id_section (ordinal : ∀ i, (F.sites i).val = i.val) :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩) := by
  have eqn : ((rows.site.trans F.sites).trans Fin.valEmbedding) = (rows.site.trans Fin.valEmbedding) :=
    Function.Embedding.ext (fun v => ordinal (rows.site v))
  exact eqn ▸ terminal_section F occupied portUsed N rows ports cell state x rep fit hin one live used

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistorySource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchLookup ParseBatchCounts PackedHistogram
open VPVNP.VerifierNetwork LiveWords

variable {σ : Type}

private theorem extend_value {z s : ℕ} (h : s≤z) (zero : σ) (f : Fin s → σ) (x : σ → Bool)
    (hz : x zero = false) : value (fun j => x (extend h zero f j)) = value (x ∘ f) := by
  have cast_value {n m : ℕ} (he : n=m) (v : Fin m → Bool) : value (v ∘ Fin.cast he)=value v := by
    cases he; rfl
  have e := prepend_map x (fun _ : Fin (z-s) => zero) f
  have hc := cast_value (show z=s+(z-s) by omega) (x ∘ prepend (fun _ : Fin (z-s) => zero) f)
  exact hc.trans ((congrArg value e).trans (by simp [value_prepend,Function.comp_def,hz,OAI.Computability.BorderVNP.Packing.Inherited.zero_value]))

variable {a C cap k w d t q : ℕ} {R B U V E : Type} [Fintype σ] [Fintype E]
variable (S : Schema R B) (L : Schema U V) (A₀ : Access R B U V E σ a d t k w)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)

omit [Fintype σ] in
private theorem one_value {T X : Type} {m : ℕ} (f : Pins T X m → σ) (zero : σ) (schema : Schema T X)
    (bound : ∀ r, schema.width r ≤ w) (x : σ → Bool) (hz : x zero = false) (r : T) (j : Fin cap) :
    value (fun b => x (oneScalar f zero schema bound r j b)) = OAI.Computability.BorderVNP.CellPacketGeometry.History.readScalar schema (x ∘ f) r j.val := by
  by_cases h : j.val < (schema.tags r).length
  · simp only [oneScalar,h,dite_true,extend_value _ _ _ _ hz,OAI.Computability.BorderVNP.CellPacketGeometry.History.readScalar]
    rfl
  · simp [oneScalar,h,OAI.Computability.BorderVNP.CellPacketGeometry.History.readScalar,hz,OAI.Computability.BorderVNP.Packing.Inherited.zero_value]

variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
variable (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)
local notation3 (prettyPrint := false) "F₀" => source (cap := cap) S L A₀ hd ht room croom hs hl

include old last in
omit [Fintype E] in
theorem anchors_value (i : Fin (roster a S L).length) : value (fun j => (anchors S L A₀ hd ht room).eval x (i,j)) =
    (anchor S L (x ∘ A₀.history) (x ∘ A₀.binding) i).val := by
  have e : (Frame.initial (id : σ → σ)).eval x = x := funext fun j => Frame.initial_eval ..
  simpa only [anchors,Frame.step_eval,e,wordValue] using request_value A₀ hd ht room S L x old last i

include old last in
theorem source_cell (values : ∀ s, value (fun j => x (A₀.table s (.inl j))) = (cells s).val)
    (i : Fin (roster a S L).length) : value (fun j => (F₀).eval x (.inl (.inl (i,j)))) =
      (cellOf S L (x ∘ A₀.history) (x ∘ A₀.binding) cells i).val := by
  simp only [source,selectPin,Frame.select_eval,Frame.withInput_eval_inr,sites_bits S L A₀ hd ht room croom x old last,Sum.elim_inl,cellOf]
  cases siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i) with
  | none => exact value_encode _
  | some s => exact values s

include old last in
theorem source_scalar (hz : x A₀.zero = false)
    (starts : ∀ s b, value (fun j => x (A₀.table s (.inr (b,j)))) = (if b then box else off) s)
    (i : Fin (roster a S L).length) (g : Field cap) :
    value (fun j => (F₀).eval x (.inr (i,g,j))) =
      scalarArgs S L (x ∘ A₀.history) (x ∘ A₀.binding) off box ((roster a S L).get i) g := by
  rcases g with b | field
  · simp only [source,selectPin,Frame.select_eval,Frame.withInput_eval_inr,sites_bits S L A₀ hd ht room croom x old last,Sum.elim_inr,scalarArgs]
    cases siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i) with
    | none => exact OAI.Computability.BorderVNP.Packing.Inherited.zero_value
    | some s => exact starts s b
  · simp only [source,selectPin,Frame.select_eval,Frame.withInput_eval_inl]
    rcases (roster a S L).get i with j | _ | r | u
    · simp [scalarArgs,scalarPin,hz,OAI.Computability.BorderVNP.Packing.Inherited.zero_value]
    · simp [scalarArgs,scalarPin,hz,OAI.Computability.BorderVNP.Packing.Inherited.zero_value]
    · exact one_value A₀.history A₀.zero S hs x hz r field
    · exact one_value A₀.binding A₀.zero L hl x hz u field

theorem source_field (e : E) (j : Fin w) : (F₀).eval x (.inl (.inr (.inl (e,j)))) = x (A₀.field (e,j)) := by
  simp [source,selectPin]

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryFeeds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork Crossing LiveWords CellSparse Packet
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

variable (F : Feeds σ R B U V E a d t k w)

local notation3 (prettyPrint := false) "A₀" => (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)

theorem Feeds.history_read (x : σ → Bool) : F.frame.eval x ∘ (A₀).history = F.history.eval x := by
  funext j; simp [Feeds.frame,access]

theorem Feeds.binding_read (x : σ → Bool) : F.frame.eval x ∘ (A₀).binding = F.binding.eval x := by
  funext j; simp [Feeds.frame,access]

theorem Feeds.table_read (x : σ → Bool) (s : Fin a) (col : Column k w) :
    F.frame.eval x ((A₀).table s col) = F.table.eval x (s,col) := by simp [Feeds.frame,access]

theorem Feeds.field_read (x : σ → Bool) (e : E × Fin w) : F.frame.eval x ((A₀).field e) = F.field.eval x e := by
  simp [Feeds.frame,access]

theorem Feeds.zero_read (x : σ → Bool) : F.frame.eval x (A₀).zero = false := by
  simp [Feeds.frame,access,flag,StatementCircuit.Expr.eval]

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)

variable (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryOrderedBuffer
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C q k w : ℕ}
variable (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) (anchors : Frame σ (Fin s × Fin q))
variable (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (pad : s<2^q) (dest H : ℕ) (x : σ → Bool)
variable (owner : Fin s → Fin C) (anchor : Fin s → Fin s) (linked : ∀ i, owner (anchor i)=owner i)

local notation3 (prettyPrint := false) "g₀" => up.eval x
local notation3 (prettyPrint := false) "args₀" => fun (e : E) => value fun (j : Fin w) => (g₀) (.inl (.inr (.inl (e,j))))
local notation3 (prettyPrint := false) "fields₀" => fun (i : Fin s) (e : I) => value fun (j : Fin w) => (g₀) (.inr (i,e,j))
local notation3 (prettyPrint := false) "D₀" => T.directory owner (args₀) (fields₀)
local notation3 (prettyPrint := false) "G₀" => (D₀).regroup anchor
local notation3 (prettyPrint := false) "sorted₀" => T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad

include linked in
private theorem wordExtent : T.atoms.length=(G₀).words.length :=
  (((D₀).regroup_wordCapacity anchor rfl linked).trans (T.wordCapacity owner (args₀) (fields₀))).symm

private theorem chunkExtent : T.chunkLabels.length=((G₀).referenceRows pin).length := by
  simpa only [List.length_map] using congrArg List.length
    ((T.chunkLabels_eval owner (args₀) (fields₀) pin).trans ((D₀).regroup_owners anchor pin).symm)

variable (wide : 2^T.recordDepth ≤ 2^(w+k)) (keysFit : C<2^k)
variable (actual : ∀ i : Fin s, value (fun j : Fin q => anchors.eval x (i,j))=(anchor i).val)
variable (keys : ∀ i : Fin s, value (fun j : Fin k => up.eval x (.inl (.inl (i,j))))=(owner i).val)
variable (boxFit : ∀ c : Fin C, ((branchDirectory T up x owner anchor).cellBoxes c).length<2^w)
variable (rowFit : ∀ c : Fin C, ((branchDirectory T up x owner anchor).cellRecords c).length<2^w)
variable (fits : ∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (runtimeFields up x z.1))
variable (lit : ∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2=.literal n → n<2^w)

include linked wide keysFit actual keys boxFit rowFit fits lit in
private theorem ordered_inputs :
    (∀ i : Fin T.atoms.length, ((G₀).words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (SiteSort.pair ((sorted₀).eval x) i)) ∧
    (∀ i : Fin T.chunkLabels.length, value (fun j => (sorted₀).eval x (.inr (.inl (i,j)))) =
      (((G₀).referenceRows pin).get (i.cast (chunkExtent T up pin x owner anchor))).1.val) ∧
    (fun e => value fun j => (sorted₀).eval x (.inr (.inr (.inl (e,j))))) = T.arguments (args₀) (fields₀) ∧
    (sorted₀).eval x (.inr (.inr (.inr ()))) = (g₀) (.inl (.inr (.inr ()))) := by
  have rows (c : Fin C) := ((D₀).regroup_counts anchor rfl linked c).symm.trans_lt (rowFit c)
  obtain ⟨_,labels,argsOk,ok⟩ := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2
    x owner keys keysFit boxFit rows fits lit
  obtain ⟨words,rest⟩ := T.orderedPins_values up anchors baseOwner T.sort_rooms.2.2 pad wide x owner anchor linked
    actual keys keysFit boxFit rows fits lit
  refine ⟨words,?_,funext (fun e => (congrArg value (funext fun j => rest (.inr (.inl (e,j))))).trans (argsOk e)),
    (rest _).trans ok⟩
  intro i
  have h := congrArg (fun ys : List (Fin C) => ys[i.val]?)
    ((T.chunkLabels_eval owner (args₀) (fields₀) pin).trans ((D₀).regroup_owners anchor pin).symm)
  have bound : i.val < ((G₀).referenceRows pin).length := (i.cast (chunkExtent T up pin x owner anchor)).isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,
    Option.map_some,Option.some.injEq] at h
  exact (congrArg value (funext fun j => rest (.inl (i,j)))).trans ((labels i).trans (congrArg Fin.val h))

include linked wide keysFit actual keys boxFit rowFit fits lit in
/-- A combined native emitter which publishes every word of this one Boolean
frame at the stated addresses supplies the genuine typed site-major buffers,
with the canonical three sort depths of the template. -/
theorem Template.ordered_buffers (sourceFit : dest+2^T.publicDepth<2^w) (hd : 2^T.chunkDepth≤2^w)
    (header : H<2^w) (one : 1<2^w) (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val) =
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^T.publicDepth)), Schema.Buffers (G₀)
      (wordExtent T up x owner anchor linked ▸ T.sort_rooms.1) (chunkExtent T up pin x owner anchor ▸ T.sort_rooms.2.1)
      dest H (fun i => (((G₀).referenceRows pin).get i).2) (fun i => (((G₀).referenceRows pin).get i).1)
      (T.arguments (args₀) (fields₀)) mem π := by
  obtain ⟨words,ids,argsEq,_⟩ := ordered_inputs T up anchors baseOwner pin pad x owner anchor linked wide keysFit
    actual keys boxFit rowFit fits lit
  obtain ⟨π,buf⟩ := Schema.fixed_buffers_of_output T.sort_rooms.1 T.sort_rooms.2.1 dest H
    (T.reference baseOwner pin) (sorted₀) x keysFit sourceFit hd header one (G₀) pin
    (wordExtent T up x owner anchor linked) (chunkExtent T up pin x owner anchor)
    (T.fixedReference_regroup baseOwner owner pin (args₀) (fields₀) anchor linked) words ids mem output
  exact ⟨π,argsEq ▸ buf⟩

end CellPacketGeometry.LiveWords

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork LiveWords CellSparse Packet GeometryFrameEncoding

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

/-- Read any published word bit or the validity bit of the ordered packet bank
from the true retained feed frame of the single native emitter. -/
theorem Feeds.ordered_eval (F : Feeds σ R B U V E a d t k w)
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
    (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
    (pad : (roster a S L).length<2^q) (dest H : ℕ) (x : σ → Bool) (z) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).eval x z =
    ((template S L boxes sh lh priv rep).orderedFrame
      (source (cap := cap) S L access hd ht room croom hs hl) (anchors S L access hd ht room)
      base pointer pad dest H).eval (F.frame.eval x) z :=
  Frame.subst_eval ..

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRetainedProfileImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP.VerifierNetwork VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open Packing Packing.CellAddressCircuit Packing.RoutingOutputs ParseBatchSort

variable {Γ Z H : Type*} [Fintype Γ] [Fintype Z] [Fintype H] {s m n C d k b J A v o W : ℕ}

/-- Recover every section of the actual returned packet emitter from the
physical words at the end of startup and pin preparation. This also applies
when the caller has kept the complete prefix return instead of its inner
geometry-only trace. -/
theorem packet_image_of_words (B : Fields s m n C d k b (Z ⊕ Bool)) (keys : k≤b) (width : b≤W)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (controls : Fin v → Fin (2^b))
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o b)) (src : Frame Γ (Z ⊕ Bool)) (keep : Frame Γ H)
    (y : Γ → Bool) (constants : ∀ bit, src.eval y (.inr bit) = bit)
    (dest : ℕ) (result : Memory W)
    (returned : ∀ i, readings result (dest+i.val) = value (fun j =>
      (emitter B keys old ports (privateControls B old controls packet) src keep).eval y (i,j))) :
    Image B old ports (src.eval y) dest (readings result) ∧
      (∀ i : Fin (C+(J+C)), readings result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        value (fun j => (privateViews B old).eval (src.eval y) (i,j))) ∧
      (∀ i : Fin v, readings result (controlsBase dest m C J A+i.val) = (controls i).val) ∧
      ∀ i : Fin o, readings result (packetBase dest m C J A v+i.val) =
        value (fun j => packet.eval (Sum.elim (src.eval y) (keep.eval y)) (.inl (i,j))) := by
  let rest := atExtra (privateControls B old controls packet) (keep.eval y)
  have low (f : Fin b → Bool) : (word W (value f)).val=value f :=
    word_val W _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width))
  have raw (i : Fin (m*3+(RoutingOutputs.count m C J A+((C+(J+C))+(v+o))))) :
      result (dest+i.val) = word W (value (fun j => (full B keys old ports rest).eval (src.eval y) (.inl (i,j)))) := by
    apply Fin.ext
    rw [low]
    simpa only [emitter_eval,readings,rest] using returned i
  obtain ⟨image,extra⟩ := of_packed_words B keys width old ports rest (src.eval y) dest result raw
  have data (i : Fin ((C+(J+C))+(v+o))) :
      readings result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        value (fun j => (privateControls B old controls packet).eval (Sum.elim (src.eval y) (keep.eval y)) (.inl (i,j))) := by
    simpa only [rest,atExtra_eval,readings] using (congrArg Fin.val (extra i)).trans (low _)
  refine ⟨image,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · simpa only [privateControls,GeometryOutput.prepend_first,lift_eval,Fin.val_castAdd] using data (i.castAdd (v+o))
  · have val := data (Fin.natAdd (C+(J+C)) (i.castAdd o))
    simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_first,controlWords,
      Frame.initial_eval,constants,Fin.val_natAdd,Fin.val_castAdd,ParseBatchCounts.value_encode] at val
    have addr : controlsBase dest m C J A+i.val =
      dest+m*3+RoutingOutputs.count m C J A+(C+(J+C)+i.val) := by dsimp [controlsBase,bases,RoutingOutputs.count]; omega
    exact addr ▸ val
  · have val := data (Fin.natAdd (C+(J+C)) (Fin.natAdd v i))
    simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_rest,Fin.val_natAdd] at val
    have addr : packetBase dest m C J A v+i.val =
      dest+m*3+RoutingOutputs.count m C J A+(C+(J+C)+(v+i.val)) := by
      dsimp [packetBase,controlsBase,bases,RoutingOutputs.count]; omega
    exact addr ▸ val

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.TerminalTable

open Crossing Packing CellAddressCircuit CellAddresses Inherited FrozenTape CellSparse CellSparse.Packet
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

private theorem owner_value (cpos : 0<C) (x : σ → Bool) (i : Fin a) :
    value (fun j => (owners F).eval x (i,j)) = (cell F cpos x i).val := by
  have fits (v : ℕ) : decoded F v < 2^k := (decoded_small F cpos v).trans_le (cellRoom F)
  simpa only [owners,cell,decoded,wordValue,fixed,StatementCircuit.Expr.eval,value_encode,Fin.val_castLE,Function.comp_def]
    using queries_value (layout (Fin C) (Fin a)) (fun c => fixed (σ := σ) (F.cells c))
      (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j)) x
      (by intro v; simpa only [decoded,fixed_value,Fin.val_castLE] using fits v) i

variable (boxes : Fin a → List (Source.Box Orig))

/-- Reading the owner column identifies the actual real cell on every padded site ID. -/
theorem bank_cell (cpos : 0<C) (x : σ → Bool) (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inl j))) = (cell F cpos x i).val := by
  simpa only [bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inl]
    using owner_value F cpos x i

/-- The bit-start pin reads the terminal physical address scan at its stable site ID. -/
theorem bank_bits (x : σ → Bool) (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inr (false,j)))) = bitStart F x i := by
  simp only [bank,pin,parallelFrame_eval_inl,bitStart]

private theorem counts_values (cpos : 0<C) (x : σ → Bool)
    (room : ∀ c, (BankBoxOrdinal.table (fun j => (cell F cpos x j).val) boxes c).length < 2^w) :
    let z := (counts (w := w) boxes).eval ((owners F).eval x)
    (∀ i, BankBoxOrdinal.ownerWord z i = (cell F cpos x i).val) ∧
      ∀ i, BankBoxOrdinal.countWord (w := w) z i = (boxes i).length := by
  intro z
  constructor
  · intro i
    simpa only [z,counts,BankBoxOrdinal.ownerWord,Frame.step_eval,Sum.elim_inl,StatementCircuit.Expr.eval,
      Frame.initial_eval,id_eq] using owner_value F cpos x i
  · intro i
    have small := Finset.single_le_sum (s := Finset.univ)
      (f := fun u : Fin a => if (cell F cpos x u).val=(cell F cpos x i).val then (boxes u).length else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have fits := room (cell F cpos x i).val
    rw [BankBoxOrdinal.table_length] at fits
    have len : (boxes i).length < 2^w := (by simpa only [ite_true] using small : (boxes i).length ≤ _).trans_lt fits
    simp only [z,counts,BankBoxOrdinal.countWord,Frame.step_eval,Sum.elim_inr,fixed,StatementCircuit.Expr.eval,
      value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt len]

/-- The physical box-prefix scan gives every padded site its true merged base,
using the raw owner inputs and the once-serialized box counts. -/
theorem bank_boxes (cpos : 0<C) (x : σ → Bool)
    (room : ∀ c, (BankBoxOrdinal.table (fun j => (cell F cpos x j).val) boxes c).length < 2^w)
    (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inr (true,j)))) = boxStart F boxes cpos x i := by
  let z := (counts (w := w) boxes).eval ((owners F).eval x)
  obtain ⟨ho,hc⟩ := counts_values F boxes cpos x room
  have sums (c : ℕ) : (∑ u, if BankBoxOrdinal.ownerWord z u = c then BankBoxOrdinal.countWord z u else 0) < 2^w := by
    simpa only [z,ho,hc,BankBoxOrdinal.table_length] using room c
  have pre := BankBoxOrdinal.frame_value z sums i
  simpa only [bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inr,
    z,funext ho,funext hc,boxStart] using pre

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (actual : N.Site → Fin C) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (state : N.Site → Site) {x : σ → Bool}

/-- The final typed private-bank address at a live site, expressed using the
natural cell names of the history initializer. -/
theorem bitStart_live
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N actual c+siteSize N actual c (fun v => (state v).size)+suppliedSize N actual c < 2^w)
    (v : N.Site) : bitStart F x (siteID v) =
      siteBase N (fun z => (actual z).val) (actual v).val siteID (fun z => (state z).size) ⟨v,rfl⟩ := by
  exact (CellAddressViews.site_value N actual _ siteID edgeID portID F physical fit v).trans
    (OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site N actual (actual v) siteID state ⟨v,rfl⟩).symm

end CellPacketGeometry.History.Native.TerminalTable

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork ParseBatchSort CellSparse LiveWords

variable {a C cap k w d t q : ℕ} {R B U V E σ A : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable (siteID : A ↪ Fin a) (state : A → Site) (binding : A → List Record)
variable (historic : S.Image (F.history.eval x) (siteID.trans Fin.valEmbedding) state)
variable (final : L.Section (F.binding.eval x) (siteID.trans Fin.valEmbedding) binding)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)
local notation3 (prettyPrint := false) "A₀" => (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
local notation3 (prettyPrint := false) "up₀" => source (cap := cap) S L A₀ hd ht room croom hs hl
local notation3 (prettyPrint := false) "site₀" => anchor S L (F.history.eval x) (F.binding.eval x)
local notation3 (prettyPrint := false) "cells₀" => cellOf S L (F.history.eval x) (F.binding.eval x) cells

include historic final in
/-- All raw numerical pins required by the native ordered geometry come from
the four actual feed frames, with the two historical owner-range guarantees
derived from the installed per-site programs. -/
theorem Feeds.bus (tc : ∀ i, value (fun j => F.table.eval x (i,.inl j))=(cells i).val)
    (ts : ∀ i b, value (fun j => F.table.eval x (i,.inr (b,j)))=(if b then box else off) i) :
    (∀ i, value (fun j => (anchors S L A₀ hd ht room).eval (F.frame.eval x) (i,j)) = (site₀ i).val) ∧
    (∀ i, value (fun j => (up₀).eval (F.frame.eval x) (.inl (.inl (i,j)))) = (cells₀ i).val) ∧
    (fun (e : E) => value (fun j => (up₀).eval (F.frame.eval x) (.inl (.inr (.inl (e,j)))))) = F.arguments x ∧
    (fun (i : Fin (roster a S L).length) (g : Field cap) => value (fun j => (up₀).eval (F.frame.eval x) (.inr (i,g,j)))) =
      fun i => scalarArgs S L (F.history.eval x) (F.binding.eval x) off box ((roster a S L).get i) := by
  have old (r : R) (hr : r∈S.rows) (active : F.frame.eval x ((A₀).history (.inl (r,.inl ()))) = true) :
      owner (F.frame.eval x ∘ (A₀).history) r < a := by
    rw [F.history_read]
    have yes := (congrFun (F.history_read x) (.inl (r,.inl ()))).symm.trans active
    obtain ⟨v,hit⟩ := historic.owners r hr yes
    rw [hit]
    exact (siteID v).isLt
  have last (r : U) (hr : r∈L.rows) (active : F.frame.eval x ((A₀).binding (.inl (r,.inl ()))) = true) :
      owner (F.frame.eval x ∘ (A₀).binding) r < a := by
    rw [F.binding_read]
    have yes := (congrFun (F.binding_read x) (.inl (r,.inl ()))).symm.trans active
    obtain ⟨v,hit⟩ := final.owners r hr yes
    rw [hit]
    exact (siteID v).isLt
  refine ⟨fun i => ?_,fun i => ?_,?_,?_⟩
  · simpa only [F.history_read,F.binding_read] using
      anchors_value S L A₀ hd ht room (F.frame.eval x) old last i
  · have cellsRead s : value (fun j => F.frame.eval x ((A₀).table s (.inl j))) = (cells s).val := by
      simpa only [F.table_read] using tc s
    simpa only [F.history_read,F.binding_read] using source_cell (cap := cap) S L A₀ hd ht room croom hs hl
      (F.frame.eval x) cells old last cellsRead i
  · funext e
    simp only [source_field,F.field_read,Feeds.arguments]
  · funext i g
    have starts s b : value (fun j => F.frame.eval x ((A₀).table s (.inr (b,j)))) = (if b then box else off) s := by
      simpa only [F.table_read] using ts s b
    simpa only [F.history_read,F.binding_read] using source_scalar S L A₀ hd ht room croom hs hl (F.frame.eval x)
      off box old last (F.zero_read x) starts i g

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Crossing Shortening Packing Packing.Inherited FrozenTape VPVNP.VerifierNetwork ParseBatchSort
open CellSparse Packet LiveWords SiteWords Packing.BankPacket

private theorem published {A O E : Type} {c : ℕ} {G : SiteWords.Directory A O c} {p d dest H : ℕ}
    (pointer : O → E) {arg : E → ℕ} {mem : ℕ → ℕ} {hf : c+G.words.length+c≤2^p}
    {hs : c+(CellPacketGeometry.Schema.coords (G.referenceRows pointer).length).length+c≤2^d} {π : Equiv.Perm (Fin (2^p))}
    (h : CellPacketGeometry.Schema.Buffers G hf hs dest H
      (fun i => ((G.referenceRows pointer).get i).2) (fun i => ((G.referenceRows pointer).get i).1) arg mem π) :
    Published G p d dest H pointer arg mem := ⟨hf,hs,π,h⟩

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin n) (ports : P ↪ Fin p) (state : N.Site → Site)
local notation3 (prettyPrint := false) "T₀" => template S L boxes sh lh priv rep
local notation3 (prettyPrint := false) "args₀" => F.arguments x
local notation3 (prettyPrint := false) "hist₀" => F.history.eval x
local notation3 (prettyPrint := false) "bind₀" => F.binding.eval x
local notation3 (prettyPrint := false) "G₀" => directory S L boxes sh lh priv rep args₀ hist₀ bind₀ cells off box
local notation3 (prettyPrint := false) "fields₀" => fun (i : Fin (roster a S L).length) => scalarArgs (cap := cap) S L hist₀ bind₀ off box ((roster a S L).get i)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (keysFit : C+1<2^k)
variable (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
variable (baseOwner : Fin (roster a S L).length → Fin (C+1))
variable (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- One true joint geometry output supplies both ordered RAM buffers of every
cell. Source arithmetic and range validity are derived from physical field,
factor and network-record bounds; no per-slot sorted-data hypotheses enter. -/
theorem Feeds.buffers (fs : Orig → List Factor)
    (historical : S.Image hist₀ (sid.trans Fin.valEmbedding) state)
    (last : L.Section bind₀ (sid.trans Fin.valEmbedding) (FinalCell.binding N cell sid edges ports state))
    (resolved : ∀ i, (boxes i).map (Source.factors fs)=FinalCell.slots sid (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (sid v) = CellAddresses.siteBase N cell (cell v) sid (fun u => (state u).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (sid v) = FinalCell.firstBox sid (fun i => (cells i).val) state v)
    (tc : ∀ i, value (fun j => F.table.eval x (i,.inl j))=(cells i).val)
    (ts : ∀ i b, value (fun j => F.table.eval x (i,.inr (b,j)))=(if b then box else off) i)
    (wide : 2^(T₀).recordDepth ≤ 2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+L.rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w)
    (reportRows : ∀ c, (rep c).length<2^w) (vectors : ∀ c r, r∈rep c → r.length<2^w)
    (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (cells i).val) N cell sid edges ports state
      c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : dest+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : H<2^w)
    (mem : ℕ → ℕ) (read : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth),
      mem (dest+i.val)=value (fun j => (F.ordered S L boxes sh lh priv rep hd ht room
        (Nat.lt_trans (Nat.lt_succ_self C) keysFit) hs hl baseOwner pointer pad dest H).eval x (.inl (i,j)))) :
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth dest H pointer ((T₀).arguments args₀ fields₀) mem := by
  let croom : C<2^k := Nat.lt_trans (Nat.lt_succ_self C) keysFit
  let up := source (cap := cap) S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
    hd ht room croom hs hl
  let keys := anchors S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w) hd ht room
  let owner := cellOf S L hist₀ bind₀ cells
  let anch := anchor (a := a) S L hist₀ bind₀
  let input := F.frame.eval x
  obtain ⟨ha,hc,ea,ef⟩ := F.bus S L x cells off box sid state _ historical last hd ht room croom hs hl tc ts
  change OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords.runtimeArgs up input = args₀ at ea
  change OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords.runtimeFields up input = fields₀ at ef
  have linked : ∀ i, owner (anch i)=owner i := anchored S L hist₀ bind₀ cells
  have dEq : OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords.branchDirectory (T₀) up input owner anch = G₀ := by
    change ((T₀).directory owner _ _).regroup anch = _
    rw [ea,ef]
    rfl
  have cnt := cell_counts_fit S L boxes sh lh priv rep args₀ hist₀ bind₀ cells off box boxRoom rowRoom
  have fit z := rowPin_fits_final S L boxes sh lh priv rep args₀ hist₀ bind₀ cells off box N cell sid edges ports state fs
    historical last resolved bitBase boxBase hs hl capRoom three limit limitRoom bounds z
  have rfit (z : (T₀).RowPin) : ((tape ((T₀).format z.1))[z.2.val]).Fits w (OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords.runtimeFields up input z.1) :=
    by rw [ef]; exact fit z
  have literals := History.literal_fits S L boxes sh lh priv rep known reportRows vectors
  have outputs (i) : mem (dest+i.val) = value (fun j => ((T₀).orderedFrame up keys baseOwner pointer pad dest H).eval input (.inl (i,j))) :=
    (read i).trans (congrArg value (funext fun j => F.ordered_eval S L boxes sh lh priv rep hd ht room croom hs hl
      baseOwner pointer pad dest H x (.inl (i,j))))
  obtain ⟨π,out⟩ := (T₀).ordered_buffers up keys baseOwner pointer pad dest H input owner anch linked wide keysFit
    ha hc (fun c => dEq.symm ▸ (cnt c).1) (fun c => dEq.symm ▸ (cnt c).2) rfit literals
    sourceRoom descRoom header (by omega) mem outputs
  have image : Published (OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords.branchDirectory (T₀) up input owner anch) (T₀).publicDepth (T₀).chunkDepth dest H pointer
      ((T₀).arguments (OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords.runtimeArgs up input) (OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords.runtimeFields up input)) mem := published pointer out
  rw [dEq,ea,ef] at image
  exact image

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieBinding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork FrozenTape

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s.sites s.edges np C d k w σ) (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)
variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    (x : σ → Bool) (rep : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w)
    (inc : ∀ v, (state v).incoming = incoming N v) (one : 1 < 2^w)
    (live : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
    (used : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

include rep fit inc one live used in
/-- The ordinary terminal-site codebook and its recovered work fields yield exactly
the natural-cell directory's binding rows for every real host. The records already
contain absolute cell-local starts, so their native fields are read with offset zero. -/
theorem terminal_bindings (ordinal : ∀ i, (F.sites i).val = i.val) :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have h := terminal_id_section F occupied portUsed N rows ports cell state x rep fit inc one live used ordinal
  exact ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked)
    (binding_nat N cell rows.site rows.edge ports state v).symm)⟩

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryTerminalFeeds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape
open CellSparse Packet CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort
open PackedHistoryCircuit.Retained

variable {s : Shape} {n C d k w t : ℕ} {Z H R B E Orig : Type}
variable [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E]
variable (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : Frame (Z ⊕ H) (Pins R B t)) (fields : Frame (Z ⊕ H) (E × Fin w)) (valid : Z)

local notation3 (prettyPrint := false) "f₀" => feeds F occupied portUsed boxes old fields valid
variable (z : Z → Bool) (h : H → Bool) (cp : 0<C)
local notation3 (prettyPrint := false) "x₀" => Sum.elim z h

/-- The three per-site numerical table assumptions of the packet reducer are
actual physical cell, bit and stable box scans. -/
theorem table_values (room : ∀ c, (BankBoxOrdinal.table (fun j => (TerminalTable.cell F cp z j).val) boxes c).length < 2^w) :
    (∀ i, value (fun j => (f₀).table.eval x₀ (i,.inl j)) = (TerminalTable.cell F cp z i).val) ∧
    (∀ i b, value (fun j => (f₀).table.eval x₀ (i,.inr (b,j))) =
      (if b then TerminalTable.boxStart F boxes cp z else TerminalTable.bitStart F z) i) := by
  constructor
  · intro i
    simp only [feeds,lift_eval,Frame.select_eval]
    exact TerminalTable.bank_cell F boxes cp z i
  · intro i b
    cases b
    · simp only [feeds,lift_eval,Frame.select_eval,Bool.false_eq_true,ite_false]
      exact TerminalTable.bank_bits F boxes z i
    · simp only [feeds,lift_eval,Frame.select_eval,ite_true]
      exact TerminalTable.bank_boxes F boxes cp z room i

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable (rep : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

include rep sizeFit in
/-- The true, emitted absolute final incidence tape realizes the entire
site-local binding list of the same sorted network directory. -/
theorem bindings (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (one : 1<2^w)
    (live : ∀ i, z (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports) (ordinal : ∀ i, (F.sites i).val=i.val) :
    (FinalTies.tieSchema s.edges n w).Section ((f₀).binding.eval x₀) (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have eqn : (f₀).binding.eval x₀ = (FinalTies.terminalTape F occupied portUsed).eval z :=
    funext fun j => lift_eval _ _ _ j
  rw [eqn]
  exact FinalTies.terminal_bindings F occupied portUsed N rows ports cell state z rep sizeFit incoming one live used ordinal

include rep sizeFit in
/-- On every actual host the computed two offsets are precisely those used by
the semantic final directory, including the relabeling of inherited box IDs. -/
theorem starts (fs : Orig → List Factor)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    :
    (∀ v, TerminalTable.bitStart F z (rows.site v) =
      siteBase N (fun v => (cell v).val) (cell v).val rows.site (fun v => (state v).size) ⟨v,rfl⟩) ∧
    (∀ v, TerminalTable.boxStart F boxes cp z (rows.site v) =
      FinalCell.firstBox rows.site (fun j => (TerminalTable.cell F cp z j).val) state v) := by
  have same i : (boxes i).length = (FinalCell.slots rows.site (fun v => (state v).boxes) i).length :=
    (List.length_map ..).symm.trans (congrArg List.length (resolved i))
  exact ⟨TerminalTable.bitStart_live F N cell rows.site rows.edge ports state rep sizeFit,fun v => by
    simp only [TerminalTable.boxStart,FinalCell.firstBox,same]⟩

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryTerminalReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs

variable {s : Shape} {n C d k w t cap q J P active reserve control : ℕ}
variable {X Y Z H R B E Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w)) (valid : Z ⊕ Bool)
variable (S : FrozenTape.Schema R B)
local notation3 (prettyPrint := false) "L₀" => FinalTies.tieSchema s.edges n w
local notation3 (prettyPrint := false) "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
variable (priv : Fin (C+1) → E) (reports : Fin (C+1) → List (List E))
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (original : Fin J → Fin s.sites) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 (prettyPrint := false) "y₀" => Retained.branch aug ord fit x word
local notation3 (prettyPrint := false) "z₀" => src.eval y₀
local notation3 (prettyPrint := false) "h₀" => keep.eval y₀
local notation3 (prettyPrint := false) "read₀" => Sum.elim z₀ h₀
local notation3 (prettyPrint := false) "c₀" => TerminalTable.cell F cp z₀
local notation3 (prettyPrint := false) "off₀" => TerminalTable.bitStart F z₀
local notation3 (prettyPrint := false) "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 (prettyPrint := false) "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 (prettyPrint := false) "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- The semantic memory image at this stage is determined by exactly its returned packet words. -/
theorem published_ram (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (ram : ℕ → ℕ) (words : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), ram (packetAt+i.val) =
      value (fun j => (emit₀).eval read₀ (.inl (i,j)))) :
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      ram ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) := by
  have last := bindings F occupied portUsed boxes old fields valid z₀ h₀ N rows ports cell state physical sizeFit
    incoming (by omega) live used ordinal
  have room c : (BankBoxOrdinal.table (fun j => (c₀ j).val) boxes c).length < 2^w := by
    rw [BankBoxOrdinal.table_length]
    exact (Finset.sum_le_sum (fun i _ => by split <;> simp)).trans_lt boxRoom
  obtain ⟨tc,ts⟩ := table_values F occupied portUsed boxes old fields valid z₀ h₀ cp room
  obtain ⟨bits,ids⟩ := starts F boxes z₀ cp N rows ports cell state physical sizeFit fs resolved
  constructor
  · exact (f₀).buffers S (L₀) boxes sh lh priv reports read₀ c₀ off₀ box₀ N (fun v => (cell v).val)
      rows.site rows.edge ports state oldKey bindKey siteRoom keyRoom hs (fun _ => le_rfl) base pointer pad packetAt hdr
      fs hist last resolved bits ids tc ts wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
      bounds sourceRoom descRoom header _ words
  · intro c slot pb db eb sb bb ext
    exact placed_directory S (L₀) boxes sh lh priv reports ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀)
      c₀ off₀ box₀ N (fun v => (cell v).val) rows.site rows.edge ports state c hdr slot fs pb db eb sb bb ext
      hist last resolved bits ids

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- The contiguous packet result words identify every descriptor and every
real cell's network directory. This also applies after a longer native
preparation whose RAM contains these same words. -/
theorem published_words (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (words : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), readings result (packetAt+i.val) =
      value (fun j => (emit₀).eval read₀ (.inl (i,j)))) :
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      (readings result) ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) :=
  published_ram F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey
    siteRoom keyRoom base pointer pad hdr (control:=control) src keep aug ord fit x word cp N rows ports cell state
    fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known
    reportRows vectors limit limitRoom bounds sourceRoom descRoom header (readings result) words

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryProfileReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator

/-- The actual output memory of any returning pin-and-geometry path contains
the declared packet words. The proof also covers words on which acceptance is
discovered only by observing a return. -/
theorem ProfilePaths.words_of_return {w k o time dest : ℕ} {body : Code} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin k → Bool) → Memory w → Prop}
    (paths : ProfilePaths body k pub mac bank mem ok time dest words resident)
    (run : Returns body pub mac bank mem) :
    ∀ i, readings run.val.2.2 (dest+i.val) = words i := by
  obtain ⟨p,h⟩ := paths.outputs (paths.passes.mp ⟨run⟩)
  obtain ⟨g,rfl⟩ := p.surjective run
  exact (h g).2.2.2

end PackedHistoryCircuit

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs VPVNP RoutingISA.Evaluator

variable {s : Shape} {n C d k w t cap q J P active reserve control : ℕ}
variable {X Y Z H R B E Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w)) (valid : Z ⊕ Bool)
variable (S : FrozenTape.Schema R B)
local notation3 (prettyPrint := false) "L₀" => FinalTies.tieSchema s.edges n w
local notation3 (prettyPrint := false) "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
variable (priv : Fin (C+1) → E) (reports : Fin (C+1) → List (List E))
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (original : Fin J → Fin s.sites) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 (prettyPrint := false) "y₀" => Retained.branch aug ord fit x word
local notation3 (prettyPrint := false) "z₀" => src.eval y₀
local notation3 (prettyPrint := false) "h₀" => keep.eval y₀
local notation3 (prettyPrint := false) "read₀" => Sum.elim z₀ h₀
local notation3 (prettyPrint := false) "c₀" => TerminalTable.cell F cp z₀
local notation3 (prettyPrint := false) "off₀" => TerminalTable.bitStart F z₀
local notation3 (prettyPrint := false) "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 (prettyPrint := false) "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 (prettyPrint := false) "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- Full positive preparations, including any fresh pin choices, expose the
cell assignments, routing arrays, declared control operands, every public
packet word and every opaque descriptor reference at their actual RAM
addresses. This applies before subsequent private cells are evaluated. -/
private theorem prepared_packet (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (constants : ∀ bit, src.eval y₀ (.inr bit) = bit)
    {body : Code} {guess time : ℕ} {ok : Prop} {resident : (Fin guess → Bool) → Memory W → Prop}
    (paths : ProfilePaths body guess pub mac bank mem ok time dest
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) resident)
    (run : Returns body pub mac bank mem) :
    let out := readings run.val.2.2
    Image F original livePorts z₀ dest out ∧
    (∀ i : Fin (C+(J+C)), out (dest+s.edges*3+RoutingOutputs.count s.edges C J P+i.val) =
      value (fun j => (privateViews F original).eval z₀ (i,j))) ∧
    (∀ i, out (controlsBase dest s.edges C J P+i.val) = (controls i).val) ∧
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      out ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) := by
  intro out
  have wordImage := paths.words_of_return run
  obtain ⟨routing,owners,ctl,bytes⟩ := Retained.packet_image_of_words F hk width original livePorts controls emit₀ src keep
    y₀ constants dest run.val.2.2 wordImage
  refine ⟨routing,owners,ctl,?_⟩
  exact published_words F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state fs hist physical
    resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
    bounds sourceRoom descRoom header bytes

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI

end
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
theorem solution : OAI.Computability.BorderVNP.CellPacketGeometry.History.Native.Terminal.TerminalPreparedClaim := @OAI.Computability.BorderVNP.CellPacketGeometry.History.Native.Terminal.prepared_packet
