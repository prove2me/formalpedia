-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Packing.DirectoryCircuit.checked_fields
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T18:23:48.092296+00:00
-- url     : https://prove2.me/submissions/5a8f4ef0-afd9-4dfd-a47c-bb7dd1cec8ed

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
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
-- OAI.Computability.BorderVNP.PackedScanSpec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

/-- The width of the current row is included in the run total. -/
theorem width_le_total (key width : ℕ → ℕ) (j : ℕ) : width j ≤ segmentTotal key width j := by
  cases j with
  | zero => rfl
  | succ j => exact Nat.le_add_right _ _

/-- On sorted keys the run total is the sum over all earlier rows with the current key,
including the current row. Sorting is required only on the prefix being inspected. -/
theorem total_eq_sum (key width : ℕ → ℕ) (j : ℕ)
    (sorted : ∀ i l, i ≤ l → l ≤ j → key i ≤ key l) :
    segmentTotal key width j = ∑ i ∈ Finset.range (j+1), if key i = key j then width i else 0 := by
  induction j with
  | zero => simp [segmentTotal]
  | succ j ih =>
    rw [segmentTotal, Finset.sum_range_succ, ite_eq_left rfl]
    by_cases he : key (j+1) = key j
    · rw [ite_eq_left he, he, ih (fun i l hil hlj => sorted i l hil (by omega)), Nat.add_comm]
    · rw [ite_eq_right he, Nat.add_zero, Finset.sum_eq_zero, Nat.zero_add]
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs := sorted i j hi' (Nat.le_succ _)
      have ht := sorted j (j+1) (Nat.le_succ _) le_rfl
      exact ite_eq_right (by omega)

/-- Exclusive offset of a row inside the sorted bucket with its key. -/
theorem total_sub_eq_sum (key width : ℕ → ℕ) (j : ℕ)
    (sorted : ∀ i l, i ≤ l → l ≤ j → key i ≤ key l) :
    segmentTotal key width j - width j = ∑ i ∈ Finset.range j, if key i = key j then width i else 0 := by
  rw [total_eq_sum key width j sorted, Finset.sum_range_succ, ite_eq_left rfl, Nat.add_sub_cancel]

end PackedScan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

/-- Reordering records cannot affect their per-address total. -/
theorem bucket_perm {N : ℕ} (key weight : Fin N → ℕ) (π : Equiv.Perm (Fin N)) (a : ℕ) :
    bucket (key ∘ π) (weight ∘ π) a = bucket key weight a :=
  Equiv.sum_comp π (fun u => if key u = a then weight u else 0)

/-- Sort-key order implies address order, since the low tag is a single bit. -/
theorem key_mono {N : ℕ} (key : Fin N → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i => 2*key i + (tag i).toNat) : Monotone key := by
  intro i j hij
  have h := sorted hij
  change 2*key i + (tag i).toNat ≤ 2*key j + (tag j).toNat at h
  cases hi : tag i <;> cases hj : tag j <;> simp [hi, hj] at h <;> omega

/-- Sorted nonnegative prefix sums cannot exceed the full bin. -/
theorem segment_le_bucket {N : ℕ} (key weight : ℕ → ℕ)
    (sorted : Monotone fun i : Fin N => key i.val) (j : Fin N) :
    PackedScan.segmentTotal key weight j.val ≤ bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => sorted
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)

/-- All same-key sources occur by the time the scan reaches a query. Later queries
have zero weight. Thus a single prefix scan supplies all repeated reads. -/
theorem segment_eq_bucket {N : ℕ} (key weight : ℕ → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i : Fin N => 2*key i.val + (tag i).toNat)
    (query_zero : ∀ i, tag i = true → weight i.val = 0)
    (j : Fin N) (hj : tag j = true) :
    PackedScan.segmentTotal key weight j.val = bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  have hs := key_mono (fun i : Fin N => key i.val) tag sorted
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => hs
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro i hi hbefore
  by_cases he : key i = key j.val
  · rw [ite_eq_left he]
    let l : Fin N := ⟨i, Finset.mem_range.mp hi⟩
    have hlj : j ≤ l := by
      change j.val ≤ i
      have := Finset.mem_range.not.mp hbefore
      omega
    have h := sorted hlj
    change 2 * key j.val + (tag j).toNat ≤ 2 * key i + (tag l).toNat at h
    rw [he, hj, Bool.toNat_true] at h
    apply query_zero l
    cases hc : tag l
    · simp [hc] at h
    · rfl
  · exact ite_eq_right he

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- The population counts all and only the widths of the bin's old cables. -/
theorem count_eq_sum (a : A) : count N bin a = ∑ e, if bin e = some a then N.width e else 0 := by
  unfold count BinBits
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun e => bin e = some a) _ (fun e => by simp) N.width]

attribute [local instance] cableOrder

variable [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedDescriptorRanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- Equivalent formula on the complete descriptor list, masking other bins. -/
theorem cableOffset_eq_sum (a : A) (e : N.Edge) :
    cableOffset N bin a e = ∑ c, if bin c = some a ∧ cableName N c < cableName N e
      then N.width c else 0 := by
  unfold cableOffset
  rw [← Finset.sum_subtype (p := fun c => bin c = some a) (Finset.univ.filter (fun c => bin c = some a)) (fun c => by simp)
    (fun c => if cableName N c < cableName N e then N.width c else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> grind

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals Epoch
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

/-- The bijective presentation uses the same slot convention as the padded presentation. -/
theorem slotEquiv_apply (number : N.Edge ≃ Fin M) (e : N.Edge) :
    slotEquiv N number e = slot N number.toEmbedding e := rfl

/-- The interval allocator reads exactly the assigned public name. -/
theorem cableName_slot (e : N.Edge) : cableName (layout N rows dummy) (slot N rows e) = (rows e).val :=
  congrArg Fin.val ((namePerm M).apply_symm_apply _)

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDenseNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening Shortening.SeedIntervals
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M)

/-- Comparing dense ranks is exactly comparing the stable sparse row IDs. -/
theorem denseRank_lt (e f : N.Edge) :
    denseRank N rows e < denseRank N rows f ↔ rows e < rows f := by
  let _ := LinearOrder.lift' rows rows.injective
  exact (Fintype.orderIsoFinOfCardEq N.Edge rfl).symm.lt_iff_lt

/-- The physical allocator compares cables in public sparse array order. -/
theorem denseName_lt (e f : N.Edge) :
    cableName (denseLayout N rows) (denseSlot N rows e) <
      cableName (denseLayout N rows) (denseSlot N rows f) ↔ rows e < rows f := by
  rw [denseSlot,slotEquiv_apply,slotEquiv_apply,cableName_slot,cableName_slot]
  exact denseRank_lt N rows e f

/-- The ordinal at the first bit of a live cable is the sum of preceding equal-bin
widths in the sparse array. Empty reserved rows contribute zero. -/
theorem denseOffset {A : Type} (bin : N.Edge → Option A) (a : A) (e : N.Edge) :
    cableOffset (denseLayout N rows) (bin ∘ (denseSlot N rows).symm) a (denseSlot N rows e) =
      ∑ f, if bin f = some a ∧ rows f < rows e then N.width f else 0 := by
  classical
  rw [cableOffset_eq_sum, ← (denseSlot N rows).sum_comp]
  apply Finset.sum_congr rfl
  intro f _
  change (if bin ((denseSlot N rows).symm (denseSlot N rows f)) = some a ∧
      cableName (denseLayout N rows) (denseSlot N rows f) <
        cableName (denseLayout N rows) (denseSlot N rows e)
    then (denseLayout N rows).width (denseSlot N rows f) else 0) = _
  rw [Equiv.symm_apply_apply]
  by_cases h : bin f = some a ∧ rows f < rows e
  · have hh := And.intro h.1 ((denseName_lt N rows f e).mpr h.2)
    rw [ite_eq_left h, ite_eq_left hh]
    exact width_slot N _ _ f
  · have hh : ¬(bin f = some a ∧ cableName (denseLayout N rows) (denseSlot N rows f) <
        cableName (denseLayout N rows) (denseSlot N rows e)) :=
      fun t => h ⟨t.1,(denseName_lt N rows f e).mp t.2⟩
    rw [ite_eq_right h,ite_eq_right hh]

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedDescriptor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical BigOperators

namespace CutDescriptor

end CutDescriptor

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ)

/-- The stored intersection width is the actual width of the named new cable. -/
theorem descriptor_width {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    (layout N bin perm m).width (e.val,b) = (descriptor N bin perm m binName e b).span := by
  let E := (N.bandOrder (label N bin perm m) e.val b).toEquiv.trans
    (offsetOrder N bin perm m binName e b).symm.toEquiv
  simpa only [Fintype.card_fin] using Fintype.card_congr E

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedDescriptorFrozen
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

private theorem frozen_tail (e : N.Edge) (he : bin e = none) :
    (layout N bin perm m).width (e,none) = N.width e := by
  let E := (N.bandOrder (label N bin perm m) e none).toEquiv.trans (frozenOrder N bin perm m e he).symm.toEquiv
  simpa only [Fintype.card_fin] using Fintype.card_congr E

/-- Frozen width records agree with every actual reserved row, including empty direction rows. -/
theorem frozen_width (unusedBin : ℕ) (e : N.Edge) (he : bin e = none) (b : Band D) :
    (layout N bin perm m).width (e,b) = (frozenDescriptor N unusedBin e b).span := by
  cases b with
  | none => simpa [frozenDescriptor, CutDescriptor.span, overlapWidth, cutOffset] using frozen_tail N bin perm m e he
  | some z =>
    simp only [frozenDescriptor, Option.isNone_some, Bool.false_eq_true, ite_false, CutDescriptor.span,
      overlapWidth, cutOffset, Nat.min_zero, Nat.sub_self]
    by_contra hn
    let k : Fin ((layout N bin perm m).width (e,some z)) := ⟨0,Nat.pos_of_ne_zero hn⟩
    let u := N.bandOrder (label N bin perm m) e (some z) k
    cases (frozen_label N bin perm m e he u.val).symm.trans u.property

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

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

omit [NeZero D] [Fintype A] in
/-- Arithmetic address of a seed's site in the fixed paid bank. -/
theorem siteRow_seed (a : A) (v : TemplateSite e) :
    (siteRows e p oldSite seed (.inr ⟨a,v⟩)).val =
      nSites + ((Fintype.equivFin (TemplateSite e) v).val + Fintype.card (TemplateSite e)*(seed a).val) := rfl

/-- Arithmetic address of a bank edge, after the two hook rectangles and retained-band rectangle. -/
theorem bankRow (a : A) (c : TemplateEdge e) :
    (edgeRows e p bin perm oldEdge seed (.inr (.inr ⟨a,c⟩))).val =
      (nEdges*(2*D+1)+nEdges*(2*D+1)) + (nEdges*(2*D+1) +
        ((Fintype.equivFin (TemplateEdge e) c).val + Fintype.card (TemplateEdge e)*(seed a).val)) := rfl

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- All bank endpoint and width columns come from the fixed template and actual public histogram. -/
theorem bank_fields (a : A) (u : TemplateEdge e) :
    let L := (output e p bin perm positive first q).layout
    let z : L.Edge := .inr (.inr ⟨a,u⟩)
    L.src z = .inr ⟨a,templateSrc e u⟩ ∧ L.dst z = .inr ⟨a,templateDst e u⟩ ∧
      L.width z = templateWidth e (blocks p.layout bin perm m a) (q a).val u := by
  rcases u with _ | ⟨u,v⟩ | ⟨u,z⟩ <;> exact ⟨rfl,rfl,rfl⟩

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BinPacking.CookLevin.OutputOrder
section

namespace OAI

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

open StatementCircuit

namespace Batch

variable {ι : Type*}

theorem cost_ofFn {n : Nat} (es : Fin n → Expr ι) :
    cost (List.ofFn es) = ∑ i, (es i).size := by
  simp [cost, List.map_ofFn, List.sum_ofFn]

end Batch

namespace Fragment

variable {inputs : Nat}

end Fragment

namespace Frame

variable {inputs width oldWidth newWidth : Nat}

theorem step_gate_count_sum (f : Frame inputs oldWidth)
    (es : Fin newWidth → Expr (Fin oldWidth)) :
    (f.step es).fragment.gates.length = f.fragment.gates.length + ∑ i, (es i).size := by
  rw [step_gate_count, Batch.cost_ofFn]

end Frame

end BinPackingGames.Foundations.Complexity.CookLevin.CircuitBatch

namespace BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

open Turing MachineComposition TransitionTemplate

section Statements

variable {K Λ σ : Type} [DecidableEq K]

end Statements

end BinPackingGames.Foundations.Complexity.CookLevin.PositionMachine

namespace BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

open StatementCircuit CircuitBatch PostfixModel

variable {ι : Type*}

end BinPackingGames.Foundations.Complexity.CookLevin.PostfixAlignment

namespace BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

open Turing StatementCircuit

variable {K : Type} (Γ : K → Type) (σ : Type)

variable {Γ σ} [∀ k, DecidableEq (Γ k)]

variable {Λ : Type} [DecidableEq K] [Fintype σ] [DecidableEq σ]
variable [∀ k, Fintype (Γ k)] [DecidableEq Λ]

variable [Fintype Λ]

end BinPackingGames.Foundations.Complexity.CookLevin.TransitionTemplate

namespace BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

open StatementCircuit

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

end BinPackingGames.Foundations.Complexity.CookLevin.OutputOrder

end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSortCompare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork

/-- Comparison costs a linear number of AND/OR/NOT expression nodes. -/
theorem leExpr_size {ι : Type*} {w : ℕ} (x y : Fin w → ι) :
    (leExpr x y).size = 15 * w + 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size,
      ih, Nat.mul_succ]
    omega

/-- Evaluating the comparison gives the exact numerical order of the bit records. -/
theorem leExpr_eval {ι : Type*} {w : ℕ} (x y : Fin w → ι) (z : ι → Bool) :
    (leExpr x y).eval z = decide (value (z ∘ x) ≤ value (z ∘ y)) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have hx := value_lt (fun i : Fin w => z (x i.succ))
    have hy := value_lt (fun i : Fin w => z (y i.succ))
    cases ax : z (x 0) <;> cases ay : z (y 0) <;>
      simp [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        ax, ay, ih, value, Function.comp_def] <;> omega

/-- The two alternative fields of a multiplexer are selected by the comparator's decision. -/
theorem mux_eval {ι : Type*} (flag yes no : Expr ι) (x : ι → Bool) :
    (mux flag yes no).eval x = if flag.eval x then yes.eval x else no.eval x := by
  cases h : flag.eval x <;>
    simp [mux, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval, h]

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*}

/-- The list test is true precisely when all its constituents are true. -/
theorem every_eval {k : ℕ} (f : Fin k → Expr σ) (z : σ → Bool) :
    (every f).eval z = true ↔ ∀ i, (f i).eval z = true := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.eval]
  | succ k ih =>
    rw [every, StatementCircuit.Expr.eval, Bool.and_eq_true, ih, Fin.forall_fin_succ]

/-- Each check contributes its own expression size and at most one conjunction. -/
theorem every_size {k : ℕ} (f : Fin k → Expr σ) (D : ℕ) (h : ∀ i, (f i).size ≤ D) :
    (every f).size ≤ (D+1)*k + 1 := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.size]
  | succ k ih =>
    have h' := ih (fun i => f i.succ) (fun i => h i.succ)
    have h₀ := h 0
    simp only [every, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*} [Fintype σ] {b w : ℕ}

private theorem step_size {τ ρ : Type*} [Fintype τ] [Fintype ρ]
    (f : Frame σ τ) (es : ρ → Expr τ) :
    (f.step es).size = f.size + ∑ j, (es j).size := by
  simp only [Frame.step, Frame.size, CircuitBatch.Frame.step_gate_count_sum,
    StatementCircuit.Expr.size_rename]
  congr 1
  exact (Fintype.equivFin ρ).symm.sum_comp (fun j => (es j).size)

private theorem flags_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) :
    (f.step (flags j hj)).size = f.size + 2 ^ b * (16 * w + 1) := by
  rw [step_size, Fintype.sum_sum_type]
  simp only [flags, StatementCircuit.Expr.size, leExpr_size, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

private theorem move_size (j : ℕ) (hj : j < b) (dir : ℕ → Bool) (i : Pins b w) :
    (move j hj dir i).size = 8 := by
  dsimp only [move]
  split <;> split <;> rfl

/-- Exact gate count of a layer in the AND/OR/NOT fragment. -/
theorem layer_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    (layer f j hj dir).size = f.size + 2 ^ b * (24 * w + 1) := by
  simp only [layer, step_size (f.step (flags j hj)), flags_size, move_size, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

private theorem layer_row (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b)
    (dir : ℕ → Bool) (x : σ → Bool) (i : Fin (2 ^ b)) :
    (fun k => (layer f j hj dir).eval x (i, k)) =
      let p := mate j hj i
      let own := fun k => f.eval x (i, k)
      let other := fun k => f.eval x (p, k)
      let up := if i.val < p.val then dir i.val else !(dir i.val)
      if up then (if value own ≤ value other then own else other)
      else (if value own ≤ value other then other else own) := by
  dsimp only
  funext k
  simp only [layer, Frame.step_eval, move, apply_ite]
  split <;> simp [mux_eval, StatementCircuit.Expr.eval, flags, leExpr_eval, Function.comp_def, ite_apply]

/-- Bitwise routing realizes the integer compare-exchange layer at each occupied
and padding slot. -/
theorem represents_layer {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ}
    (h : Represents f x a) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    Represents (layer f j hj dir) x (comparatorLayer j dir a) := by
  intro i
  rw [layer_row]
  dsimp only
  have hi' := h i
  have hp' := h (mate j hj i)
  simp only [hi', hp']
  cases hd : dir i.val <;> by_cases hi : i.val < (mate j hj i).val <;>
    by_cases hl : a i.val ≤ a (mate j hj i).val <;>
    simp only [mate] at hi hl hp' ⊢ <;>
    simp [hi, hl, hd, comparatorLayer, lower, upper, min_def, max_def, hi', hp']
  all_goals omega

private theorem strides_size (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (strides dir k hk f).size = f.size + k * (2 ^ b * (24 * w + 1)) := by
  induction k generalizing f with
  | zero => simp [strides]
  | succ k ih => rw [strides, ih, layer_size]; ring

private theorem represents_strides (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b)
    {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (strides dir k hk f) x (runStrides k dir a) := by
  induction k generalizing f a with
  | zero => exact h
  | succ k ih => exact ih _ (represents_layer h k (by omega) dir)

private theorem represents_phases (k : ℕ) (hk : k ≤ b) {f : Frame σ (Pins b w)}
    {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (phases k hk f) x (runPhases k a) := by
  induction k with
  | zero => exact h
  | succ k ih => exact represents_strides _ _ hk (ih (by omega))

/-- A sort uses at most a quadratic number of addressed layers. -/
theorem phases_size (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (phases k hk f).size ≤ f.size + k ^ 2 * (2 ^ b * (24 * w + 1)) := by
  induction k with
  | zero => simp [phases]
  | succ k ih =>
    rw [phases, strides_size]
    have hh := ih (by omega)
    calc
      _ ≤ (f.size + k ^ 2 * (2 ^ b * (24 * w + 1))) + (k + 1) * (2 ^ b * (24 * w + 1)) :=
        Nat.add_le_add_right hh _
      _ ≤ _ := by rw [Nat.add_assoc, ← Nat.add_mul]; gcongr; nlinarith

/-- The outputs of the Boolean DAG are the records of the ascending Batcher sort.
The earlier gates of an incoming frame remain shared by all outputs. -/
theorem phases_correct (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i, k))) =
      sort b true (fun i => value (fun k => f.eval x (i, k))) := by
  let a (j : ℕ) := if h : j < 2 ^ b then value (fun k => f.eval x (⟨j,h⟩, k)) else 0
  have ha : Represents f x a := fun i => by simp [a, i.isLt]
  have he := represents_phases b le_rfl ha
  have hs := block_runPhases b 0 a
  simp only [Nat.zero_mod, decide_true] at hs
  have hab : block b 0 a = fun i => value (fun k => f.eval x (i, k)) := by
    funext i
    simp [block, a, i.isLt]
  rw [hab] at hs
  funext i
  exact (he i).trans (by simpa [block, a, i.isLt] using congrFun hs i)

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open BorderVNP.ParseBatchSort

/-- The numeric sort key of concatenated fields has the high field in the high bits. -/
theorem value_prepend {a w : ℕ} (head : Fin a → Bool) (tail : Fin w → Bool) :
    value (prepend head tail) = value head * 2 ^ w + value tail := by
  induction a with
  | zero => simp [prepend, value]
  | succ a ih =>
    simp only [prepend, value, Fin.cons_zero, Fin.cons_succ]
    change (head 0).toNat * 2 ^ (w + a) + value (prepend (fun i => head i.succ) tail) = _
    rw [ih, pow_add]
    ring

/-- The numeric address/tag key is recovered by discarding exactly the low field. -/
theorem bits_key {a w : ℕ} (address : Fin a → Bool) (request : Bool) (tail : Fin w → Bool) :
    value (bits address request tail) / 2 ^ w = 2 * value address + request.toNat := by
  have hval : value (bits address request tail) =
      value tail + (2 * value address + request.toNat) * 2 ^ w := by
    rw [bits, value_prepend]
    simp only [value, Fin.cons_zero, Fin.cons_succ, pow_succ]
    ring
  rw [hval, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), zero_add]

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSortBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort

variable {σ : Type*} [Fintype σ] {b w : ℕ}

/-- The complete bit records are in ascending numeric order after all phases. -/
theorem phases_monotone (f : Frame σ (Pins b w)) (x : σ → Bool) :
    Monotone (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i,k))) := by
  rw [phases_correct]
  exact sort_monotone ..

/-- All sorted bit records form a permutation of the original records, including
the full payload fields, padding rows, and all multiplicities. -/
theorem phases_perm (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (List.ofFn (fun i : Fin (2 ^ b) => fun k => (phases b le_rfl f).eval x (i,k))).Perm
      (List.ofFn (fun i : Fin (2 ^ b) => fun k => f.eval x (i,k))) := by
  let raw := fun i : Fin (2 ^ b) => fun k => f.eval x (i,k)
  have h := sort_perm b true (fun i => value (raw i))
  change (List.ofFn (sort b true (fun i => value (fun k => f.eval x (i,k))))).Perm _ at h
  rw [← phases_correct] at h
  have hbits := h.map (Function.invFun (@value w))
  have hinv (v : Fin w → Bool) : Function.invFun value (value v) = v :=
    Function.leftInverse_invFun (value_injective w) v
  simpa only [List.map_ofFn, Function.comp_def, hinv, raw] using hbits

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierCountWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open ParseBatchSort VPVNP.VerifierNetwork

/-- Sorting the physical rows reindexes the complete binary words by a permutation. -/
theorem phases_order {σ : Type*} [Fintype σ] {b w : ℕ} (f : Frame σ (Pins b w))
    (x : σ → Bool) : ∃ π : Equiv.Perm (Fin (2^b)), ∀ i j,
      (phases b le_rfl f).eval x (i,j) = f.eval x (π i,j) := by
  let raw (i : Fin (2^b)) := value (fun j => f.eval x (i,j))
  let sorted (i : Fin (2^b)) := value (fun j => (phases b le_rfl f).eval x (i,j))
  let π := Tuple.sort raw
  have hp : (List.ofFn sorted).Perm (List.ofFn raw) := by
    simpa only [List.map_ofFn, Function.comp_def, sorted, raw] using (phases_perm f x).map value
  have hmono : Monotone (raw ∘ π) := Tuple.monotone_sort _
  have eq : sorted = raw ∘ π := List.ofFn_injective <|
    (hp.trans (π.ofFn_comp_perm raw).symm).eq_of_pairwise'
      (phases_monotone f x).sortedLE_ofFn.pairwise hmono.sortedLE_ofFn.pairwise
  exact ⟨π, fun i j => congrFun (value_injective w (congrFun eq i)) j⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWordArithmetic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {w : ℕ}

private theorem bitSum (z : σ → Bool) (a b c : Expr σ) :
    2 * ((nextCarry a b c).eval z).toNat + ((xorBit (xorBit a b) c).eval z).toNat =
      (a.eval z).toNat + (b.eval z).toNat + (c.eval z).toNat := by
  cases ha : a.eval z <;> cases hb : b.eval z <;> cases hc : c.eval z <;>
    simp [nextCarry, xorBit, StatementCircuit.Expr.eval, ha, hb, hc]

/-- Including the carry bit gives the exact sum of the two input values. -/
theorem sumWord_value_carry (z : σ → Bool) (cin : Bool) (a b : Fin w → Expr σ) :
    ((carryWord cin a b).eval z).toNat * 2^w + wordValue z (sumWord cin a b) =
      wordValue z a + wordValue z b + cin.toNat := by
  induction w with
  | zero => simp [carryWord, wordValue, value, StatementCircuit.Expr.eval]
  | succ w ih =>
    let atail := fun (i : Fin w) => a i.succ
    let btail := fun (i : Fin w) => b i.succ
    let c := carryWord cin atail btail
    have ht := ih atail btail
    change ((nextCarry (a 0) (b 0) c).eval z).toNat * 2^(w+1) +
      (((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat * 2^w +
        wordValue z (sumWord cin atail btail)) =
      ((a 0).eval z).toNat * 2^w + wordValue z atail +
        (((b 0).eval z).toNat * 2^w + wordValue z btail) + cin.toNat
    calc
      _ = (2 * ((nextCarry (a 0) (b 0) c).eval z).toNat +
        ((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat) * 2^w +
          wordValue z (sumWord cin atail btail) := by rw [pow_succ]; ring
      _ = ((a 0).eval z).toNat * 2^w + ((b 0).eval z).toNat * 2^w +
          ((c.eval z).toNat * 2^w + wordValue z (sumWord cin atail btail)) := by
        rw [bitSum]
        ring
      _ = _ := by dsimp only [c]; rw [ht]; ring

/-- The value of a sum when it fits in the record width. -/
theorem addWord_value (z : σ → Bool) (a b : Fin w → Expr σ)
    (h : wordValue z a + wordValue z b < 2^w) :
    wordValue z (addWord a b) = wordValue z a + wordValue z b := by
  have hsum := sumWord_value_carry z false a b
  cases hc : (carryWord false a b).eval z <;> simp [hc, addWord] at hsum ⊢ <;> omega

private theorem complement_value (z : σ → Bool) (a : Fin w → Expr σ) :
    wordValue z (fun i => StatementCircuit.Expr.not (a i)) + wordValue z a + 1 = 2^w := by
  induction w with
  | zero => simp [wordValue, value]
  | succ w ih =>
    have ht := ih (fun i => a i.succ)
    cases h : (a 0).eval z <;>
      simp only [wordValue, value, StatementCircuit.Expr.eval, h, Bool.not_true, Bool.not_false,
        Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, zero_add, pow_succ] at ht ⊢ <;> omega

/-- Exact value of subtraction for a non-underflowing pair of unsigned operands. -/
theorem subWord_value (z : σ → Bool) (a b : Fin w → Expr σ) (h : wordValue z b ≤ wordValue z a) :
    wordValue z (subWord a b) = wordValue z a - wordValue z b := by
  let neg := fun i => StatementCircuit.Expr.not (b i)
  have hc := complement_value z b
  have hs := sumWord_value_carry z true a neg
  have hl := value_lt (fun i => ((sumWord true a neg) i).eval z)
  change wordValue z (sumWord true a neg) < 2^w at hl
  change wordValue z neg + wordValue z b + 1 = 2^w at hc
  change wordValue z (sumWord true a neg) = _
  cases he : (carryWord true a neg).eval z <;> simp only [he, Bool.toNat_false, Bool.toNat_true,
    zero_mul, one_mul, zero_add] at hs <;> omega

/-- The carry grows linearly with the word width when each input bit has bounded cost. -/
theorem carryWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) :
    (carryWord cin a b).size ≤ 1 + (4*D+4)*w := by
  induction w with
  | zero => simp [carryWord, StatementCircuit.Expr.size]
  | succ w ih =>
    have ht := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
    have := ha 0
    have := hb 0
    simp only [carryWord, nextCarry, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

/-- Each output bit has linear expression cost in the width. -/
theorem sumWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (sumWord cin a b i).size ≤ (8*D+8)*w + 8*D + 14 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht := carryWord_size_le cin (fun i => a i.succ) (fun i => b i.succ) D
        (fun i => ha i.succ) (fun i => hb i.succ)
      have := ha 0
      have := hb 0
      simp only [sumWord, Fin.cons_zero, xorBit, StatementCircuit.Expr.size, Nat.mul_succ]
      nlinarith
    · have ht := ih (fun i => a i.succ) (fun i => b i.succ)
        (fun i => ha i.succ) (fun i => hb i.succ) j
      simp only [sumWord, Fin.cons_succ, Nat.mul_succ]
      omega

/-- Subtraction's complement costs one extra NOT per input-bit occurrence. -/
theorem subWord_size_le (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (subWord a b i).size ≤ (8*(D+1)+8)*w + 8*(D+1) + 14 :=
  sumWord_size_le true a (fun j => .not (b j)) (D+1) (fun j => (ha j).trans (Nat.le_succ _))
    (fun j => Nat.succ_le_succ (hb j)) i

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {k w : ℕ}

private theorem equalKey_eval {ι : Type*} (a b : Fin k → ι) (x : ι → Bool) :
    (equalKey a b).eval x = decide (value (x ∘ a) = value (x ∘ b)) := by
  simp only [equalKey, StatementCircuit.Expr.eval, leExpr_eval]
  by_cases h : value (x ∘ a) = value (x ∘ b)
  · simp [h]
  · simp [h]
    omega

private theorem row_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) (b : Fin w) :
    (rowExpr key width t b).size ≤ 60*k+16*w+33 := by
  cases t with
  | zero => simp [rowExpr, StatementCircuit.Expr.size]
  | succ t =>
    have h := sumWord_size_le false
      (fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w)))
      (fun i : Fin w => StatementCircuit.Expr.input (.inr (Fin.last t,i))) 1
      (fun _ => le_rfl) (fun _ => le_rfl) b
    simp only [rowExpr, mux, equalKey, StatementCircuit.Expr.size, leExpr_size, addWord]
    omega

variable [Fintype σ]

private theorem scan_old (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (i : Fin t) (b : Fin w) :
    (scan key width (t+1)).eval x (i.castSucc,b) = (scan key width t).eval x (i,b) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_castSucc,
    Frame.withInput_eval_inl, Frame.withInput_eval_inr]

private theorem scan_new (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (b : Fin w) :
    (scan key width (t+1)).eval x (Fin.last t,b) =
      (rowExpr key width t b).eval ((scan key width t).withInput.eval x) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_last,
    Frame.withInput_eval_inr, Frame.step_eval]
  congr 1
  funext p
  exact Frame.initial_eval id _ p

/-- A table of `rows` wire records needs only `rows*w*(60*k+16*w+33)` Boolean gates. -/
theorem scan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (scan key width rows).size ≤ rows * (w*(60*k+16*w+33)) := by
  induction rows with
  | zero => simp [scan]
  | succ t ih =>
    have h := Frame.step_size_le (Frame.initial (id : Previous σ t w → _))
      (rowExpr key width t) _ (row_size key width t)
    simp only [Frame.initial_size, zero_add, Fintype.card_fin] at h
    simpa only [scan, Frame.subst_size, Frame.withInput_size, advance, Frame.select_size,
      Nat.succ_mul] using Nat.add_le_add ih h

/-- When run totals fit in the output word, every row gives its exact inclusive run total.
No assumption on sorting is needed for this contiguous-run version. -/
theorem scan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (i : Fin rows) : value (fun b => (scan key width rows).eval x (i,b)) =
      segmentTotal (read x key) (read x width) i.val := by
  induction rows with
  | zero => exact i.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last, scan_new]
      cases t with
      | zero => simp [rowExpr, segmentTotal, StatementCircuit.Expr.eval, read, Function.comp_def]
      | succ t =>
        let f := scan key width (t+1)
        let z := f.withInput.eval x
        let flag : Expr (Previous σ (t+1) w) := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
        let cur := fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w))
        let prev := fun i : Fin w => (StatementCircuit.Expr.input (.inr (Fin.last t, i)) : Expr (Previous σ (t+1) w))
        have hf : flag.eval z = decide (read x key (t+1) = read x key t) := by
          simp [flag, z, equalKey_eval, read, Function.comp_def]
          rfl
        have hc : wordValue z cur = read x width (t+1) := by
          simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
        have hp : wordValue z prev = segmentTotal (read x key) (read x width) t := by
          simpa [wordValue, z, prev, StatementCircuit.Expr.eval, f] using
            ih (fun j hj => fits j (by omega)) (Fin.last t)
        change value (fun b => (mux flag (addWord cur prev b) (cur b)).eval z) = _
        by_cases he : read x key (t+1) = read x key t
        · simp only [mux_eval, hf, he, decide_true, ite_true, segmentTotal]
          have hfit := fits (t+1) (by omega)
          rw [segmentTotal, ite_eq_left he, ← hc, ← hp] at hfit
          exact (addWord_value z cur prev hfit).trans (congrArg₂ Nat.add hc hp)
        · simp only [mux_eval, hf, he, decide_false, Bool.false_eq_true, ite_false,
            segmentTotal, Nat.add_zero]
          exact hc
    · simpa only [scan_old, Fin.val_castSucc] using ih (fun j hj => fits j (by omega)) j

/-- For a sorted table the exclusive offset sums precisely the widths of earlier rows
in the same bucket. -/
theorem offsetScan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (sorted : ∀ i j, i ≤ j → j < rows → read x key i ≤ read x key j) (i : Fin rows) :
    value (fun b => (offsetScan key width rows).eval x (i,b)) =
      ∑ j ∈ Finset.range i.val, if read x key j = read x key i then read x width j else 0 := by
  let z := (scan key width rows).withInput.eval x
  let total := fun b : Fin w => (StatementCircuit.Expr.input (.inr (i,b)) : Expr (Previous σ rows w))
  let cur := fun b : Fin w => (StatementCircuit.Expr.input (.inl (width i b)) : Expr (Previous σ rows w))
  have ht : wordValue z total = segmentTotal (read x key) (read x width) i := by
    simpa [wordValue, z, total, StatementCircuit.Expr.eval] using scan_value key width rows x fits i
  have hc : wordValue z cur = read x width i := by
    simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
  have hle : wordValue z cur ≤ wordValue z total := by
    rw [hc, ht]
    exact width_le_total _ _ _
  simp only [offsetScan, Frame.step_eval, offsetBits]
  change wordValue z (subWord total cur) = _
  rw [subWord_value _ _ _ hle, hc, ht]
  exact total_sub_eq_sum _ _ _ (fun a b hab hbi => sorted a b hab (lt_of_le_of_lt hbi i.isLt))

end PackedScan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort

variable {α β : Type*} {k b w : ℕ}

/-- The high and low bit fields commute with evaluating or renaming every bit. -/
theorem prepend_map (f : α → β) (a : Fin k → α) (v : Fin w → α) :
    f ∘ prepend a v = prepend (f ∘ a) (f ∘ v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa [prepend, Function.comp_def] using congrFun (ih (fun i => a i.succ)) j

/-- Evaluating a physical record evaluates each field separately. -/
theorem record_map (f : α → β) (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) :
    f ∘ record a q o v = record (f ∘ a) (f q) (f ∘ o) (f ∘ v) := by
  simp only [record, bits, prepend_map, Fin.comp_cons]

/-- Every pin belongs to one of the original fields, including the tag. -/
theorem record_const (x : α) :
    record (fun _ : Fin k => x) x (fun _ : Fin b => x) (fun _ : Fin w => x) = fun _ => x :=
  (record_map (fun _ : Unit => x) (fun _ => ()) () (fun _ => ()) (fun _ => ())).symm

/-- The high field of a return record is its original ordinal. -/
theorem ordinal_of_return (o : Fin b → Bool) (v : Fin w → Bool) :
    value (prepend o v) / 2^w = value o := by
  rw [value_prepend, Nat.mul_comm (value o), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), Nat.add_zero]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {b k w : ℕ}

theorem expanded_eval (x : Raw b k w → Bool) (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) :
    (expanded b k w).eval x (i,j) = rawWord x i j := by
  have hid : (Frame.initial (id : Raw b k w → Raw b k w)).eval x = x :=
    funext fun i => Frame.initial_eval id x i
  simp only [expanded, Frame.step_eval, hid]
  exact congrFun (record_map (StatementCircuit.Expr.eval x) ..) j

private theorem prepare_size (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) : (prepare i j).size = 1 := by
  let he := record_map StatementCircuit.Expr.size
    (fun l : Fin k => (StatementCircuit.Expr.input (i,.inl l) : Expr (Raw b k w)))
    (StatementCircuit.Expr.input (i,.inr (.inl ())))
    (fun l : Fin b => StatementCircuit.Expr.const ((numberWords b).symm i l))
    (fun l : Fin w => StatementCircuit.Expr.input (i,.inr (.inr l)))
  exact congrFun (he.trans (record_const 1)) j

/-- Width of the expanded input is charged once per row. -/
theorem expanded_size (b k w : ℕ) : (expanded b k w).size ≤ 2^b*((w+b)+1+k) := by
  have h := Frame.step_size_le (Frame.initial (id : Raw b k w → Raw b k w))
    (fun ij : Expanded b k w => prepare ij.1 ij.2) 1 (fun ij => (prepare_size ij.1 ij.2).le)
  simpa [expanded, Pins] using h

theorem returnBlock_eval (s : Expanded b k w → Bool) (i : Fin (2^b)) (j : Fin (w+b)) :
    (returnBlock b k w).eval s (i,j) =
      prepend (fun d => s (i,ordinalPin k w d)) (fun d => (totals b k w).eval s (i,d)) j := by
  simp only [returnBlock, Frame.select_eval]
  rw [show (totals b k w).withInput.eval s (prepend (fun d => Sum.inl (i,ordinalPin k w d))
    (fun d => Sum.inr (i,d)) j) = _ from congrFun (prepend_map ((totals b k w).withInput.eval s) ..) j]
  simp [Function.comp_def]

/-- Gate count for both shared sorts, all additions, and both ordinal wiring layers. -/
theorem frame_size (b k w : ℕ) : (frame b k w).size ≤ 2^b *
    (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := PackedScan.scan_size (addressWires b k w) (weightWires b k w) (2^b)
  have h₄ := phases_size b le_rfl (returnRows b k w)
  change (totals b k w).size ≤ _ at h₃
  simp only [returnRows, Frame.subst_size, returnBlock, Frame.select_size, Frame.withInput_size] at h₄
  simp only [frame, Frame.select_size, returnRows, returnBlock]
  nlinarith only [h₁,h₂,h₃,h₄]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseRecords ParseBatchCounts ParseBatchSort ParseBatch

/-- Position `j` in little-endian order reads position `rev j` of a big-endian word. -/
theorem value_testBit {b : ℕ} (v : Fin b → Bool) (j : Fin b) :
    (value v).testBit j.val = v j.rev := by
  induction b with
  | zero => exact j.elim0
  | succ b ih =>
    have hv := value_lt (fun i : Fin b => v i.succ)
    simp only [value, Nat.mul_comm (v 0).toNat, Nat.testBit_two_pow_mul_add _ hv]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · cases hx : v 0 <;> simp [hx]
    · simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.rev_castSucc]
      exact ih _ i

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedWordCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Word

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

private theorem zero_value (w : ℕ) : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value, Bool.toNat_false, zero_mul, zero_add] using ih

private theorem eval_formula (w : ℕ) (op : Op) (x : Fin w ⊕ Fin w → Bool)
    (fits : op.apply (value (x ∘ Sum.inl)) (value (x ∘ Sum.inr)) < 2^w) :
    value (fun j => (formula w op j).eval x) =
      op.apply (value (x ∘ Sum.inl)) (value (x ∘ Sum.inr)) := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inl i)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inr i)
  cases op with
  | add => exact addWord_value x a b fits
  | sub =>
    by_cases h : value (x ∘ Sum.inr) ≤ value (x ∘ Sum.inl)
    · simp only [Op.apply, formula, mux_eval, leExpr_eval, h, decide_true, ite_true]
      exact subWord_value x a b h
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, zero_value, Op.apply, Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  | minimum =>
    by_cases h : value (x ∘ Sum.inl) ≤ value (x ∘ Sum.inr)
    · simp only [formula, mux_eval, leExpr_eval, h, decide_true, ite_true, StatementCircuit.Expr.eval,
        Op.apply, min_eq_left h]; rfl
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, Op.apply, min_eq_right (le_of_not_ge h)]; rfl
  | maximum =>
    by_cases h : value (x ∘ Sum.inl) ≤ value (x ∘ Sum.inr)
    · simp only [formula, mux_eval, leExpr_eval, h, decide_true, ite_true, StatementCircuit.Expr.eval,
        Op.apply, max_eq_right h]; rfl
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, Op.apply, max_eq_left (le_of_not_ge h)]; rfl

private theorem formula_size (w : ℕ) (op : Op) (j : Fin w) :
    (formula w op j).size ≤ 100 * (w + 1) := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inl i)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inr i)
  have ha (i : Fin w) : (a i).size ≤ 1 := le_rfl
  have hb (i : Fin w) : (b i).size ≤ 1 := le_rfl
  have hsum := sumWord_size_le false a b 1 ha hb j
  have hsub := subWord_size_le a b 1 ha hb j
  cases op <;> simp only [formula, addWord, mux, StatementCircuit.Expr.size, leExpr_size] <;>
    dsimp [a,b] at hsum hsub <;> omega

namespace WidthExpr

variable {I : Type*}

variable [Fintype I]

/-- The evaluator implements natural-number arithmetic on every well-sized record. -/
theorem frame_value (w : ℕ) (e : WidthExpr I) (x : I × Fin w → Bool)
    (h : e.Fits w (fun i => value (fun j => x (i,j)))) :
    value (fun j => (e.frame w).eval x j) = e.eval (fun i => value (fun j => x (i,j))) := by
  induction e with
  | field i => simp [frame, eval]
  | const n =>
    change n < 2^w at h
    simp only [frame, Frame.step_eval, StatementCircuit.Expr.eval, eval]
    exact (ParseBatchCounts.value_encode (w := w) ⟨n % 2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt h)
  | binary op a b ia ib =>
    obtain ⟨ha,hb,hop⟩ := h
    let z := (Crossing.parallelFrame (frame w a) (frame w b)).eval x
    have hleft : value (z ∘ Sum.inl) = a.eval (fun i => value (fun j => x (i,j))) := by
      simpa [z,Function.comp_def] using ia ha
    have hright : value (z ∘ Sum.inr) = b.eval (fun i => value (fun j => x (i,j))) := by
      simpa [z,Function.comp_def] using ib hb
    have hbound : op.apply (value (z ∘ Sum.inl)) (value (z ∘ Sum.inr)) < 2^w := by
      rwa [hleft,hright]
    simpa only [frame, Frame.step_eval, eval, ← hleft, ← hright] using eval_formula w op z hbound

/-- The size depends on the number of static arithmetic operations and word bits, regardless
of the widths that the public records represent. -/
theorem frame_size (w : ℕ) (e : WidthExpr I) :
    (e.frame w).size ≤ e.nodes * (100 * (w+1)^2) := by
  induction e with
  | field i => simp [frame]
  | const n =>
    have h := Frame.step_size_le (Frame.initial (id : I × Fin w → _))
      (fun j => StatementCircuit.Expr.const ((ParseBatchCounts.numberWords w).symm ⟨n%2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j))
      1 (fun _ => le_rfl)
    simp only [Frame.initial_size, Fintype.card_fin, zero_add, mul_one] at h
    exact h.trans (by simp [nodes]; nlinarith)
  | binary op a b ia ib =>
    have h := Frame.step_size_le (Crossing.parallelFrame (frame w a) (frame w b)) (formula w op)
      (100*(w+1)) (formula_size w op)
    simp only [Crossing.parallelFrame_size, Fintype.card_fin] at h
    change ((Crossing.parallelFrame (a.frame w) (b.frame w)).step (formula w op)).size ≤ _
    apply h.trans
    simp only [nodes, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add ia ib) (by nlinarith)

end WidthExpr
end Packing.Word

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCutCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open VPVNP.VerifierNetwork Word ParseBatchSort Shortening.SeedIntervals

private theorem exact_eval (d : CutDescriptor) (r : Result) :
    (expression r).eval (Input.read d) = r.read d := by cases r <;> rfl

private theorem safe {d : CutDescriptor} {w : ℕ} (hroom : d.start + d.width < 2^w)
    (hlo : d.lo < 2^w) (hhi : d.hi < 2^w) (r : Result) :
    (expression r).Fits w (Input.read d) := by
  cases r <;> simp only [expression, offset, WidthExpr.Fits, WidthExpr.eval, Op.apply, Input.read] <;> omega

private theorem nodes (r : Result) : (expression r).nodes ≤ 11 := by cases r <;> decide

/-- Actual batched descriptor circuit. Sorting and group prefix computation can be spliced
once as `source`, independently of the number of bands read. -/
theorem exists_local_cutFrame {σ Row : Type*} [Fintype σ] [Fintype Row] (w : ℕ)
    (source : Frame σ (Row × Input × Fin w)) :
    ∃ out : Frame σ (Row × Result × Fin w),
      out.size ≤ source.size + 1 + Fintype.card Row * (3300 * (w+1)^2) ∧
      ∀ (x : σ → Bool) (i : Row) (d : CutDescriptor),
        (∀ f, value (fun j => source.eval x (i,f,j)) = f.read d) →
        d.start + d.width < 2^w → d.lo < 2^w → d.hi < 2^w →
        ∀ r, value (fun j => out.eval x (i,r,j)) = r.read d := by
  classical
  let leaf (i : Row × Result) : Frame (Row × Input × Fin w) (Fin w) :=
    ((expression i.2).frame w).subst (Frame.initial (fun f => (i.1,f)))
  obtain ⟨joint, hj, he⟩ := Crossing.exists_parallelFrames leaf
  let names (z : Row × Result × Fin w) : Σ _ : Row × Result, Fin w := ⟨(z.1,z.2.1),z.2.2⟩
  refine ⟨(joint.select names).subst source, ?_, ?_⟩
  · have hl (i : Row × Result) : (leaf i).size ≤ 1100 * (w+1)^2 := by
      simp only [leaf, Frame.subst_size, Frame.initial_size, zero_add]
      exact ((expression i.2).frame_size w).trans (by
        have hn := Nat.mul_le_mul_right (100 * (w+1)^2) (nodes i.2)
        simpa only [← Nat.mul_assoc] using hn)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
    have hcard : Fintype.card Result = 3 := by decide
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcard, nsmul_eq_mul] at hsum
    rw [Frame.subst_size, Frame.select_size]
    calc
      _ ≤ source.size + (1 + (Fintype.card Row * 3) * (1100 * (w+1)^2)) :=
        Nat.add_le_add_left (hj.trans (Nat.add_le_add_left hsum 1)) _
      _ = _ := by ring
  · intro x i d hinput hroom hlo hhi r
    let z := fun p : Input × Fin w => source.eval x (i,p)
    have hzin : (fun f => value (fun j => z (f,j))) = Input.read d := funext hinput
    have hfit : (expression r).Fits w (fun f => value (fun j => z (f,j))) := by
      rw [hzin]
      exact safe hroom hlo hhi r
    calc
      _ = value (fun j => ((expression r).frame w).eval z j) := by
        apply congrArg value
        funext j
        simp only [Frame.subst_eval, Frame.select_eval, names, he, leaf]
        congr 1
        funext p
        simp [z]
      _ = (expression r).eval (fun f => value (fun j => z (f,j))) :=
        (expression r).frame_value w z hfit
      _ = r.read d := by rw [hzin, exact_eval]

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedProfileCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing.Profile Word VPVNP.VerifierNetwork ParseBatchSort

/-- A count tuple occurs among the joint profiles exactly when its entries sum to the matched
block count. One witness word orders all occurrences by their letter. -/
theorem profile_iff_total {A j : ℕ} (p : Fin A → ℕ) : p ∈ profiles A j ↔ ∑ a, p a = j := by
  constructor
  · rintro hp
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    simpa using (cableWidth u rfl (fun _ => 1)).symm
  · intro hj
    let e := letters p hj
    let word : Fin j → Fin A := fun i => (e.symm i).1
    refine Finset.mem_image.mpr ⟨word, Finset.mem_univ _, ?_⟩
    funext a
    change (Finset.univ.filter fun i => word i = a).card = p a
    rw [Finset.card_filter, ← e.sum_comp, Fintype.sum_sigma]
    simp [word]

/-- The width of the running total includes enough carry bits even for malformed profiles. -/
theorem profile_sum_fits {A w : ℕ} (p : Fin A → ℕ) (hp : ∀ a, p a < 2^w) :
    ∑ a, p a < 2^(w + Nat.clog 2 (A+1)) := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun a _ => (hp a).le)
  have hg := Nat.le_pow_clog (by decide : 1 < 2) (A+1)
  rw [pow_add]
  calc
    _ ≤ A * 2^w := by simpa using bound
    _ < (A+1) * 2^w := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right (2^w) hg

private theorem total_value {A : ℕ} (p : Option (Fin A) → ℕ) (xs : List (Fin A)) :
    (totalExpr xs).eval p = (xs.map (p ∘ some)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [totalExpr, WidthExpr.eval, Op.apply, ih]

private theorem total_fits {A W : ℕ} (p : Option (Fin A) → ℕ) (xs : List (Fin A))
    (h : (xs.map (p ∘ some)).sum < 2^W) : (totalExpr xs).Fits W p := by
  induction xs with
  | nil => simp [totalExpr,WidthExpr.Fits]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at h
    exact ⟨by change p (some a) < 2^W; omega, ih (by omega), by simpa [total_value, WidthExpr.eval, Op.apply] using h⟩

private theorem total_nodes {A : ℕ} (xs : List (Fin A)) :
    (totalExpr xs).nodes = 2*xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [totalExpr,WidthExpr.nodes,ih]; omega

private theorem extend_value {w : ℕ} (x : Fin w → Bool) (h : ℕ) :
    value (extend false x h) = value x := by
  induction h with
  | zero => rfl
  | succ h ih => simpa [extend, value] using ih

private theorem extend_map {α β : Type*} {w : ℕ} (f : α → β) (b : α) (x : Fin w → α) (h : ℕ) :
    f ∘ extend b x h = extend (f b) (f ∘ x) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    funext i
    refine Fin.cases rfl (fun j => congrFun ih j) i

private theorem widen_size {A w : ℕ} (h : ℕ) (i : Option (Fin A) × Fin (w+h)) : (widen h i).size = 1 := by
  have he := extend_map BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size
    (.const false : Expr (Option (Fin A) × Fin w)) (fun j => .input (i.1,j)) h
  change _ = 1
  rw [show (widen h i).size = extend 1 (fun _ : Fin w => 1) h i.2 from congrFun he i.2]
  have all (k : ℕ) : ∀ j, extend 1 (fun _ : Fin w => (1 : ℕ)) k j = 1 := by
    intro j
    induction k with
    | zero => rfl
    | succ k ih => exact Fin.cases rfl ih j
  exact all _ _

/-- A public guard on the counts and matched size. Every count field and the matched size use
`w` bits; internal addition uses extra carry bits. The predicate is computed for every
setting of the public bits. -/
theorem exists_profileGuard (A w : ℕ) :
    let W := w + Nat.clog 2 (A+1)
    ∃ f : Frame (Option (Fin A) × Fin w) Unit,
      f.size ≤ (A+1)*W + (2*A+1)*(100*(W+1)^2) + (30*W+3) ∧
      ∀ x, f.eval x () = true ↔
        (fun a : Fin A => value (fun j => x (some a,j))) ∈ profiles A (value (fun j => x (none,j))) := by
  classical
  let h := Nat.clog 2 (A+1)
  let W := w + h
  let big := (Frame.initial (id : Option (Fin A) × Fin w → _)).step (widen h)
  let tot := (totalExpr (List.finRange A)).frame W
  let target : Frame (Option (Fin A) × Fin W) (Fin W) := Frame.initial fun j => (none,j)
  let pair := (Crossing.parallelFrame tot target).subst big
  let test : Expr (Fin W ⊕ Fin W) := .and (leExpr Sum.inl Sum.inr) (leExpr Sum.inr Sum.inl)
  refine ⟨pair.step (fun _ => test), ?_, ?_⟩
  · have hbig : big.size ≤ (A+1)*W := by
      simpa [big,W] using Frame.step_size_le (Frame.initial (id : Option (Fin A) × Fin w → _))
        (widen h) 1 (fun i => (widen_size h i).le)
    have htot : tot.size ≤ (2*A+1)*(100*(W+1)^2) := by
      simpa [tot,total_nodes] using (totalExpr (List.finRange A)).frame_size W
    have ht := Frame.step_size_le pair (fun _ : Unit => test) (30*W+3) (fun _ => by
      dsimp [test,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size]
      rw [leExpr_size,leExpr_size]; omega)
    simp only [Fintype.card_unique, one_mul, pair, Frame.subst_size, Crossing.parallelFrame_size,
      target, Frame.initial_size, add_zero] at ht
    exact ht.trans (Nat.add_le_add_right (Nat.add_le_add hbig htot) _)
  · intro x
    let p := fun i : Option (Fin A) => value (fun j => x (i,j))
    have hwide (i : Option (Fin A)) : value (fun j => big.eval x (i,j)) = p i := by
      trans value (extend false (fun j => x (i,j)) h)
      · apply congrArg value; funext j
        simp only [big,Frame.step_eval,widen]
        exact congrFun (extend_map (fun e : Expr _ => e.eval ((Frame.initial id).eval x))
          (.const false) (fun k : Fin w => .input (i,k)) h) j |>.trans (by
            apply congrArg (fun z => extend false z h j)
            funext k
            simp [BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval])
      · exact extend_value _ _
    have fit := profile_sum_fits (fun a => p (some a)) (fun _ => value_lt _)
    have sumlist : ((List.finRange A).map (p ∘ some)).sum = ∑ i, p (some i) := by
      rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]; rfl
    have hd : (totalExpr (List.finRange A)).Fits W p := total_fits _ _ (sumlist ▸ fit)
    have hleft : value (pair.eval x ∘ Sum.inl) = ∑ a, p (some a) := by
      change value (fun j => pair.eval x (.inl j)) = _
      simp only [pair, Frame.subst_eval, Crossing.parallelFrame_eval_inl,tot]
      have hv : (fun i => value (fun j => big.eval x (i,j))) = p := funext hwide
      have hfit : (totalExpr (List.finRange A)).Fits W (fun i => value (fun j => big.eval x (i,j))) :=
        hv.symm ▸ hd
      rw [(totalExpr (List.finRange A)).frame_value W _ hfit, hv, total_value, sumlist]
    have hright : value (pair.eval x ∘ Sum.inr) = p none := by
      change value (fun j => pair.eval x (.inr j)) = _
      simpa only [pair, Frame.subst_eval, Crossing.parallelFrame_eval_inr, target, Frame.initial_eval]
        using hwide none
    rw [profile_iff_total]
    simp only [Frame.step_eval,test,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      leExpr_eval,hleft,hright,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun ⟨h₁,h₂⟩ => le_antisymm h₁ h₂, fun e => ⟨e.le,e.ge⟩⟩

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

private theorem restore {σ : Type*} [Fintype σ] (f : Frame σ (Pins b (w+b))) (x : σ → Bool)
    (π : Equiv.Perm (Fin (2^b))) (v : Fin (2^b) → Fin w → Bool)
    (hw : ∀ i j, f.eval x (i,j) = prepend ((numberWords b).symm (π i)) (v i) j)
    (i : Fin (2^b)) (d : Fin w) :
    (phases b le_rfl f).eval x (i,lowPin b d) = v (π.symm i) d := by
  obtain ⟨τ, ht⟩ := phases_order f x
  have get (l j) : (phases b le_rfl f).eval x (l,j) =
      prepend ((numberWords b).symm (π (τ l))) (v (τ l)) j := (ht l j).trans (hw _ _)
  have hmono : Monotone fun l => π (τ l) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^w) (phases_monotone f x hlm)
    simp only [get, ordinal_of_return, value_encode] at h
    exact h
  have hid := (hmono.strictMono_of_injective (π.injective.comp τ.injective)).eq_id
  have hτ : τ i = π.symm i := π.eq_symm_apply.mpr (congrFun hid i)
  simpa only [prepend_low, hτ] using get i (lowPin b d)

/-- Under a per-bin capacity bound, each query in the original row order receives the
sum of all source weights at its address. Addresses and values may depend on input bits. -/
theorem frame_value (x : Raw b k w → Bool)
    (zero : ∀ u, isQuery x u = true → weightValue x u = 0)
    (fits : ∀ a, bucket (keyValue x) (weightValue x) a < 2^w)
    (i : Fin (2^b)) (query : isQuery x i = true) :
    value (fun j => (frame b k w).eval x (i,j)) =
      bucket (keyValue x) (weightValue x) (keyValue x i) := by
  let first := phases b le_rfl (expanded b k w)
  let s := first.eval x
  obtain ⟨π, hπ⟩ := phases_order (expanded b k w) x
  have wire (l j) : s (l,j) = rawWord x (π l) j := (hπ l j).trans (expanded_eval x _ _)
  let ks := PackedScan.read s (addressWires b k w)
  let ws := PackedScan.read s (weightWires b k w)
  let flag := isQuery x ∘ π
  have key (l : Fin (2^b)) : ks l.val = keyValue x (π l) := by
    simp [ks, PackedScan.read, addressWires, Function.comp_def, wire, rawWord, keyValue]
  have weight (l : Fin (2^b)) : ws l.val = weightValue x (π l) := by
    simp [ws, PackedScan.read, weightWires, Function.comp_def, wire, rawWord, weightValue]
  have order : Monotone (fun l : Fin (2^b) => 2*ks l.val + (flag l).toNat) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^(w+b)) (phases_monotone (expanded b k w) x hlm)
    change value (fun j => s (l,j)) / 2^(w+b) ≤ value (fun j => s (m,j)) / 2^(w+b) at h
    simpa only [wire, rawWord, record, bits_key, key, keyValue, flag, Function.comp_apply] using h
  have bins (a : ℕ) : bucket (fun l : Fin (2^b) => ks l.val) (fun l => ws l.val) a =
      bucket (keyValue x) (weightValue x) a := by
    simpa only [Function.comp_def, key, weight] using bucket_perm (keyValue x) (weightValue x) π a
  have hf (j : ℕ) (hj : j < 2^b) : PackedScan.segmentTotal ks ws j < 2^w := by
    let l : Fin (2^b) := ⟨j,hj⟩
    have h := segment_le_bucket ks ws (key_mono _ flag order) l
    rw [bins] at h
    exact lt_of_le_of_lt h (fits _)
  let v := fun l : Fin (2^b) => fun d : Fin w => (totals b k w).eval s (l,d)
  have ret (l j) : (returnRows b k w).eval x (l,j) =
      prepend ((numberWords b).symm (π l)) (v l) j := by
    rw [returnRows, Frame.subst_eval, returnBlock_eval]
    change prepend (fun d => s (l,ordinalPin k w d)) (v l) j = _
    simp only [wire, rawWord, record_ordinal]
  have returned (j : Fin w) : (frame b k w).eval x (i,j) = v (π.symm i) j := by
    rw [frame, Frame.select_eval]
    exact restore _ x π v ret i j
  simp only [returned]
  change value (fun d => (PackedScan.scan _ _ _).eval s (π.symm i,d)) = _
  rw [PackedScan.scan_value _ _ _ s hf (π.symm i)]
  change PackedScan.segmentTotal ks ws (π.symm i).val = _
  have hq : flag (π.symm i) = true := by simpa [flag] using query
  have hz (l : Fin (2^b)) (hl : flag l = true) : ws l.val = 0 := (weight l).trans (zero _ hl)
  rw [segment_eq_bucket ks ws flag order hz _ hq, bins, key, π.apply_symm_apply]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramQueries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U Q P σ : Type*} {b k w : ℕ}

/-- Above zero rows the padded size is strictly less than twice the source plus query count. -/
theorem layout_size (U Q : Type*) [Fintype U] [Fintype Q] (h : 0 < Fintype.card U + Fintype.card Q) :
    2^(Nat.clog 2 (Fintype.card U + Fintype.card Q)) < 2*(Fintype.card U + Fintype.card Q) :=
  TeamSorting.padding_lt_twice h

private theorem zeroValue : ∀ w, value (fun _ : Fin w => false) = 0
  | 0 => rfl
  | w+1 => by simp [value, zeroValue w]

private theorem key_source (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (u : U) :
    keyValue (assignment e ks vs qs x) (e.symm (.inl u)) = wordValue x (ks u) := by
  simp [keyValue, assignment, encode, wordValue]

private theorem key_query (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (q : Q) :
    keyValue (assignment e ks vs qs x) (e.symm (.inr (.inl q))) = wordValue x (qs q) := by
  simp [keyValue, assignment, encode, wordValue]

private theorem value_source (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (u : U) :
    weightValue (assignment e ks vs qs x) (e.symm (.inl u)) = wordValue x (vs u) := by
  simp [weightValue, assignment, encode, wordValue]

private theorem value_other (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (o : Q ⊕ P) :
    weightValue (assignment e ks vs qs x) (e.symm (.inr o)) = 0 := by
  cases o <;> simp [weightValue, assignment, encode, StatementCircuit.Expr.eval, zeroValue]

variable [Fintype U] [Fintype Q] [Fintype P]

private theorem assignment_bucket (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (a : ℕ) :
    bucket (keyValue (assignment e ks vs qs x)) (weightValue (assignment e ks vs qs x)) a =
      ∑ u, if wordValue x (ks u) = a then wordValue x (vs u) else 0 := by
  classical
  unfold bucket
  rw [← e.symm.sum_comp (fun i => if keyValue (assignment e ks vs qs x) i = a then
    weightValue (assignment e ks vs qs x) i else 0), Fintype.sum_sum_type]
  simp [key_source, value_source, value_other]

variable [Fintype σ]

/-- Every request reads exactly the sum of source rows at its key. -/
theorem queries_value (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool)
    (fits : ∀ a, (∑ u, if wordValue x (ks u) = a then wordValue x (vs u) else 0) < 2^w) (q : Q) :
    value (fun j => (queries e ks vs qs).eval x (q,j)) =
      ∑ u, if wordValue x (ks u) = wordValue x (qs q) then wordValue x (vs u) else 0 := by
  let z := assignment e ks vs qs x
  have he : ((Frame.initial id).step (encode e ks vs qs)).eval x = z := by
    have hid : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval id x i
    funext p
    simp [z, assignment, hid]
  have hq : isQuery z (e.symm (.inr (.inl q))) = true := by simp [z, isQuery, assignment, encode, StatementCircuit.Expr.eval]
  have hz (l) (hl : isQuery z l = true) : weightValue z l = 0 := by
    obtain ⟨o,rfl⟩ := e.symm.surjective l
    rcases o with u | v
    · simp [z, isQuery, assignment, encode, StatementCircuit.Expr.eval] at hl
    · exact value_other _ _ _ _ _ v
  have hf a : bucket (keyValue z) (weightValue z) a < 2^w := (assignment_bucket _ _ _ _ _ _).trans_lt (fits a)
  simp only [queries, Frame.select_eval, Frame.subst_eval, he]
  rw [frame_value z hz hf _ hq, assignment_bucket, key_query]

omit [Fintype U] [Fintype P] in
/-- Charging at most D gates per raw address or payload bit preserves the near-linear gate count. -/
theorem queries_size (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (D : ℕ) (hD : 1 ≤ D)
    (hk : ∀ u j, (ks u j).size ≤ D) (hv : ∀ u j, (vs u j).size ≤ D)
    (hq : ∀ q j, (qs q j).size ≤ D) :
    (queries e ks vs qs).size ≤ 2^b * ((k+1+w)*D + ((w+b)+1+k) +
      b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have hb (p : Raw b k w) : (encode e ks vs qs p).size ≤ D := by
    rcases he : e p.1 with u | q | pad <;> rcases hp : p.2 with i | tag | j <;>
      simp [encode, he, hp, StatementCircuit.Expr.size, hD, hk, hv, hq]
  have hs := Frame.step_size_le (Frame.initial (id : σ → σ)) (encode e ks vs qs) D hb
  simp only [Raw, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Frame.initial_size, zero_add] at hs
  simp only [queries, Frame.select_size, Frame.subst_size]
  exact (Nat.add_le_add hs (frame_size b k w)).trans (by ring_nf; rfl)

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

end PackedHistogram

namespace PackedLookup

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork

variable {U Q P σ : Type*} [Fintype U] [Fintype Q] [Fintype P] [Fintype σ] {b k w : ℕ}

omit [Fintype Q] [Fintype P] [Fintype σ] in
private theorem singleton_sum (index : U ↪ Fin (2^k)) (table : U → Fin w → Expr σ)
    (x : σ → Bool) (u : U) :
    (∑ l, if (index l).val = (index u).val then wordValue x (table l) else 0) = wordValue x (table u) := by
  classical
  simp [Fin.val_inj, index.injective.eq_iff]

/-- A valid read returns the addressed table word exactly, independently of all other reads. -/
theorem lookup_value (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) :
    value (fun j => (lookup e index table requests).eval x (q,j)) = wordValue x (table u) := by
  have fits (a : ℕ) : (∑ l, if wordValue x (fixed (index l)) = a then wordValue x (table l) else 0) < 2^w := by
    simp only [fixed_value]
    by_cases h : ∃ v, (index v).val = a
    · obtain ⟨v,rfl⟩ := h
      rw [singleton_sum]
      exact value_lt _
    · have hn (v) : (index v).val ≠ a := fun he => h ⟨v,he⟩
      simp [hn]
  rw [lookup, queries_value _ _ _ _ _ fits]
  simp only [fixed_value, address]
  exact singleton_sum index table x u

/-- The complete Boolean payload is recovered bitwise, including leading zeroes. -/
theorem lookup_bits (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) (j : Fin w) :
    (lookup e index table requests).eval x (q,j) = (table u j).eval x :=
  congrFun (value_injective w (lookup_value e index table requests x q u address)) j

end PackedLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedStableOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

namespace Stable

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

private theorem source_word (x : Input b k w → Bool) (i : Fin (2^b)) :
    rawWord ((source b k w).eval x) i = code x i := by
  simp [rawWord, source, code, isQuery, tagPin, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

private theorem code_rank (x : Input b k w → Bool) (i : Fin (2^b)) :
    value (code x i) / 2^w = 2*key x i*2^b+i.val := by
  have h : value (code x i) = 2^w * (2*key x i*2^b+i.val) + weight x i := by
    simp only [code, record, bits, value_prepend, value, Fin.cons_zero, Fin.cons_succ,
      Bool.toNat_false, zero_mul, zero_add, value_encode, key, weight, pow_succ, pow_add]
    ring
  have hw : weight x i < 2^w := value_lt _
  rw [h, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hw, Nat.add_zero]

private theorem prefix_univ {n j : ℕ} (hj : j < n) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range j, f i) = ∑ i : Fin n, if i.val < j then f i.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0), ← Finset.sum_filter]
  have he : (Finset.range n).filter (· < j) = Finset.range j := by ext k; simp; omega
  rw [he]

/-- All earlier rows with the same input-dependent key contribute their width, with multiplicity.
Rows of width zero may occupy arbitrary holes in the public ordinal table. -/
theorem frame_value (x : Input b k w → Bool)
    (fits : ∀ a, bucket (key x) (weight x) a < 2^w) (i : Fin (2^b)) :
    value (fun j => (frame b k w).eval x (i,j)) =
      ∑ u : Fin (2^b), if key x u = key x i ∧ u < i then weight x u else 0 := by
  let s := (first b k w).eval x
  let y := (source b k w).eval x
  obtain ⟨π,hπ⟩ := phases_order (expanded b k w) y
  have wire (u j) : s (u,j) = code x (π u) j := by
    rw [show s (u,j) = (phases b le_rfl (expanded b k w)).eval y (u,j) from Frame.subst_eval _ _ _ _,
      hπ, expanded_eval, source_word]
  let ks := PackedScan.read s (addressWires b k w)
  let ws := PackedScan.read s (weightWires b k w)
  have hk (u : Fin (2^b)) : ks u.val = key x (π u) := by
    simp [ks, PackedScan.read, addressWires, Function.comp_def, wire, code, key]
  have hw (u : Fin (2^b)) : ws u.val = weight x (π u) := by
    simp [ws, PackedScan.read, weightWires, Function.comp_def, wire, code, weight]
  have rank : Monotone fun u => 2*key x (π u)*2^b+(π u).val := by
    intro u v huv
    have hn := Nat.div_le_div_right (c := 2^w) (phases_monotone (expanded b k w) y huv)
    simpa only [hπ, expanded_eval, y, source_word, code_rank] using hn
  have mono : Monotone (fun u : Fin (2^b) => ks u.val) := by
    intro u v huv
    change ks u.val ≤ ks v.val
    rw [hk,hk]
    have h := rank huv
    change 2*key x (π u)*2^b+(π u).val ≤ 2*key x (π v)*2^b+(π v).val at h
    by_contra! hn
    have h' := Nat.mul_le_mul_right (2^b) (show 2*key x (π v)+1 ≤ 2*key x (π u) by omega)
    rw [Nat.succ_mul] at h'
    have := (π v).isLt
    omega
  have stable (u v : Fin (2^b)) (he : key x (π u) = key x (π v)) : u < v ↔ π u < π v := by
    have weak (l r : Fin (2^b)) (hl : l ≤ r) (eq : key x (π l) = key x (π r)) : π l ≤ π r := by
      have h := rank hl
      change 2*key x (π l)*2^b+(π l).val ≤ 2*key x (π r)*2^b+(π r).val at h
      rw [eq, Nat.add_le_add_iff_left] at h
      exact h
    exact ⟨fun h => lt_of_le_of_ne (weak u v h.le he) (π.injective.ne h.ne),
      fun h => lt_of_not_ge (fun h' => h.not_ge (weak v u h' he.symm))⟩
  have hfit (l : ℕ) (hl : l < 2^b) : PackedScan.segmentTotal ks ws l < 2^w := by
    let u : Fin (2^b) := ⟨l,hl⟩
    have h := segment_le_bucket ks ws mono u
    have bins (a : ℕ) : bucket (fun v : Fin (2^b) => ks v.val) (fun v => ws v.val) a =
        bucket (key x) (weight x) a := by simpa only [hk,hw,Function.comp_def] using bucket_perm (key x) (weight x) π a
    exact h.trans_lt ((bins _).trans_lt (fits _))
  let vals := fun l : Fin (2^b) => fun d : Fin w => (totals b k w).eval s (l,d)
  have retBits (l j) : (ret b k w).eval x (l,j) = prepend ((numberWords b).symm (π l)) (vals l) j := by
    simp only [ret, Frame.subst_eval, Frame.select_eval]
    have h := congrFun (prepend_map ((totals b k w).withInput.eval s)
      (fun d : Fin b => Sum.inl (l,ordinalPin k w d)) (fun d : Fin w => Sum.inr (l,d))) j
    simpa only [Function.comp_def, Frame.withInput_eval_inl, Frame.withInput_eval_inr, wire, code, record_ordinal] using h
  have returned j : (frame b k w).eval x (i,j) = vals (π.symm i) j := by
    rw [frame, Frame.select_eval]
    exact restore _ x π vals retBits i j
  simp only [returned]
  have hsrt (u v : ℕ) (hu : u ≤ v) (hv : v < 2^b) : ks u ≤ ks v :=
    mono (show (⟨u,by omega⟩ : Fin (2^b)) ≤ ⟨v,hv⟩ from hu)
  let l := π.symm i
  change value (fun d => (PackedScan.offsetScan _ _ _).eval s (l,d)) = _
  rw [PackedScan.offsetScan_value _ _ _ s hfit hsrt l]
  change (∑ j ∈ Finset.range l.val, if ks j = ks l.val then ws j else 0) = _
  rw [prefix_univ l.isLt, ← Equiv.sum_comp π (fun u => if key x u = key x i ∧ u < i then weight x u else 0)]
  apply Finset.sum_congr rfl
  intro u _
  have hl : π l = i := π.apply_symm_apply _
  simp only [hk, hw, ← hl]
  by_cases eq : key x (π u) = key x (π l)
  · simp [eq, show (u.val < l.val) ↔ π u < π l from stable u l eq]
  · simp [eq]

end Stable
end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Crossing ParseBatchSort PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped BigOperators

variable {U σ : Type*} {A : Type} {k w : ℕ}

variable (p : Pins U σ k w)

private theorem zeroValue : ∀ v, value (fun _ : Fin v => false) = 0
  | 0 => rfl
  | v+1 => by simp [value, zeroValue v]

private theorem weight_value (x : σ → Bool) (u : U) :
    wordValue x (weight p u) = if x (p.active u) then value (x ∘ p.width u) else 0 := by
  cases h : x (p.active u) <;> simp [weight,wordValue,StatementCircuit.Expr.eval,h,
    Function.comp_def,zeroValue]

variable [Fintype U] [Fintype A] [Fintype σ]

/-- The sorting width is logarithmic in the number of real rows and legal bins.
Only the linear prefactor depends directly on that row count. -/
theorem frame_size (code : A ↪ Fin (2^k)) :
    let n := Fintype.card U + Fintype.card A
    (frame p code).size ≤ 2*(n+1)*laneCost (Nat.clog 2 n) k w := by
  intro n
  have pad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
    by_cases hn : n = 0
    · simp [hn]
    · have := layout_size U A (Nat.pos_of_ne_zero hn)
      change 2^(Nat.clog 2 n) < 2*n at this
      omega
  exact (queries_size (layout U A) (fun u j => .input (p.key u j)) (weight p)
    (fun a => fixed (code a)) 3 (by decide) (fun _ _ => by change 1 ≤ 3; decide)
    (fun _ _ => le_rfl) (fun _ _ => by change 1 ≤ 3; decide)).trans (Nat.mul_le_mul_right _ pad)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
    (slot : N.Edge ↪ U) (code : A ↪ Fin (2^k)) (x : σ → Bool)

omit [Fintype A] [Fintype σ] in
private theorem bucket_eq (h : Represents p N bin slot code x) (t : ℕ) :
    (∑ u, if wordValue x (fun j => .input (p.key u j)) = t then wordValue x (weight p u) else 0) =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) then N.width e else 0 := by
  classical
  let g (u : U) := if wordValue x (fun j => .input (p.key u j)) = t then wordValue x (weight p u) else 0
  change ∑ u, g u = _
  rw [← Finset.sum_subset (s₁ := Finset.univ.map slot) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := g) (by
      intro u _ hu
      have hr : u ∉ Set.range slot := by simpa using hu
      simp [g, weight_value, h.absent u hr])]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  cases hb : bin e with
  | none => simp [g,weight_value,h.active,hb]
  | some a =>
    have hk : wordValue x (fun j => .input (p.key (slot e) j)) = (code a).val := h.address e a hb
    simp [g,weight_value,h.active,hb,hk,h.width e a hb]

/-- Every output word equals the bin's integral population in the interval allocator.
The word-fit hypothesis only concerns legal bins. It permits unused numerical keys
and arbitrary stale data at every inactive slot. -/
theorem frame_count (h : Represents p N bin slot code x)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : A) :
    value (fun j => (frame p code).eval x (a,j)) = SeedIntervals.count N bin a := by
  classical
  let ks (u : U) (j : Fin k) : Expr σ := .input (p.key u j)
  have atCode (b : A) :
      (∑ u, if wordValue x (ks u) = (code b).val then wordValue x (weight p u) else 0) =
        SeedIntervals.count N bin b := by
    rw [SeedIntervals.count_eq_sum, bucket_eq p N bin slot code x h]
    apply Finset.sum_congr rfl
    intro e _
    cases he : bin e <;> simp [Fin.val_inj, code.injective.eq_iff]
  have hf (t : ℕ) : (∑ u, if wordValue x (ks u) = t then wordValue x (weight p u) else 0) < 2^w := by
    by_cases ht : ∃ b, (code b).val = t
    · obtain ⟨b,rfl⟩ := ht
      exact (atCode b).trans_lt (fits b)
    · rw [bucket_eq p N bin slot code x h]
      have hz (e : N.Edge) : (bin e).any (fun a => decide ((code a).val = t)) = false := by
        cases bin e with
        | none => rfl
        | some a => simp [show (code a).val ≠ t from fun eq => ht ⟨a,eq⟩]
      simp [hz]
  rw [frame, queries_value _ _ _ _ _ hf, fixed_value]
  exact atCode a

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedStableActiveOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Crossing PackedHistogram Packing.Names ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {m k w : ℕ} {σ : Type*} [Fintype σ] (p : Pins (Fin m) σ k w)

private theorem raw_eval (x : σ → Bool) (q : Stable.Input (Nat.clog 2 m) k w) :
    (rawFrame p).eval x q = (rawExpr p q).eval x := by
  have he : (Frame.initial (id : σ → σ)).eval x = x := funext (Frame.initial_eval id x)
  simp only [rawFrame, Frame.step_eval, he]

private theorem raw_key (x : σ → Bool) (i : Fin m) :
    Stable.key ((rawFrame p).eval x) (paddedSlot m i) = value (x ∘ p.key i) := by
  simp [Stable.key, raw_eval, rawExpr, paddedSlot, i.isLt, StatementCircuit.Expr.eval, Function.comp_def]

private theorem raw_weight (x : σ → Bool) (i : Fin m) :
    Stable.weight ((rawFrame p).eval x) (paddedSlot m i) =
      if x (p.active i) then value (x ∘ p.width i) else 0 := by
  simpa [Stable.weight, raw_eval, rawExpr, paddedSlot, i.isLt, wordValue] using weight_value p x i

private theorem padding_zero (x : σ → Bool) (u : Fin (2^Nat.clog 2 m)) (hu : ¬ u.val < m) :
    Stable.weight ((rawFrame p).eval x) u = 0 := by
  have zero : ∀ n, value (fun _ : Fin n => false) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa [value] using ih
  simp [Stable.weight, raw_eval, rawExpr, hu, StatementCircuit.Expr.eval, zero]

variable {A : Type} {D : ℕ} {P : Type*} {bits : P → ℕ}
variable (N : Network D P bits) (bin : N.Edge → Option A) (slot : N.Edge ↪ Fin m) (code : A ↪ Fin (2^k))

/-- The populated sparse input describes the same bin totals before and after power-of-two padding.
The predicate selects either all rows or the rows strictly before one cable. -/
private theorem selected_sum (x : σ → Bool) (h : Represents p N bin slot code x) (t : ℕ)
    (pick : Fin (2^Nat.clog 2 m) → Bool) :
    let y := (rawFrame p).eval x
    (∑ u, if Stable.key y u = t ∧ pick u = true then Stable.weight y u else 0) =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) && pick (paddedSlot m (slot e)) then N.width e else 0 := by
  intro y
  symm
  let r := slot.trans (paddedSlot m)
  apply Fintype.sum_of_injective r r.injective
  · intro u hu
    by_cases hr : u.val < m
    · let v : Fin m := ⟨u.val,hr⟩
      have he : paddedSlot m v = u := Fin.ext rfl
      have hv : v ∉ Set.range slot := fun ⟨e,hh⟩ => hu ⟨e, (congrArg (paddedSlot m) hh).trans he⟩
      rw [← he, raw_weight p x v, h.absent v hv]
      simp
    · rw [padding_zero p x u hr]
      simp
  · intro e
    change _ = if Stable.key y (paddedSlot m (slot e)) = t ∧ pick (paddedSlot m (slot e)) = true
      then Stable.weight y (paddedSlot m (slot e)) else 0
    rw [raw_key, raw_weight, h.active]
    cases hb : bin e with
    | none => simp
    | some a => simp [h.address e a hb, h.width e a hb]

/-- The active masked source gives exactly the dense allocator's offset. Unused rows and
frozen uncharged widths may contain arbitrary stale bits. Only legal bin totals must fit. -/
theorem offsets_dense (x : σ → Bool) (h : Represents p N bin slot code x)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (e : N.Edge) (a : A) (he : bin e = some a) :
    value (fun j => (offsets p).eval x (slot e,j)) =
      SeedIntervals.cableOffset (denseLayout N slot) (bin ∘ (denseSlot N slot).symm) a (denseSlot N slot e) := by
  let y := (rawFrame p).eval x
  have hb (t : ℕ) : bucket (Stable.key y) (Stable.weight y) t =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) then N.width e else 0 := by
    simpa only [y,bucket,and_true,Bool.and_true] using selected_sum p N bin slot code x h t (fun _ => true)
  have hf (t : ℕ) : bucket (Stable.key y) (Stable.weight y) t < 2^w := by
    rw [hb]
    by_cases ha : ∃ a, (code a).val = t
    · obtain ⟨v,rfl⟩ := ha
      have hsame (g : N.Edge) : (bin g).any (fun a => decide ((code a).val = (code v).val)) = decide (bin g = some v) := by
        cases hh : bin g <;> simp [Fin.val_inj, code.injective.eq_iff]
      simpa only [SeedIntervals.count_eq_sum, hsame, decide_eq_true_eq] using fits v
    · have hn (g : N.Edge) : (bin g).any (fun a => decide ((code a).val = t)) = false := by
        cases bin g with
        | none => rfl
        | some a => simp [show (code a).val ≠ t from fun hv => ha ⟨a,hv⟩]
      simp [hn]
  simp only [offsets, Frame.select_eval, Frame.subst_eval]
  rw [Stable.frame_value y hf, denseOffset]
  have hkey : Stable.key y (paddedSlot m (slot e)) = (code a).val := (raw_key p x _).trans (h.address e a he)
  rw [hkey]
  have hh := selected_sum p N bin slot code x h (code a).val (fun u => decide (u < paddedSlot m (slot e)))
  simp only [decide_eq_true_eq] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro g _
  cases hg : bin g <;> simp [Fin.val_inj, code.injective.eq_iff, paddedSlot]

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m) {A : Type}

/-- The actual Boolean check returns one validity bit per seed. A source frame can
supply the matched sizes from the sorting/pool pass and the guessed count words jointly.
Every bit setting, including a malformed word tuple, has the displayed acceptance semantics. -/
theorem exists_checks [Fintype A] {σ : Type*} [Fintype σ] (w : ℕ)
    (source : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ A, f.size ≤ source.size + 1 + Fintype.card A * guardBudget e.count w ∧
      ∀ x, (∀ a, f.eval x a = true) ↔ Accepted e
        (fun a => value (fun j => source.eval x (a,none,j)))
        (fun a t j => source.eval x (a,some t,j)) := by
  classical
  obtain ⟨g,hg,hvalue⟩ := exists_profileGuard e.count w
  let one (a : A) := g.subst (Frame.initial (fun i : Option (Fin e.count) × Fin w => (a,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames one
  let pick (a : A) : Σ _ : A, Unit := ⟨a,()⟩
  refine ⟨(joint.select pick).subst source, ?_, fun x => ?_⟩
  · have hlocal (a : A) : (one a).size ≤ guardBudget e.count w := by simpa [one,guardBudget] using hg
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · apply forall_congr'
    intro a
    let z := fun i : Option (Fin e.count) × Fin w => source.eval x (a,i)
    have ha : ((joint.select pick).subst source).eval x a = g.eval z () := by
      simp [pick,he,one,z]
      congr 1
      funext i
      simp
    rw [ha]
    exact hvalue z

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.StackFrameCodec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open ParseBatchSort ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

private theorem present_eval {w : ℕ} (j : Fin w) (x : Fin w → Bool) :
    (present j).eval x = decide (j.val < (value x).bits.length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [present, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    decide_eq_true_eq, Nat.size_eq_bits_len, Nat.lt_size]
  constructor
  · rintro ⟨k,hk⟩
    by_cases hj : j ≤ k
    · have hx : (value x).testBit k.val = true := by
        simpa [hj, Expr.eval, ParseBatchVerifier.value_testBit] using hk
      have hle : 2^k.val ≤ value x := by
        by_contra! h
        simp [Nat.testBit_eq_false_of_lt h] at hx
      exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj).trans hle
    · simp [hj, Expr.eval] at hk
  · intro hj
    have hn : value x ≠ 0 := Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hj)
    let k : Fin w := ⟨(value x).log2, (Nat.log2_lt hn).mpr (value_lt _)⟩
    have hk : j ≤ k := (Nat.le_log2 hn).mpr hj
    refine ⟨k,?_⟩
    simpa [hk, Expr.eval, ← ParseBatchVerifier.value_testBit, k] using Nat.testBit_log2 hn

private theorem present_size {w : ℕ} (j : Fin w) : (present j).size ≤ 2*w+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Nat.mul_comm]
  · intro e he
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
    split <;> rfl

private theorem natSlot_eval {w : ℕ} (x : Fin w → Bool) (i : Slots w) :
    (natSlot i).eval x = padded w (value x).bits i := by
  obtain ⟨j,b⟩ := i
  by_cases hj : j.val < (value x).bits.length
  · have hb : (value x).bits[j.val] = x j.rev :=
      (List.getI_eq_getElem _ hj).symm.trans <|
        (Nat.testBit_eq_inth _ _).symm.trans (ParseBatchVerifier.value_testBit x j)
    cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded, hb]
  · cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded]

/-- Every stack slot carries the exact symbol or absence flag of `Nat.bits`. -/
theorem natEncodeFrame_correct {w : ℕ} (x : Fin w → Bool) :
    (natEncodeFrame w).eval x = padded w (value x).bits := by
  funext i
  rw [natEncodeFrame, Frame.step_eval]
  have hi : (Frame.initial id).eval x = x := funext fun _ => by simp
  rw [hi]
  exact natSlot_eval x i

/-- The serializer uses quadratically many Boolean gates in the word width. -/
theorem natEncodeFrame_size (w : ℕ) :
    (natEncodeFrame w).size ≤ 12*w*(w+1) := by
  have hs (i : Slots w) : (natSlot i).size ≤ 2*w+4 := by
    obtain ⟨j,b⟩ := i
    have hp := present_size j
    cases b with
    | none => simp only [natSlot, Expr.size]; omega
    | some b => cases b <;> simp only [natSlot, Expr.size] <;> omega
  apply (Frame.step_size_le (Frame.initial id) _ _ hs).trans
  simp [Slots]
  nlinarith

/-- Deserialization recovers the canonical fixed-width representative. -/
theorem natDecodeFrame_correct {w : ℕ} (a : Fin (2^w)) :
    (natDecodeFrame w).eval (padded w a.val.bits) = (numberWords w).symm a := by
  funext j
  have h := ParseBatchVerifier.value_testBit ((numberWords w).symm a) j.rev
  rw [Fin.rev_rev, value_encode, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD] at h
  rw [← h, natDecodeFrame, Frame.initial_eval]
  change decide (a.val.bits[j.rev.val]? = some true) = (a.val.bits[j.rev.val]?).getD false
  cases a.val.bits[j.rev.val]? with
  | none => rfl
  | some b => cases b <;> rfl

/-- The deserializer selects existing wires and introduces zero gates. -/
theorem natDecodeFrame_size (w : ℕ) : (natDecodeFrame w).size = 0 := rfl

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open StackFrame ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open RationalHitting RationalHitting.StackLanguage

/-- A polynomial-size Boolean DAG computing Euclidean division by a fixed positive constant. -/
theorem fixed_division_frames (d : ℕ) (hd : 0 < d) :
    ∃ C e : ℕ, ∀ w, ∃ f : Frame (Fin w) (Fin w),
      f.size ≤ C*(w+1)^e ∧ ∀ x, value (f.eval x) = value x / d := by
  let m : {a : ℕ // 0 < a} := ⟨d,hd⟩
  have hpair : Poly (fun x : ℕ => (x,m)) := StackLanguage.Poly.id.pair (StackLanguage.Poly.const m)
  have h : Poly (fun x : ℕ => x / d) := Cover.Frame.quotient_poly.comp hpair
  obtain ⟨p⟩ := h
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let budget : TimeBound := 12*TimeBound.variable^2 +
    .const c * (TimeBound.variable + p.bound + 3)^2
  obtain ⟨C,e,_,_,hg⟩ := budget.growth
  refine ⟨C,e,fun w => ?_⟩
  let run := programFrame p.program p.input p.output w (p.bound.eval (w+1))
  let result := (natDecodeFrame w).subst (run.subst (natEncodeFrame w))
  refine ⟨result,?_,fun x => ?_⟩
  · have hcodec : (natEncodeFrame w).size ≤ 12*(w+1)^2 := (natEncodeFrame_size w).trans (by nlinarith)
    have hcost := hc w (p.bound.eval (w+1))
    simp only [result,Frame.subst_size,natDecodeFrame_size,add_zero]
    apply (Nat.add_le_add hcodec hcost).trans
    calc
      _ ≤ 12*(w+1)^2 + c*((w+1) + p.bound.eval (w+1) + 3)^2 := by gcongr; omega
      _ ≤ _ := by simpa [budget] using hg (w+1) (by omega)
  · have hl : (value x).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt x)
    obtain ⟨t,ht,he⟩ := p.correct (value x)
    have hlen : (code (value x)).length + 1 ≤ w+1 := Nat.add_le_add_right hl 1
    have hrun := programFrame_correct p.program p.input p.output he (W := w) hl
      (ht.trans (p.bound.monotone hlen))
    have hr : (run.subst (natEncodeFrame w)).eval x = padded w (value x / d).bits := by
      funext j
      rw [Frame.subst_eval, natEncodeFrame_correct]
      exact congrFun hrun j
    let q : Fin (2^w) := ⟨value x / d, (Nat.div_le_self _ _).trans_lt (value_lt x)⟩
    have heq : result.eval x = (numberWords w).symm q := by
      funext j
      rw [show result.eval x j = (natDecodeFrame w).eval ((run.subst (natEncodeFrame w)).eval x) j
        by simp only [result, Frame.subst_eval], hr]
      exact congrFun (natDecodeFrame_correct q) j
    rw [heq,value_encode]

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedPoolCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Word Shortening.SeedIntervals
open scoped Classical

private theorem minimum_lower {D : ℕ} [NeZero D] (x : Fin D → ℕ) (a : ℕ)
    (h : ∀ i, a ≤ x i) (is : List (Fin D)) : a ≤ (minimumExpr is).eval x := by
  induction is with
  | nil => exact h 0
  | cons i is ih => exact le_min (h i) ih

private theorem minimum_upper {D : ℕ} [NeZero D] (x : Fin D → ℕ) {i : Fin D}
    {is : List (Fin D)} (h : i ∈ is) : (minimumExpr is).eval x ≤ x i := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rcases List.mem_cons.mp h with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hi)

private theorem least_le {D : ℕ} [NeZero D] (x : Fin D → ℕ) (i : Fin D) :
    Epoch.leastCount x ≤ x i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i))

private theorem least_attained {D : ℕ} [NeZero D] (x : Fin D → ℕ) :
    ∃ i, x i = Epoch.leastCount x := by
  classical
  obtain ⟨i, _, h⟩ := Finset.mem_image.mp
    (Finset.min'_mem _ (Finset.univ_nonempty.image x))
  exact ⟨i,h⟩

private theorem minimum_eq {D : ℕ} [NeZero D] (x : Fin D → ℕ) :
    (minimumExpr (List.finRange D)).eval x = Epoch.leastCount x := by
  obtain ⟨i,hi⟩ := least_attained x
  exact le_antisymm (hi ▸ minimum_upper x (List.mem_finRange i))
    (minimum_lower x _ (least_le x) _)

private theorem least_div {D : ℕ} [NeZero D] (x : Fin D → ℕ) (k : ℕ) :
    Epoch.leastCount (fun i => x i / k) = Epoch.leastCount x / k := by
  obtain ⟨i,hi⟩ := least_attained x
  obtain ⟨j,hj⟩ := least_attained (fun i => x i / k)
  exact le_antisymm (by simpa only [hi] using least_le (fun i => x i / k) i)
    (by rw [← hj]; exact Nat.div_le_div_right (least_le x j))

private theorem minimum_fits {D : ℕ} [NeZero D] (w : ℕ) (x : Fin D → ℕ)
    (h : ∀ i, x i < 2^w) (is : List (Fin D)) : (minimumExpr is).Fits w x := by
  induction is with
  | nil => exact h 0
  | cons i is ih => exact ⟨h i, ih, (min_le_left _ _).trans_lt (h i)⟩

/-- Scaling reads one field and returns its full natural multiple. -/
theorem scale_eval {I : Type*} (x : I → ℕ) (i : I) (k : ℕ) :
    (scaleExpr i k).eval x = k*x i := by
  induction k with
  | zero => simp [scaleExpr,WidthExpr.eval]
  | succ k ih => simp [scaleExpr,WidthExpr.eval,Op.apply,ih,Nat.succ_mul]

/-- Every intermediate multiple fits whenever the field and final product fit. -/
theorem scale_fits {I : Type*} (w : ℕ) (x : I → ℕ) (i : I) (k : ℕ)
    (h : x i < 2^w) (hk : k*x i < 2^w) : (scaleExpr i k).Fits w x := by
  induction k with
  | zero => exact Nat.two_pow_pos _
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    exact ⟨ih (by omega), h, by simpa only [Op.apply, WidthExpr.eval, scale_eval] using hk⟩

/-- The first word is the actual profile multiplicity and the second is the width selected
in each direction. The polynomial depends only on the fixed crossing dimension and block
width. -/
theorem seed_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ w, ∃ f : Frame (Fin D × Fin w) (Fin w ⊕ Fin w),
      f.size ≤ C*(w+1)^e ∧ ∀ x : Fin D × Fin w → Bool,
        let cnt := fun i => value (fun j => x (i,j))
        let b := Epoch.leastCount (fun i => cnt i / D) / m
        value (f.eval x ∘ Sum.inl) = b ∧ value (f.eval x ∘ Sum.inr) = b*m := by
  obtain ⟨c,e,hd⟩ := fixed_division_frames (D*m) (Nat.mul_pos (NeZero.pos _) hm)
  let q := minimumExpr (List.finRange D)
  let s := scaleExpr () m
  let constant := (q.nodes + s.nodes) * 100 + c
  refine ⟨constant, max 2 e, fun w => ?_⟩
  obtain ⟨div, hc, hv⟩ := hd w
  let mult := (s.frame w).subst (Frame.initial (fun i : Unit × Fin w => i.2))
  let both := Crossing.parallelFrame (Frame.initial (id : Fin w → Fin w)) mult
  let result := both.subst (div.subst (q.frame w))
  refine ⟨result, ?_, fun x => ?_⟩
  · simp only [result, Frame.subst_size, both, Crossing.parallelFrame_size, mult,
      Frame.initial_size, zero_add]

    have h₂ : (w+1)^2 ≤ (w+1)^(max 2 e) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have he : (w+1)^e ≤ (w+1)^(max 2 e) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hq := (q.frame_size w).trans (Nat.mul_le_mul_left q.nodes (Nat.mul_le_mul_left 100 h₂))
    have hs := (s.frame_size w).trans (Nat.mul_le_mul_left s.nodes (Nat.mul_le_mul_left 100 h₂))
    have hdiv := hc.trans (Nat.mul_le_mul_left c he)
    dsimp [constant]
    nlinarith only [hq,hs,hdiv]
  · let cnt := fun i => value (fun j => x (i,j))
    let y := (div.subst (q.frame w)).eval x
    let b := Epoch.leastCount (fun i => cnt i / D) / m
    have hq : value ((q.frame w).eval x) = Epoch.leastCount cnt :=
      (q.frame_value w x (minimum_fits w cnt (fun i => value_lt _) _)).trans (minimum_eq cnt)
    have hy : value y = b := by
      have hfun : y = div.eval ((q.frame w).eval x) := funext fun j => Frame.subst_eval _ _ _ _
      rw [hfun,hv,hq]
      simp only [b,least_div,Nat.div_div_eq_div_mul]
    have hb : b*m < 2^w := (Nat.div_mul_le_self _ _).trans_lt
      ((least_le (fun i => cnt i / D) 0).trans_lt ((Nat.div_le_self _ _).trans_lt (value_lt _)))
    let z := fun i : Unit × Fin w => y i.2
    have hsz : s.Fits w (fun u => value (fun j => z (u,j))) :=
      scale_fits w _ () m (value_lt _) (by change m * value y < 2^w; rw [hy,Nat.mul_comm]; exact hb)
    have hleft : result.eval x ∘ Sum.inl = y := by
      funext j
      simp [result, both, y, Frame.subst_eval, Crossing.parallelFrame_eval_inl]
    have hright : result.eval x ∘ Sum.inr = (s.frame w).eval z := by
      funext j
      simp only [Function.comp_apply,result,Frame.subst_eval,both,Crossing.parallelFrame_eval_inr,
        mult]
      congr 1
      funext i
      simp [z,y]
    refine ⟨hleft ▸ hy, ?_⟩
    rw [hright, s.frame_value w z hsz, scale_eval]
    change m * value y = b*m
    rw [hy,Nat.mul_comm]

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedPoolWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Shortening.SeedIntervals
open scoped Classical

/-- Repeat a single Boolean fragment at a fixed array of input wire maps, sharing all
earlier gates and retaining each row of outputs. -/
theorem copies {I O σ A : Type*} [Fintype I] [Fintype O] [Fintype σ] [Fintype A]
    (f : Frame I O) (pins : A → I → σ) :
    ∃ joint : Frame σ (A × O), joint.size ≤ 1 + Fintype.card A * f.size ∧
      ∀ x a j, joint.eval x (a,j) = f.eval (x ∘ pins a) j := by
  let row (a : A) := f.subst (Frame.initial (pins a))
  obtain ⟨g,hg,he⟩ := Crossing.exists_parallelFrames row
  refine ⟨g.select (fun p => ⟨p.1,p.2⟩),?_,?_⟩
  · simpa [row] using hg
  · intro x a j
    rw [Frame.select_eval,he,Frame.subst_eval]
    congr 1
    funext i
    simp [Function.comp_apply]

/-- All bin records are computed by one DAG of linear size in the number of bins and
polynomial size in the binary word width. Every output denotes the actual geometric quantity. -/
theorem directory_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ w {A : Type} [Fintype A] (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame (A × Fin w) (A × LocalWord D × Fin w),
        f.size ≤ 2 + Fintype.card A * (C*(w+1)^e) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
          (bin : N.Edge → Option A) (x : A × Fin w → Bool),
          (∀ a, value (fun j => x (a,j)) = count N bin a) →
          ∀ a f', value (fun j => f.eval x (a,f',j)) = localWord N bin perm m a f' := by
  obtain ⟨C,e, hs⟩ := seed_frames D m hm
  obtain ⟨C',e', hq⟩ := fixed_division_frames D (NeZero.pos _)
  refine ⟨C'+C,max e e',fun w A _ perm => ?_⟩
  obtain ⟨s,sc,se⟩ := hs w
  obtain ⟨d,dc,de⟩ := hq w
  obtain ⟨seeds,hsize,hseed⟩ := copies s (fun (a : A) (i : Fin D × Fin w) => (perm i.1 a,i.2))
  obtain ⟨pools,psize,hpool⟩ := copies d (fun (a : A) (j : Fin w) => (a,j))
  let raw := Crossing.parallelFrame (Frame.initial (id : A × Fin w → _))
    (Crossing.parallelFrame pools seeds)
  let pins : A × LocalWord D × Fin w → (A × Fin w) ⊕ ((A × Fin w) ⊕ (A × (Fin w ⊕ Fin w))) :=
    fun ⟨a,word,j⟩ => word.elim
      (fun k => ![Sum.inl (a,j), Sum.inr (.inl (a,j)),
        Sum.inr (.inr (a,.inl j)), Sum.inr (.inr (a,.inr j))] k)
      (fun i => Sum.inr (.inr ((perm i).symm a,.inr j)))
  refine ⟨raw.select pins,?_,?_⟩
  · have p : (w+1)^e ≤ (w+1)^(max e e') := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have p' : (w+1)^e' ≤ (w+1)^(max e e') := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h1 := sc.trans (Nat.mul_le_mul_left C p)
    have h2 := dc.trans (Nat.mul_le_mul_left C' p')
    simp only [Frame.select_size,raw,Crossing.parallelFrame_size,Frame.initial_size,zero_add]
    calc
      _ ≤ (1 + Fintype.card A * (C' * (w+1)^(max e e'))) +
        (1 + Fintype.card A * (C * (w+1)^(max e e'))) :=
        Nat.add_le_add (psize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _))
          (hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _))
      _ = _ := by ring
  · intro P bits N bin x hx a k
    have hbs (a : A) :
        value (fun j => seeds.eval x (a,.inl j)) = blocks N bin perm m a ∧
        value (fun j => seeds.eval x (a,.inr j)) = common N bin perm m a := by
      simp only [hseed, Function.comp_def]
      simpa only [Function.comp_def,hx,blocks,common] using
        se (fun p => x (perm p.1 a,p.2))
    have hp (a : A) : value (fun j => pools.eval x (a,j)) = count N bin a / D := by
      simp only [hpool, Function.comp_def]
      simpa only [Function.comp_apply, hx] using de (fun j => x (a,j))
    cases k with
    | inr i =>
      simpa [pins,raw,localWord,take] using (hbs ((perm i).symm a)).2
    | inl i =>
      fin_cases i
      · simpa [pins,raw,localWord] using hx a
      · simpa [pins,raw,localWord] using hp a
      · simpa [pins,raw,localWord] using (hbs a).1
      · simpa [pins,raw,localWord] using (hbs a).2

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticOldRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals CombiningStep StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {D m nEdges nSites nSeeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

omit [Field K] [Fintype A] in
/-- Both descriptor cases supply the exact width of the corresponding old band. -/
theorem emittedSpan_eq (c : p.layout.Edge) (b : Band D) :
    emittedSpan (m := m) p bin perm seed c b = (SeedIntervals.layout p.layout bin perm m).width (c,b) := by
  unfold emittedSpan
  split
  · rename_i h
    exact (frozen_width p.layout bin perm m 0 c h b).symm
  · rename_i a h
    exact (descriptor_width p.layout bin perm m (fun a => (seed a).val) (⟨c,h⟩ : {c // bin c = some a}) b).symm

variable {e p bin perm positive oldSite old seed dummy} {r : Row nEdges D} {flag : Flag → Bool}
variable {v : DirectoryWord → ℕ}

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening StaticRows CombiningStep SeedIntervals

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable (e : Crossing.PaidIdentity K D m) (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds : ℕ} (oldSite : p.layout.Site ↪ Fin nSites)
variable (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

/-- The arithmetic formulas agree with the fields of the actual branch for every cable. -/
theorem read_physical (a : A) (u : TemplateEdge e) (c : Column) :
    read e (fun s => (seed s).val) nSites nEdges a u
      (fun f => f.elim (blocks p.layout bin perm m a) (q a).val) c =
    physical e p bin perm positive first q oldSite oldEdge seed a u c := by
  have hf := bank_fields e p bin perm positive first q a u
  cases c with
  | row => exact (bankRow e p bin perm oldEdge seed a u).symm
  | source =>
    change _ = (siteRows e p oldSite seed _).val
    rw [hf.1]
    exact (siteRow_seed e p oldSite seed a _).symm
  | destination =>
    change _ = (siteRows e p oldSite seed _).val
    rw [hf.2.1]
    exact (siteRow_seed e p oldSite seed a _).symm
  | width => exact hf.2.2.symm

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBandCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open Word Shortening.SeedIntervals VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

private theorem endpoint_eval {D : ℕ} (x : LocalWord D → ℕ) (b : Band D) (r : Bool) :
    (endpointExpr D b r).eval x = bandEnd (x (.inl 0)) (x (.inl 1)) (fun i => x (.inr i)) b r := by
  rcases b with _ | ⟨i,t⟩
  · cases r <;> simp [endpointExpr,bandEnd,bandCuts,WidthExpr.eval,scale_eval]
  · cases t <;> cases r <;> simp [endpointExpr,bandEnd,bandCuts,WidthExpr.eval,Op.apply,scale_eval]

private theorem endpoint_fits {D w : ℕ} (x : LocalWord D → ℕ)
    (h : ∀ j, x j < 2^w) (hd : D * x (.inl 1) ≤ x (.inl 0))
    (ht : ∀ i, x (.inr i) ≤ x (.inl 1)) (b : Band D) (r : Bool) :
    (endpointExpr D b r).Fits w x := by
  let pool := x (.inl 1)
  have hscale (k : ℕ) (hk : k ≤ D) : (scaleExpr (.inl 1) k).Fits w x :=
    scale_fits w _ _ _ (h _) ((Nat.mul_le_mul_right pool hk).trans_lt (hd.trans_lt (h _)))
  rcases b with _ | ⟨i,t⟩
  · cases r
    · exact hscale D le_rfl
    · exact h _
  · have hadd : (.binary .add (scaleExpr (.inl 1) i.val) (.field (.inr i)) :
        WidthExpr (LocalWord D)).Fits w x := by
      refine ⟨hscale i.val i.isLt.le,h _,?_⟩
      simp only [Op.apply,WidthExpr.eval,scale_eval]
      calc
        i.val * pool + x (.inr i) ≤ i.val * pool + pool := Nat.add_le_add_left (ht i) _
        _ = (i.val+1) * pool := (Nat.succ_mul _ _).symm
        _ ≤ D * pool := Nat.mul_le_mul_right _ i.isLt
        _ < _ := hd.trans_lt (h _)
    cases t <;> cases r
    · exact hadd
    · exact hscale _ i.isLt
    · exact hscale _ i.isLt.le
    · exact hadd

/-- Emit both endpoints for every band of every bin. The gate cost scales linearly with
the number of bins; the geometric dimension occurs only in the fixed multiplier. -/
theorem endpoints_frame {A σ : Type*} [Fintype A] [Fintype σ] (D w : ℕ)
    (directory : Frame σ (A × LocalWord D × Fin w)) :
    ∃ f : Frame σ (A × Band D × Bool × Fin w),
      f.size ≤ directory.size + 1 + Fintype.card A * (endpointNodes D * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (a : A),
        let fields := fun i => value (fun j => directory.eval x (a,i,j))
        D * fields (.inl 1) ≤ fields (.inl 0) →
        (∀ d, fields (.inr d) ≤ fields (.inl 1)) →
        ∀ b r, value (fun j => f.eval x (a,b,r,j)) =
          bandEnd (fields (.inl 0)) (fields (.inl 1)) (fun i => fields (.inr i)) b r := by
  let row (i : A × (Band D × Bool)) :=
    ((endpointExpr D i.2.1 i.2.2).frame w).subst (Frame.initial (fun p => (i.1,p)))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames row
  let names (z : A × Band D × Bool × Fin w) : Σ _ : A × (Band D × Bool), Fin w :=
    ⟨(z.1,z.2.1,z.2.2.1),z.2.2.2⟩
  refine ⟨(joint.select names).subst directory, ?_, ?_⟩
  · have hsum : (∑ i, (row i).size) ≤ Fintype.card A * (endpointNodes D * (100*(w+1)^2)) := by
      simp only [row, Frame.subst_size, Frame.initial_size,zero_add]
      calc
        _ ≤ ∑ i : A × (Band D × Bool), (endpointExpr D i.2.1 i.2.2).nodes * (100*(w+1)^2) :=
          Finset.sum_le_sum (fun i _ => (endpointExpr D i.2.1 i.2.2).frame_size w)
        _ = _ := by
          rw [Fintype.sum_prod_type]
          simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,endpointNodes,mul_assoc,Nat.cast_id]
    rw [Frame.subst_size,Frame.select_size]
    omega
  · intro x a fields hd ht b r
    let z := fun i : LocalWord D × Fin w => directory.eval x (a,i)
    have hz : (fun j => (joint.select names).eval (directory.eval x) (a,b,r,j)) =
        ((endpointExpr D b r).frame w).eval z := by
      funext j
      simp only [Frame.select_eval, names,he,row,Frame.subst_eval]
      congr 1
      funext i
      simp [z]
    have hv : (fun j => ((joint.select names).subst directory).eval x (a,b,r,j)) =
        ((endpointExpr D b r).frame w).eval z := by
      simpa only [Frame.subst_eval] using hz
    rw [hv, (endpointExpr D b r).frame_value w z (endpoint_fits fields (fun i => value_lt _) hd ht b r),
      endpoint_eval]

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBandLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Shortening Shortening.SeedIntervals
open scoped Classical

/-- Read every field of a sparse table at the dynamic address of each query. Independent
fields share all gates of the source, including the computation of addresses and payloads. -/
theorem table_reads {A U F σ : Type*} [Fintype A] [Fintype U] [Fintype F] [Fintype σ]
    (k w : ℕ) (code : A ↪ Fin (2^k)) (field : A → F → Fin w → σ) (addr : U → Fin k → σ) :
    let n := Fintype.card A + Fintype.card U
    ∃ f : Frame σ (U × F × Fin w),
      f.size ≤ 1 + Fintype.card F * (2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w) ∧
      ∀ x u a, value (x ∘ addr u) = (code a).val →
        ∀ f' j, f.eval x (u,f',j) = x (field a f' j) := by
  intro n
  let row (v : F) := PackedLookup.lookup (PackedHistogram.layout A U) code
    (fun a j => .input (field a v j)) (fun u j => .input (addr u j))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames row
  refine ⟨joint.select (fun z => ⟨z.2.1,(z.1,z.2.2)⟩),?_,?_⟩
  · have hpad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
      by_cases hz : n = 0
      · simp [hz]
      · exact (PackedHistogram.layout_size A U (Nat.pos_of_ne_zero hz)).le.trans (by dsimp [n]; omega)
    have hr (v : F) : (row v).size ≤ 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w := by
      refine (PackedHistogram.queries_size _ _ _ _ 3 (by decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)).trans ?_
      exact Nat.mul_le_mul_right _ hpad
    rw [Frame.select_size]
    apply hj.trans (Nat.add_le_add_left _ 1)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun v _ => hr v)
  · intro x u a hu v j
    rw [Frame.select_eval,he]
    exact PackedLookup.lookup_bits (PackedHistogram.layout A U) code
      (fun a j => .input (field a v j)) (fun u j => .input (addr u j)) x u a hu j

/-- A single deterministic Boolean DAG returns the geometric allocator's cut endpoints
at the reserved slot of each charged cable. Both its bin and its pool widths are dynamic. -/
theorem scatter_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ (k w : ℕ) {A : Type} {U σ : Type*} [Fintype A] [Fintype U] [Fintype σ]
      (p : PublicPopulation.Pins U σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ (U × (Band D × Bool) × Fin w),
        f.size ≤ scatterCost (Fintype.card A) (Fintype.card U) D C e k w ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ U) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          ∀ c a, bin c = some a → ∀ b r, value (fun j => f.eval x (slot c,(b,r),j)) =
            bandEnd (count N bin a) (count N bin a / D) (take N bin perm m a) b r := by
  obtain ⟨C,e,ds⟩ := directory_frames D m hm
  refine ⟨C,e,fun k w A U σ _ _ _ p code perm => ?_⟩
  obtain ⟨dir,hd,ed⟩ := ds w perm
  let pop := PublicPopulation.frame p code
  let directory := dir.subst pop
  obtain ⟨ends,hs,es⟩ := endpoints_frame D w directory
  let retained := Crossing.parallelFrame (Frame.initial (id : σ → σ)) ends
  let pos := fun (a : A) (f : Band D × Bool) (j : Fin w) =>
    (Sum.inr (a,f.1,f.2,j) : σ ⊕ (A × Band D × Bool × Fin w))
  let addr := fun u j => (Sum.inl (p.key u j) : σ ⊕ (A × Band D × Bool × Fin w))
  obtain ⟨reads, hr, er⟩ := table_reads k w code pos addr
  refine ⟨reads.subst retained,?_,?_⟩
  · rw [Frame.subst_size]
    simp only [retained,Crossing.parallelFrame_size,Frame.initial_size,zero_add]
    have hp := PublicPopulation.frame_size p code
    simp only [directory,Frame.subst_size,pop] at hs
    dsimp only [scatterCost]
    dsimp only at hr hp
    rw [Nat.add_comm (Fintype.card U) (Fintype.card A)] at hp
    omega
  · intro P bits N bin slot x hx fit c a hc b r
    have ep := PublicPopulation.frame_count p N bin slot code x hx fit
    have hdir (a : A) (j : LocalWord D) :
        value (fun i => directory.eval x (a,j,i)) = localWord N bin perm m a j := by
      simp only [directory,Frame.subst_eval]
      exact ed N bin (pop.eval x) ep a j
    let fld := fun j : LocalWord D => value (fun i => directory.eval x (a,j,i))
    have hpool : D*fld (.inl 1) ≤ fld (.inl 0) := by
      simpa only [fld,hdir,localWord,Sum.elim_inl,Matrix.cons_val_zero,Matrix.cons_val_one,
        Nat.mul_comm D] using Nat.div_mul_le_self (count N bin a) D
    have htake : ∀ d : Fin D, fld (.inr d) ≤ fld (.inl 1) := by
      intro d
      simpa [fld,hdir,localWord] using take_le N bin perm m a d
    have haddr : value (retained.eval x ∘ addr (slot c)) = (code a).val := by
      have heq : retained.eval x ∘ addr (slot c) = x ∘ p.key (slot c) := by
        funext j
        simp [retained,addr,Function.comp_apply]
      rw [heq]
      exact hx.address c a hc
    have hre : (fun j => (reads.subst retained).eval x (slot c,(b,r),j)) =
        fun j => ends.eval x (a,b,r,j) := by
      funext j
      rw [Frame.subst_eval, er _ _ _ haddr]
      simp [retained,pos]
    rw [hre]
    simpa [hdir,localWord] using es x a hpool htake b r

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDescriptorInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (slot : N.Edge ↪ Fin M) {A : Type} (bin : N.Edge → Option A)

/-- No bin width changes when a physical layout is reordered. -/
theorem dense_count (a : A) :
    count (Names.denseLayout N slot) (denseBin N slot bin) a = count N bin a := by
  classical
  rw [count_eq_sum,count_eq_sum,← (Names.denseSlot N slot).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  change (if bin ((Names.denseSlot N slot).symm (Names.denseSlot N slot e)) = some a
      then (Names.denseLayout N slot).width (Names.denseSlot N slot e) else 0) = _
  rw [Equiv.symm_apply_apply]
  split_ifs
  · exact Names.width_slot N _ _ e
  · rfl

/-- Sparse occupied/charged input rows represent the reordered physical layout as well. -/
theorem dense_represents {σ : Type*} {k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (code : A ↪ Fin (2^k)) (x : σ → Bool) (h : PublicPopulation.Represents p N bin slot code x) :
    PublicPopulation.Represents p (Names.denseLayout N slot) (denseBin N slot bin)
      (denseRows N slot) code x where
  active e := h.active _
  absent u hu := h.absent u (fun ⟨e,he⟩ => hu ⟨Names.denseSlot N slot e,by
    simpa [denseRows] using he⟩)
  address e a he := h.address _ a he
  width e a he := (h.width _ a he).trans (by
    obtain ⟨f,rfl⟩ := (Names.denseSlot N slot).surjective e
    rw [Equiv.symm_apply_apply]
    exact (Names.width_slot N _ _ f).symm)

/-- An uncharged physical cable uses the intact tail descriptor. -/
theorem live_frozen [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ) (names : A → ℕ)
    (e : N.Edge) (h : bin e = none) (b : Band D) :
    liveDescriptor N slot bin perm m names e b =
      frozenDescriptor (Names.denseLayout N slot) 0 (Names.denseSlot N slot e) b := by
  unfold liveDescriptor
  split
  · rfl
  · rename_i a ha
    cases h.symm.trans ha

/-- A charged physical cable receives the descriptor of its actual labeled bin. -/
theorem live_charged [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ) (names : A → ℕ)
    (e : N.Edge) (a : A) (h : bin e = some a) (b : Band D) :
    liveDescriptor N slot bin perm m names e b =
      descriptor (Names.denseLayout N slot) (denseBin N slot bin) perm m names
        (⟨Names.denseSlot N slot e,by simpa only [denseBin,Function.comp_apply,Equiv.symm_apply_apply] using h⟩ :
          {c // denseBin N slot bin c = some a}) b := by
  unfold liveDescriptor
  split
  · rename_i ha
    cases ha.symm.trans h
  · rename_i a' ha
    obtain rfl := Option.some.inj (h.symm.trans ha)
    rfl

/-- The offset of a live cable plus its own width fits in its bin. -/
theorem offset_width_le (a : A) (e : N.Edge) (h : bin e = some a) :
    cableOffset N bin a e + N.width e ≤ count N bin a := by
  classical
  rw [cableOffset_eq_sum,count_eq_sum]
  have hsingle : N.width e = ∑ f : N.Edge, if f = e then N.width f else 0 := by simp
  conv_lhs => rhs; rw [hsingle]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  by_cases he : f = e
  · subst f
    simp [h]
  · by_cases hb : bin f = some a <;> by_cases ht : cableName N f < cableName N e <;> simp [he,hb,ht]

/-- No cut extends past the input bin, including when one of its direction pools is empty. -/
theorem bandEnd_le {D : ℕ} (n : ℕ) (take : Fin D → ℕ) (h : ∀ d, take d ≤ n/D)
    (b : Band D) (r : Bool) : PoolCircuit.bandEnd n (n/D) take b r ≤ n := by
  have hD : D*(n/D) ≤ n := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n D
  have hx (k : ℕ) (hk : k ≤ D) : k*(n/D) ≤ n := (Nat.mul_le_mul_right _ hk).trans hD
  have hs (d : Fin D) : d.val*(n/D)+take d ≤ n :=
    (Nat.add_le_add_left (h d) _).trans ((Nat.succ_mul d.val (n/D)) ▸ hx _ d.isLt)
  rcases b with _ | ⟨d,t⟩
  · cases r
    · exact hD
    · exact le_rfl
  · cases t <;> cases r
    · exact hs d
    · exact hx _ d.isLt
    · exact hx _ d.isLt.le
    · exact hs d

/-- Every live row fits the word width whenever bin totals and individual cable widths fit. -/
theorem live_fits [NeZero D] (perm : Fin D → Equiv.Perm A) (m w : ℕ) (names : A → ℕ)
    (fit : ∀ a, count N bin a < 2^w) (e : N.Edge) (he : N.width e < 2^w) (b : Band D) :
    let d := liveDescriptor N slot bin perm m names e b
    d.start + d.width < 2^w ∧ d.lo < 2^w ∧ d.hi < 2^w := by
  let L := Names.denseLayout N slot
  let c := Names.denseSlot N slot e
  let f := denseBin N slot bin
  have hw : L.width c = N.width e := Names.width_slot N _ _ e
  cases hb : bin e with
  | none =>
    dsimp only
    rw [live_frozen N slot bin perm m names e hb b]
    change 0 + L.width c < 2^w ∧ 0 < 2^w ∧ (if b.isNone then L.width c else 0) < 2^w
    rw [Nat.zero_add,hw]
    exact ⟨he,Nat.two_pow_pos _,by split <;> first | exact he | exact Nat.two_pow_pos _⟩
  | some a =>
    have ha : f c = some a := by simpa only [f,c,denseBin,Function.comp_apply,Equiv.symm_apply_apply] using hb
    have hc : count L f a < 2^w := (dense_count N slot bin a).trans_lt (fit a)
    let cuts := bandCuts (count L f a) (count L f a / D) (take L f perm m a) b
    dsimp only
    rw [live_charged N slot bin perm m names e a hb b]
    change cableOffset L f a c + L.width c < 2^w ∧ cuts.1 < 2^w ∧ cuts.2 < 2^w
    exact ⟨(offset_width_le L f a c ha).trans_lt hc,
      (bandEnd_le _ _ (take_le L f perm m a) b false).trans_lt hc,
      (bandEnd_le _ _ (take_le L f perm m a) b true).trans_lt hc⟩

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInverseSeeds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open PackedHistogram VPVNP.VerifierNetwork ParseBatchSort Shortening

/-- Obtain all inverse seed addresses in a single parallel batch of sort-and-scan reads. -/
theorem inverse_seed_frames {A : Type} {U σ : Type*} [Fintype A] [Fintype U] [Fintype σ]
    (D k w : ℕ) (p : PublicPopulation.Pins U σ k w) (code : A ↪ Fin (2^k))
    (name : A → Fin (2^w)) (perm : Fin D → Equiv.Perm A) :
    let n := Fintype.card A + Fintype.card U
    ∃ f : Frame σ (U × Fin D × Fin w),
      f.size ≤ 1 + D * (2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w) ∧
      ∀ (x : σ → Bool) u a, value (x ∘ p.key u) = (code a).val →
        ∀ d, value (fun j => f.eval x (u,d,j)) = (name ((perm d).symm a)).val := by
  intro n
  let row (d : Fin D) := PackedLookup.lookup (layout A U) code
    (fun a => fixed (name ((perm d).symm a))) (fun u j => .input (p.key u j))
  obtain ⟨g,hg,eg⟩ := Crossing.exists_parallelFrames row
  refine ⟨g.select (fun z => ⟨z.2.1,z.1,z.2.2⟩),?_,?_⟩
  · have pad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
      by_cases hz : n = 0
      · simp [hz]
      · exact (layout_size A U (Nat.pos_of_ne_zero hz)).le.trans (by dsimp [n]; omega)
    have hr (d : Fin D) : (row d).size ≤ 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w := by
      apply (queries_size _ _ _ _ 3 (by decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)).trans
      exact Nat.mul_le_mul_right _ pad
    rw [Frame.select_size]
    exact hg.trans (Nat.add_le_add_left (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun d _ => hr d)) 1)
  · intro x u a hu d
    simp only [Frame.select_eval,eg]
    exact (PackedLookup.lookup_value (layout A U) code (fun a => fixed (name ((perm d).symm a)))
      (fun u j => .input (p.key u j)) x u a hu).trans (fixed_value _ _)

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedLiveCuts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

private theorem formula_size {σ : Type*} {D M k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (z : (Fin M × Band D) × Input × Fin w) : (inputFormula p z).size ≤ 12 := by
  rcases z with ⟨⟨u,b⟩, f,j⟩
  cases f <;> cases b <;> simp [inputFormula,mux,StatementCircuit.Expr.size]

private theorem zeroValue (w : ℕ) : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [value,ih]

/-- One computed layout of all old band starts, spans and matched ordinals. The same layout
works for every geometric network represented by the raw words and any previous history. -/
theorem live_cut_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ ((Fin M × Band D) × Result × Fin w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C e k w +
          M*Fintype.card (Band D)*(48*w) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ Fin M) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          (∀ c, value (x ∘ p.width (slot c)) = N.width c) →
          ∀ c b r, value (fun j => f.eval x ((slot c,b),r,j)) =
            r.read (liveDescriptor N slot bin perm m (fun a => (code a).val) c b) := by
  obtain ⟨C,e,sc⟩ := PoolCircuit.scatter_frames D m hm
  refine ⟨C,e,fun M k w A σ _ _ p code perm => ?_⟩
  obtain ⟨bounds,hb,eb⟩ := sc k w p code perm
  let joined := parallelFrame (Frame.initial (id : σ → σ)) (parallelFrame (PublicPopulation.offsets p) bounds)
  let inputs := joined.step (inputFormula (D := D) p)
  obtain ⟨f,hf,ef⟩ := exists_local_cutFrame w inputs
  refine ⟨f,?_,?_⟩
  · have hi := Frame.step_size_le joined (inputFormula (D := D) p) 12 (formula_size p)
    have hcard : Fintype.card Input = 4 := by decide
    simp only [Fintype.card_prod,Fintype.card_fin,hcard,joined,parallelFrame_size,Frame.initial_size,zero_add] at hi
    simp only [Fintype.card_prod,Fintype.card_fin] at hf hb
    change inputs.size ≤ _ at hi
    calc
      _ ≤ inputs.size + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) := hf
      _ ≤ ((PublicPopulation.offsets p).size + PoolCircuit.scatterCost (Fintype.card A) M D C e k w +
            ((M*Fintype.card (Band D))*(4*w))*12) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) :=
        Nat.add_le_add_right (Nat.add_le_add_right (hi.trans (by omega)) _) _
      _ = _ := by ring
  · intro P bits N bin slot x hx fits widths c b r
    let L := Names.denseLayout N slot
    let dense := denseBin N slot bin
    let q := Names.denseSlot N slot c
    let d := liveDescriptor N slot bin perm m (fun a => (code a).val) c b
    have hc : L.width q = N.width c := Names.width_slot N _ _ c
    have hroom := live_fits N slot bin perm m w (fun a => (code a).val) fits c
      ((widths c).symm ▸ value_lt _) b
    apply ef x (slot c,b) d _ hroom.1 hroom.2.1 hroom.2.2 r
    intro field
    cases ha : bin c with
    | none =>
      have inactive : x (p.active (slot c)) = false := (hx.active c).trans (ha ▸ rfl)
      have hfr : d = frozenDescriptor L 0 q b := live_frozen N slot bin perm m _ c ha b
      rw [hfr]
      cases field <;> cases b <;>
        simp [inputs,Frame.step_eval,joined,inputFormula,mux_eval,StatementCircuit.Expr.eval,
          inactive,Input.read,frozenDescriptor,zeroValue]
      all_goals exact (widths c).trans hc.symm
    | some a =>
      have active : x (p.active (slot c)) = true := (hx.active c).trans (ha ▸ rfl)
      have hdense : PublicPopulation.Represents p L dense (denseRows N slot) code x :=
        dense_represents N slot bin p code x hx
      have hd (a : A) : count L dense a < 2^w := (dense_count N slot bin a).trans_lt (fits a)
      have hlabel : dense q = some a := by simpa only [dense,q,denseBin,Function.comp_apply,Equiv.symm_apply_apply] using ha
      have hrow : denseRows N slot q = slot c := by simp [denseRows,q]
      have hget (t : Bool) := eb L dense (denseRows N slot) x hdense hd q a hlabel b t
      rw [hrow] at hget
      have hoff := PublicPopulation.offsets_dense p N bin slot code x hx fits c a ha
      have hfr := live_charged N slot bin perm m (fun a => (code a).val) c a ha b
      change value _ = field.read (liveDescriptor N slot bin perm m _ c b)
      rw [hfr]
      cases field <;>
        simp only [inputs,Frame.step_eval,joined,inputFormula,mux_eval,StatementCircuit.Expr.eval,
          parallelFrame_eval_inl,parallelFrame_eval_inr,Frame.initial_eval,id_eq,active,
          Bool.true_and,ite_true,Input.read,descriptor]
      · exact hoff
      · exact (widths c).trans hc.symm
      · exact hget false
      · exact hget true

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedOldDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows
open VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

private theorem span_eq {D m M : ℕ} [NeZero D] {K : Type*} {P : Type*} {bits : P → ℕ}
    (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin M) {A : Type} (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (names : A → ℕ) (c : p.layout.Edge) (b : Band D) :
    (CutCircuit.liveDescriptor p.layout slot bin perm m names c b).span =
      (layout (densePack p slot).layout (CutCircuit.denseBin p.layout slot bin) perm m).width
        (Names.denseSlot p.layout slot c,b) := by
  cases hb : bin c with
  | none =>
    rw [CutCircuit.live_frozen p.layout slot bin perm m names c hb b]
    apply Eq.symm
    apply frozen_width
    simpa only [CutCircuit.denseBin,Function.comp_apply,Equiv.symm_apply_apply] using hb
  | some a =>
    rw [CutCircuit.live_charged p.layout slot bin perm m names c a hb b]
    exact (descriptor_width _ _ _ _ _ _ _).symm

/-- Assemble every row required by the old-band serializer on the same physical dense pack.
The frame is selected before the old layout, its table entries, bins and orientations. -/
theorem old_directory_frames {D m : ℕ} [NeZero D] {K : Type*} [Field K]
    (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (nSites M nSeeds k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w) (code : A ↪ Fin (2^k))
      (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A), nSeeds ≤ 2^w →
      ∃ f : Frame σ (Serializer.Row M D × Serializer.DirectoryInput w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C E k w +
          M*Fintype.card (Band D)*(48*w) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) +
          (1 + D * (2*(Fintype.card A+M+1)*PublicPopulation.laneCost
            (Nat.clog 2 (Fintype.card A+M)) k w)) ∧
        ∀ {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A)
          (positive : pack.layout.Edge → Bool) (oldSite : pack.layout.Site ↪ Fin nSites)
          (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          PublicPopulation.Represents p pack.layout bin slot code x →
          (∀ a, count pack.layout bin a < 2^w) →
          (∀ c, value (x ∘ p.width (slot c)) = pack.layout.width c) →
          (∀ u, x (col.occupied u) = true ↔ u ∈ Set.range slot) →
          (∀ c, x (col.positive (slot c)) = positive c) →
          (∀ c, value (x ∘ col.endpoint (slot c) true) = (oldSite (pack.layout.src c)).val ∧
            value (x ∘ col.endpoint (slot c) false) = (oldSite (pack.layout.dst c)).val) →
          (∀ r, value (x ∘ col.padding r) = (siteRows e (densePack pack slot) oldSite seed.toEmbedding
            (dummy (Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val) →
          ∀ r, Serializer.DirectoryRepresents e (densePack pack slot)
            (CutCircuit.denseBin pack.layout slot bin) perm (positive ∘ (Names.denseSlot pack.layout slot).symm)
            oldSite (CutCircuit.denseRows pack.layout slot) seed.toEmbedding dummy r
            (fun t => f.eval x (r,.inl t)) (fun t => value (fun j => f.eval x (r,.inr (t,j)))) := by
  obtain ⟨C,E,sc⟩ := CutCircuit.live_cut_frames D m hm
  refine ⟨C,E,fun nSites M nSeeds k w A σ _ _ p col code seed perm hn => ?_⟩
  obtain ⟨cuts,hc,ec⟩ := sc M k w p code perm
  obtain ⟨inv,hi,ei⟩ := PoolCircuit.inverse_seed_frames D k w p code
    (fun a => (seed a).castLE hn) perm
  let raw := parallelFrame (Frame.initial (id : σ → σ)) (parallelFrame cuts inv)
  let out := raw.select (select p col)
  refine ⟨out,?_,?_⟩
  · simp only [out,Frame.select_size,raw,parallelFrame_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add hc (by simpa only [Fintype.card_fin] using hi)
  · intro P bits pack bin positive oldSite slot x dummy hx fit widths occupied orient endpoints pad r
    let L := (densePack pack slot).layout
    let f := CutCircuit.denseBin pack.layout slot bin
    let old := CutCircuit.denseRows pack.layout slot
    let q := Names.denseSlot pack.layout slot
    have hrow (c : pack.layout.Edge) : old (q c) = slot c := by simp [old,q,CutCircuit.denseRows]
    have hbin (c : pack.layout.Edge) : f (q c) = bin c := by simp [f,q,CutCircuit.denseBin]
    constructor
    · simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,occupied]
      constructor
      · rintro ⟨c,h⟩
        exact ⟨q c,(hrow c).trans h⟩
      · rintro ⟨z,h⟩
        obtain ⟨c,rfl⟩ := q.surjective z
        exact ⟨c,(hrow c).symm.trans h⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,← h]
      exact ⟨(hx.active c).trans (congrArg Option.isSome (hbin c).symm),
        (orient c).trans (congrArg positive (q.symm_apply_apply c).symm)⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,parallelFrame_eval_inr,
        Frame.initial_eval,id_eq,← h]
      have hsrc : L.src (q c) = pack.layout.src c := Names.src_slot _ _ _ c
      have hdst : L.dst (q c) = pack.layout.dst c := Names.dst_slot _ _ _ c
      refine ⟨(endpoints c).1.trans (congrArg (fun z => (oldSite z).val) hsrc.symm),
        (endpoints c).2.trans (congrArg (fun z => (oldSite z).val) hdst.symm),?_⟩
      exact (ec pack.layout bin slot x hx fit widths c r.2.1 .span).trans
        ((span_eq pack slot bin perm _ c r.2.1).trans (Serializer.emittedSpan_eq _ _ _ _ _ _).symm)
    · simpa only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,Function.comp_def] using pad r
    · intro z hz d hband a ha
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      have key := hx.address c a ((hbin c).symm.trans ha)
      simpa only [out,Frame.select_eval,select,raw,parallelFrame_eval_inr,← h,hband,
        Option.elim_some,Fin.val_castLE,Equiv.toEmbedding_apply] using ei x (slot c) a key d

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoundProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open VPVNP.VerifierNetwork ParseBatchSort BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- All input words of the paid-bank computation, evaluated on the real profile bits. -/
theorem histogram_frames (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A)
      (guess : A → Fin e.count → Fin w → σ),
      ∃ f : Frame σ (A × Option (Fin e.count) × Fin w),
        f.size ≤ (PublicPopulation.frame p code).size + 2 + Fintype.card A * (C*(w+1)^E) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ Fin M) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          let j := blocks (Names.denseLayout N slot) (CutCircuit.denseBin N slot bin) perm m
          (∀ a, value (fun i => f.eval x (a,none,i)) = j a) ∧
          (∀ a t i, f.eval x (a,some t,i) = x (guess a t i)) := by
  obtain ⟨C,E,hdir⟩ := PoolCircuit.directory_frames D m hm
  refine ⟨C,E,fun M k w A σ _ _ p code perm guess => ?_⟩
  obtain ⟨dir,hs,he⟩ := hdir w perm
  let pop := PublicPopulation.frame p code
  let result := parallelFrame (Frame.initial (id : σ → σ)) (dir.subst pop)
  let read (z : A × Option (Fin e.count) × Fin w) : σ ⊕ (A × PoolCircuit.LocalWord D × Fin w) :=
    z.2.1.elim (.inr (z.1,.inl 2,z.2.2)) (fun t => .inl (guess z.1 t z.2.2))
  refine ⟨result.select read,?_,?_⟩
  · simp only [Frame.select_size,result,parallelFrame_size,Frame.initial_size,zero_add,Frame.subst_size]
    exact (Nat.add_le_add_left hs _).trans_eq (by dsimp [pop]; omega)
  · intro P bits N bin slot x hx fit j
    let L := Names.denseLayout N slot
    let labels := CutCircuit.denseBin N slot bin
    have hp := PublicPopulation.frame_count p L labels (CutCircuit.denseRows N slot) code x
      (CutCircuit.dense_represents N slot bin p code x hx)
      (fun a => (CutCircuit.dense_count N slot bin a).trans_lt (fit a))
    constructor
    · intro a
      simpa [read,result,Frame.subst_eval,PoolCircuit.localWord,j,L,labels] using
        he L labels (pop.eval x) hp a (.inl 2)
    · intro a t i
      simp [read,result]

/-- Every seed profile has at most as many blocks as the total incoming width of one of its bins. -/
theorem blocks_le_count {P : Type*} {bits : P → ℕ} (N : Network D P bits) {A : Type}
    (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (a : A) :
    blocks N bin perm m a ≤ count N bin (perm 0 a) := by
  let f := fun i : Fin D => count N bin (perm i a) / D
  have hmin : Epoch.leastCount f ≤ f 0 := Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ 0))
  exact (Nat.div_le_self _ _).trans (hmin.trans (Nat.div_le_self _ _))

/-- The physical cable widths of the successor fit a word if the fixed bank multiplier times
each input population fits. This bound is independent of the history's actual histogram. -/
theorem physical_width_fits {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) {nSites nEdges nSeeds w : ℕ}
    (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (room : ∀ a, widthMultiplier e * count p.layout bin a < 2^w) (a : A) (u : TemplateEdge e) :
    BankCircuit.physical e p bin perm positive first q oldSite old seed a u .width < 2^w := by
  let j := blocks p.layout bin perm m a
  have hterm (t : Fin e.count) : (q a).val t ≤ j :=
    (Finset.single_le_sum (f := (q a).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans_eq
      (profileCounts_total e _ q a)
  let mul := (BankCircuit.operand e u).2
  have hm : mul ≤ widthMultiplier e :=
    (Finset.single_le_sum (f := fun z => (BankCircuit.operand e z).2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ u)).trans (Nat.le_add_left _ _)
  have hwidth : BankCircuit.physical e p bin perm positive first q oldSite old seed a u .width ≤ mul*j := by
    rw [← BankCircuit.read_physical e p bin perm positive first q oldSite old seed a u .width]
    rcases u with u | ⟨t,v⟩ | ⟨t,z⟩
    · exact (Nat.mul_comm _ _).le
    · exact (Nat.mul_le_mul_right _ (hterm t)).trans_eq (Nat.mul_comm _ _)
    · exact (Nat.mul_le_mul_right _ (hterm t)).trans_eq (Nat.mul_comm _ _)
  exact hwidth.trans_lt ((Nat.mul_le_mul hm (blocks_le_count p.layout bin perm a)).trans_lt (room _))

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoundSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Shortening.PublicEndpoints.Successor Shortening.PublicRelative
open VPVNP.VerifierNetwork ParseBatchSort ParseBatchVerifier BankCircuit
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {σ : Type*} [Fintype σ]
variable {M nSites nSeeds k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
variable (col : Columns σ M D w) (code : A ↪ Fin (2^k)) (seed : A ≃ Fin nSeeds)
variable {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K)
variable (bin : pack.layout.Edge → Option A) (positive : pack.layout.Edge → Bool)
variable (oldSite : pack.layout.Site ↪ Fin nSites) (slot : pack.layout.Edge ↪ Fin M)
variable (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A)

private theorem allChecks_eval (x : A → Bool) : (allChecks A).eval x () = true ↔ ∀ a, x a = true := by
  have h : (Frame.initial (id : A → A)).eval x = x := funext (Frame.initial_eval id x)
  rw [allChecks,Frame.step_eval,h,every_eval]
  constructor
  · intro hx a
    exact ((Fintype.equivFin A).symm_apply_apply a) ▸ hx ((Fintype.equivFin A) a)
  · intro hx i
    exact hx _

private theorem allChecks_size (A : Type*) [Fintype A] : (allChecks A).size ≤ 2*Fintype.card A+1 := by
  have h := every_size (fun i => (StatementCircuit.Expr.input ((Fintype.equivFin A).symm i) : Expr A)) 1 (fun _ => le_rfl)
  simpa [allChecks] using Frame.step_size_le (Frame.initial (id : A → A))
    (fun _ : Unit => every (fun i => .input ((Fintype.equivFin A).symm i))) _ (fun _ => h)

/-- The complete cable-field source required by the geometric successor, with one validity
bit. All profiles are guessed as ordinary fixed-width words; every valid geometric summand
has exactly one such bit tuple by `BankCircuit.branches`. -/
theorem checked_fields (hm : 0 < m) :
    ∃ C E C' E' : ℕ, ∀ (nSites M nSeeds k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w) (code : A ↪ Fin (2^k))
      (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A) (guess : A → Fin e.count → Fin w → σ),
      nSeeds ≤ 2^w → ∃ f : Frame σ (CableFields e A M w ⊕ Unit),
        f.size ≤ roundSourceCost (Fintype.card A) D M k w C E C' E' e.count
          (PublicPopulation.offsets p).size (PublicPopulation.frame p code).size ∧
        ∀ {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A)
          (positive : pack.layout.Edge → Bool) (oldSite : pack.layout.Site ↪ Fin nSites)
          (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          Ready e p col code seed pack bin positive oldSite slot dummy x →
          let L := densePack pack slot
          let label := CutCircuit.denseBin pack.layout slot bin
          let j := blocks L.layout label perm m
          let words := fun a t i => x (guess a t i)
          let orient := positive ∘ (Names.denseSlot pack.layout slot).symm
          (f.eval x (.inr ()) = true ↔ Accepted e j words) ∧
          ∀ (first : Fin D × Bool) (q : Counts e L label perm),
            (∀ a t, (q a).val t = value (words a t)) → ∀ {B : Type*}
              (sites : Fin (siteCapacity e nSites nSeeds) × B → Bool),
            SourceData e L label perm orient oldSite (CutCircuit.denseRows pack.layout slot)
              seed dummy first q (Sum.elim sites (f.eval x ∘ Sum.inl)) := by
  obtain ⟨C,E,old⟩ := old_directory_frames e hm
  obtain ⟨C',E',hist⟩ := histogram_frames e hm
  refine ⟨C,E,C',E',fun nSites M nSeeds k w A σ _ _ p col code seed perm guess hn => ?_⟩
  obtain ⟨d,hd,ed⟩ := old nSites M nSeeds k w p col code seed perm hn
  obtain ⟨h,hh,eh⟩ := hist M k w p code perm guess
  let rows := parallelFrame d h
  let fields : Frame (CableFields e A M w) (A × Option (Fin e.count) × Fin w) := Frame.initial Sum.inr
  obtain ⟨test,ht,et⟩ := exists_checks e w fields
  let flag := (allChecks A).subst test
  let result := flag.withInput.subst rows
  refine ⟨result,?_,?_⟩
  · simp only [result,Frame.subst_size,Frame.withInput_size,rows,parallelFrame_size,flag]
    have hflag := allChecks_size A
    simp only [fields,Frame.initial_size,zero_add] at ht
    dsimp only [roundSourceCost]
    omega
  · intro P bits pack bin positive oldSite slot x dummy hx L label j words orient
    have hpos : 1 ≤ widthMultiplier e := Nat.le_add_right _ _
    have fit (a : A) : count pack.layout bin a < 2^w :=
      (Nat.le_mul_of_pos_left _ hpos).trans_lt (hx.room a)
    have hdir := ed pack bin positive oldSite slot x dummy hx.population fit hx.widths
      hx.occupied hx.orientation hx.endpoints hx.padding
    obtain ⟨hj,hg⟩ := eh pack.layout bin slot x hx.population fit
    have hsource (i : CableFields e A M w) : result.eval x (.inl i) = rows.eval x i := by
      simp only [result,Frame.subst_eval,Frame.withInput_eval_inl]
    have hcheck : result.eval x (.inr ()) = true ↔ ∀ a, test.eval (rows.eval x) a = true := by
      rw [show result.eval x (.inr ()) = (allChecks A).eval (test.eval (rows.eval x)) () by
        simp [result,flag,Frame.subst_eval],allChecks_eval]
    have hraw : fields.eval (rows.eval x) = h.eval x := by
      funext i
      simp [fields,rows]
    constructor
    · rw [hcheck,et,hraw]
      simp only [hj,hg,j,L,label,words,densePack]
    · intro first q hq B sites
      constructor
      · intro r
        have hleft : (fun t => Sum.elim sites (result.eval x ∘ Sum.inl) (.inr (.inl (r,.inl t)))) =
            fun t => d.eval x (r,.inl t) := by
          funext t
          simp only [Sum.elim_inr,Function.comp_apply,hsource,rows,parallelFrame_eval_inl]
        have hright : (fun t => value (fun z => Sum.elim sites (result.eval x ∘ Sum.inl)
            (.inr (.inl (r,.inr (t,z)))))) = fun t => value (fun z => d.eval x (r,.inr (t,z))) := by
          funext t
          simp only [Sum.elim_inr,Function.comp_apply,hsource,rows,parallelFrame_eval_inl]
        rw [hleft,hright]
        exact hdir r
      · intro a t
        simp only [Sum.elim_inr,Function.comp_apply,hsource,rows,parallelFrame_eval_inr]
        cases t with
        | none => exact hj a
        | some t => simpa only [hg,words,Option.elim_some] using (hq a t).symm
      · apply physical_width_fits e L label perm orient first q oldSite _ seed.toEmbedding
        intro a
        exact (Nat.mul_le_mul_left _ (CutCircuit.dense_count pack.layout slot bin a).le).trans_lt (hx.room a)

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end
theorem solution.{endpointU0, endpointU1, endpointU2, endpointU3} : type_of% @OAI.Computability.BorderVNP.Packing.DirectoryCircuit.checked_fields.{endpointU0, endpointU1, endpointU2, endpointU3} := @OAI.Computability.BorderVNP.Packing.DirectoryCircuit.checked_fields.{endpointU0, endpointU1, endpointU2, endpointU3}
