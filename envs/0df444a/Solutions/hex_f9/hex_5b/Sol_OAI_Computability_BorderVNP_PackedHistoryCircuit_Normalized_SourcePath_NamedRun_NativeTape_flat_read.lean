-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape.flat_read
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:17:07.835839+00:00
-- url     : https://prove2.me/submissions/d181c415-6d18-4fe3-a621-78f6b6e2b01e

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_40.Def_BorderCalendar433D02
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_13.hex_0a.Def_BorderPacket433D01
import Definitions.hex_50.hex_33.Def_BorderPacket433D02
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Theorems.hex_36.hex_67.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_SourcePath_NamedRun_widthNode_read
import Theorems.hex_90.hex_a2.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_Stage_frozen_node_fixed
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
-- OAI.Computability.BorderVNP.PackedBankProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m) {A : Type}

/-- The physical branch indexed by accepted words has exactly those count values. -/
theorem branches_count {w : ℕ} (j : A → ℕ) (room : ∀ a, j a < 2^w)
    (b : {bits : HistogramBits e w // Accepted e j bits}) (a : A) (t : Fin e.count) :
    (((branches e j room) b a).val t) = value (b.val a t) := rfl

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointDense
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort

variable {D S E k w : ℕ} {P B : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)

/-- Going through the dense layout preserves the original sparse query number. -/
theorem densePublicRows_slot (e : N.Edge) : densePublicRows N rows (denseSlot N rows e) = rows e :=
  congrArg rows ((denseSlot N rows).symm_apply_apply e)

/-- The occupied sparse public rows are exactly the same set after the dense relabeling. -/
theorem densePublicRows_range : Set.range (densePublicRows N rows) = Set.range rows := by
  ext i
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(denseSlot N rows).symm v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨denseSlot N rows v,densePublicRows_slot N rows v⟩

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening CombiningStep
open scoped Classical

variable {D k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Type} [Fintype B] {m : ℕ}

namespace Stage

variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m B d' child) (e : PaidIdentity K D m)

omit [Field K] in
/-- Count words do not change under the stable reordering of the input cables. -/
theorem matched_eq (a : (I → Deck (d'+1)) × B) :
    s.matched a = SeedIntervals.blocks (raw child).layout s.bin s.perm m a := by
  unfold matched SeedIntervals.blocks
  simp only [input,label,DirectoryCircuit.densePack,CutCircuit.dense_count]

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseReady
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Epoch Catalog StaticRows PublicRelative PublicSegments
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E w : ℕ} {K : Type*} {P Data : Type} {bits : P → ℕ}

namespace Directory

variable {p : PlacedPack D P bits K (Cube D) lev} (a : Directory p V E)
    (S : Finset (HyperbolicHost (Cube D)))
    (field : PublicSegments.FieldBit (↥S) (Cube D) (lev+1) → Data)

/-- The densely saved cable retains precisely its original stable sparse row. -/
theorem dense_cable (z : p.pack.layout.Edge) :
    a.dense.cables (Names.denseSlot p.pack.layout a.cables z) = a.cables z :=
  PublicEndpoints.densePublicRows_slot p.pack.layout a.cables z

end Directory

namespace Stage

variable {m copies d d' nSeeds nSites : ℕ} [NeZero D] [Field K] {B : Type} [Fintype B]
    {child : Fin copies → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m)

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedEndpointTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

/-- Scheduled rectangle transport preserves the numeric site key at every
row, including the unused site rows. -/
theorem Fields.castRect_site {V E np C d k w V' E' : ℕ} {σ : Type*}
    (f : Fields V E np C d k w σ) (hv : V = V') (he : E = E') (i : Fin V') :
    ((f.castRect hv he).sites i).val = (f.sites (Fin.cast hv.symm i)).val := by
  subst V'; subst E'; rfl

end Packing.CellAddressCircuit

namespace Packing.Inherited.Views

open Crossing Shortening Shortening.PublicEndpoints Cover Epoch PackedHistoryCircuit.Normalized CellAddressCircuit ParseBatchSort
open scoped Classical BorderVNP.Epoch.Cube

variable {D V E np C d k w lev : ℕ} {P K σ : Type} {bits : P → ℕ}
variable (p saved : PlacedPack D P bits K (Cube D) lev) (dir : Directory p V E) (names : Directory saved V E)
variable (F : Fields V E np C d k w σ) (port : P ↪ Fin np)

/-- Reading the selected public operands in a combined frame gives the same
endpoint receipt on the combined input assignment. -/
theorem EndpointData.mapPins {N : Network D P bits} {v : N.Site ↪ Fin V} {a : N.Edge ↪ Fin E}
    {τ : Type*} {x : σ → Bool} (select : σ → τ) (y : τ → Bool) (same : y ∘ select = x)
    (h : EndpointData N F v a port x) : EndpointData N (F.mapPins select) v a port y := by
  subst x
  exact ⟨h.src,h.dst,h.attach,h.edge,h.port,h.edgeHole,h.portHole⟩

/-- Undo the actual dense save, preserving every cable's sparse name,
endpoints and width, all attached ports, and every unoccupied row. -/
theorem EndpointData.of_named_save {x : σ → Bool} (stored : saved = p.dense dir.cables) (hs : HEq names dir.dense)
    (h : EndpointData saved.pack.layout F names.sites names.cables port x) :
    EndpointData p.pack.layout F dir.sites dir.cables port x := by
  subst saved
  cases eq_of_heq hs
  let N := p.pack.layout
  let old (z : N.Edge) := Names.denseSlot N dir.cables z
  have same (z : N.Edge) : dir.dense.cables (old z) = dir.cables z := dir.dense_cable z
  constructor
  · intro z
    have src : (p.dense dir.cables).pack.layout.src (old z) = N.src z := Names.src_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.ptr (.inl (.inl a)))) (same z).symm).trans
      ((h.src (old z)).trans (congrArg (fun a => (F.sites (dir.sites a)).val) src))
  · intro z
    have dst : (p.dense dir.cables).pack.layout.dst (old z) = N.dst z := Names.dst_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.ptr (.inl (.inr a)))) (same z).symm).trans
      ((h.dst (old z)).trans (congrArg (fun a => (F.sites (dir.sites a)).val) dst))
  · exact h.attach
  · intro z
    have width : (p.dense dir.cables).pack.layout.width (old z) = N.width z := Names.width_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.edgeWidth a)) (same z).symm).trans ((h.edge (old z)).trans width)
  · exact h.port
  · intro i hi
    apply h.edgeHole i
    rintro ⟨a,rfl⟩
    obtain ⟨z,rfl⟩ := (Names.denseSlot N dir.cables).surjective a
    exact hi ⟨z,(same z).symm⟩
  · exact h.portHole

/-- Numeric agreement of the two row assignments transports every physical
endpoint to the original emitter's static rectangles. -/
theorem EndpointData.castRect {N : Network D P bits} {V' E' : ℕ} {v : N.Site ↪ Fin V} {a : N.Edge ↪ Fin E}
    {v' : N.Site ↪ Fin V'} {a' : N.Edge ↪ Fin E'} {x : σ → Bool} (hv : V = V') (he : E = E')
    (hnv : ∀ i, (v i).val = (v' i).val) (hne : ∀ i, (a i).val = (a' i).val)
    (h : EndpointData N F v a port x) : EndpointData N (F.castRect hv he) v' a' port x := by
  subst V'; subst E'
  have eqv : v = v' := DFunLike.ext _ _ fun i => Fin.ext (hnv i)
  have eqa : a = a' := DFunLike.ext _ _ fun i => Fin.ext (hne i)
  subst v'; subst a'; exact h

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B : Type*}

variable {d d' : ℕ} (S : Schema R B)

variable {copies V : ℕ} [Fintype R] [Fintype B]
variable (oldCode : Fin V ↪ Fin (2^d)) (newCode : Fin (copies*V) ↪ Fin (2^d'))
variable (f : Frame (Fin copies × Pins R B d) (Fin copies × Pins R B d'))
variable (carry : Carries oldCode newCode f) (x : Fin copies × Pins R B d → Bool)
variable (live : ∀ i r, r ∈ S.rows → x (i,.inl (r,.inl ())) = true → ∃ v, owner (fun z => x (i,z)) r = (oldCode v).val)

include carry in
private theorem read_carry (i : Fin copies) (r : R) :
    S.read (fun z => f.eval x (i,z)) r = S.read (fun z => x (i,z)) r := by
  simp only [Schema.read,carry.payload]

include carry live in
private theorem piece (j i : Fin copies) (v : Fin V) :
    S.atSite (fun z => f.eval x (j,z)) (newCode (flat i v)).val =
      if j=i then S.atSite (fun z => x (j,z)) (oldCode v).val else [] := by
  have equal (u : Fin V) : (newCode (flat j u)).val = (newCode (flat i v)).val ↔ j=i ∧ u=v := by
    simp only [Fin.val_inj,newCode.injective.eq_iff,flat,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq]
  by_cases hi : j=i
  · subst i
    rw [ite_eq_left rfl,Schema.atSite,Schema.atSite]
    apply List.filterMap_congr
    intro r hr
    rw [carry.active,read_carry S oldCode newCode f carry]
    by_cases active : x (j,.inl (r,.inl ())) = true
    · obtain ⟨u,hu⟩ := live j r hr active
      have hv := carry.owner x j r u hu
      change owner (fun z => f.eval x (j,z)) r = _ at hv
      simp only [active,true_and,hu,hv,equal,Fin.val_inj,oldCode.injective.eq_iff]
    · simp [active]
  · rw [ite_eq_right hi,Schema.atSite,List.filterMap_eq_nil_iff]
    intro r hr
    rw [carry.active]
    by_cases active : x (j,.inl (r,.inl ())) = true
    · obtain ⟨u,hu⟩ := live j r hr active
      have hv := carry.owner x j r u hu
      change owner (fun z => f.eval x (j,z)) r = _ at hv
      simp [active,hv,equal,hi]
    · simp [active]

include carry live in
/-- On a retained site, the global parallel tape contains exactly the one old child's
complete row list. The other child rectangles contribute no fields. -/
theorem parallel_rows (i : Fin copies) (v : Fin V) :
    (List.finRange copies).flatMap (fun j => S.atSite (fun z => f.eval x (j,z)) (newCode (flat i v)).val) =
    S.atSite (fun z => x (i,z)) (oldCode v).val := by
  simp_rw [piece S oldCode newCode f carry x live _ i v]
  simpa using flat_single (List.finRange copies) i (fun j => S.atSite (fun z => x (j,z)) (oldCode v).val)
    (List.nodup_finRange _)

include carry live in
/-- Fresh seed or relay names outside the retained rectangle have no inherited records. -/
theorem fresh_rows (key : ℕ) (fresh : ∀ i v, (newCode (flat i v)).val ≠ key) :
    (List.finRange copies).flatMap (fun j => S.atSite (fun z => f.eval x (j,z)) key) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro j _
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r hr
  rw [carry.active]
  by_cases active : x (j,.inl (r,.inl ())) = true
  · obtain ⟨u,hu⟩ := live j r hr active
    have hv := carry.owner x j r u hu
    change owner (fun z => f.eval x (j,z)) r = _ at hv
    simp [active,hv,fresh]
  · simp [active]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

variable {R B R' B' σ : Type*} {d k : ℕ} (S : Schema R B) (T : Schema R' B')

/-- Restricting the parallel array to one owner is the concatenation of the
corresponding restrictions of its child rectangles, in chronological order. -/
theorem Schema.parallel_at (x : Fin k × Pins R B d → Bool) (key : ℕ) :
    (S.parallel k).atSite (x ∘ parallelPin) key =
      (List.finRange k).flatMap fun i => S.atSite (fun z => x (i,z)) key := by
  simp only [Schema.parallel,Schema.atSite,List.filterMap_flatMap,List.filterMap_map,Schema.read,owner,
    parallelPin,Function.comp_def]
  rfl

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicDenseReceiptKernel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins PublicSegments PublicRelative Packing DirectoryCircuit PublicDirectory
open BankCircuit VPVNP.VerifierNetwork ParseBatchSort BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Reindexing the physical operands along a wire inclusion preserves every
numeric, presence and padding assertion. -/
theorem ready_map {D m M V seeds k w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    {σ τ : Type*} {A : Type} {P : Type*} {bits : P → ℕ}
    (f : σ → τ) (p : PublicPopulation.Pins (Fin M) σ k w) (c : Columns σ M D w)
    (code : A ↪ Fin (2^k)) (seed : A ≃ Fin seeds) (N : Pack D P bits K)
    (bin : N.layout.Edge → Option A) (orient : N.layout.Edge → Bool)
    (old : N.layout.Site ↪ Fin V) (slot : N.layout.Edge ↪ Fin M)
    (dummy : Fin (edgeCapacity e M seeds) → SiteShape e (densePack N slot) A)
    (x : τ → Bool) (h : Ready e p c code seed N bin orient old slot dummy (x ∘ f)) :
    Ready e (mapPins f p) (mapColumns f c) code seed N bin orient old slot dummy x :=
  ⟨⟨h.population.active,h.population.absent,h.population.address,h.population.width⟩,
    h.room,h.widths,h.occupied,h.orientation,h.endpoints,h.padding⟩

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (S : Finset (HyperbolicHost (Cube D)))

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNamedReceipt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

/-- The selected histogram is recovered at every physical seed and term. -/
theorem word_value {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (room : ∀ a, stage.matched a < 2^w) (hist : stage.Index e) (a : (I → Deck (level+1)) × Bin) (t : Fin e.count) :
    (hist a).val t = value (fun j => word stage room hist (a,t,j)) := by
  let E := branches e stage.matched room
  let g := E.symm hist
  have hv := branches_count e stage.matched room g a t
  change (E g a).val t = _ at hv
  rw [show E g = hist from E.apply_symm_apply hist] at hv
  exact hv

end PackedHistoryCircuit.Normalized.NamedReceipt

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Diagonal.ExternalSew Diagonal.CellEntries
open Epoch.Round VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable (codec : Codec F.system G) (step : Steps k b W G)

variable (read : PrivateOutput view W)

variable {σ : Type} [Fintype σ] (x : σ → Bool)

/-- Apply the verified successor readback on each real node in order. Its
predecessor banks are exactly those of the recursively installed programs.
Every earlier rectangle is a shared subcircuit of the result. -/
theorem private_output
    (next : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (programs : ∀ j, Site.Programs (view i.val (c j)).pack.layout) (y : Fin k → W i.val → Bool),
      (∀ j, read i.val (c j) (programs j) (y j)) →
      read (i.val+1) (F.advance i c q) (F.savePrivatePrograms store rows number i c q programs)
        (fun z => (step i.val i.isLt).eval (Sum.elim (fun t => y t.1 t.2) (codec.word i.val i.isLt c q)) (.inl z)))
    (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun t => (view 0 t).pack) n a).layout)
    (fs : Leaves k (Frame σ (W 0)) n) (h : PrivateLeaves read x n a initial fs)
    (q : (F.system.histories n hn a).Index) :
    read n (RowTrace.state F.system n hn a q) (F.replayPrivatePrograms store rows number n hn a initial q)
      (output step n hn fs x (encode codec n hn a q)) := by
  induction n with
  | zero =>
    rw [show output step 0 hn fs x (encode codec 0 hn a q) = fs.eval x from output_zero step fs x _]
    exact h
  | succ n ih =>
    let i : Fin b := ⟨n,Nat.lt_of_succ_le hn⟩
    let c (j : Fin k) := RowTrace.state F.system n i.isLt.le (a j) (q.1 j)
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n i.isLt.le (a j)
      (privateChild a initial j) (q.1 j)
    let y (j : Fin k) := output step n i.isLt.le (fs j) x (encode codec n i.isLt.le (a j) (q.1 j))
    have ok (j : Fin k) : read n (c j) (old j) (y j) := ih i.isLt.le (a j) _ (fs j) (h j) (q.1 j)
    have hout : output step (n+1) hn fs x (encode codec (n+1) hn a q) =
        fun z => (step n i.isLt).eval (Sum.elim (fun t => y t.1 t.2) (codec.word n i.isLt c q.2)) (.inl z) :=
      funext (output_succ step n hn fs x (encode codec (n+1) hn a q))
    rw [hout]
    exact next i c q.2 old y ok

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalEndpointFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.Inherited.Views
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D V E n k w : ℕ} {P B σ : Type*} {bits : P → ℕ} [Fintype σ]
variable (vf : V ≤ 2^k) (read : Inputs B V E k w → σ) (host width : Fin n → ℕ)

/-- Endpoint readiness is inherited from the true public rows, independently
of any auxiliary-width invariant. -/
theorem named_endpoints (N : Network D P bits) (site : N.Site ↪ Fin V) (edge : N.Edge ↪ Fin E)
    (dummy : Fin E → N.Site) (port : P ↪ Fin n) (x : σ → Bool)
    (names : Shortening.PublicEndpoints.Represents N site edge dummy (x ∘ read))
    (addr : ∀ p, host (port p) = (site (N.attach p)).val)
    (sizes : ∀ p, width (port p) = bits p) (fits : ∀ i, width i < 2^w)
    (holes : ∀ i ∉ Set.range port, width i = 0) :
    EndpointData N (endpointFields vf read host width) site edge port ((constants σ).eval x) := by
  have location (e : N.Edge) (side : Bool) :
      value (fun j => x (read (.inr (edge e,.inr (side,j))))) =
        (site (if side then N.src e else N.dst e)).val :=
    (names.addresses _ _).trans (congrArg Fin.val (OAI.Computability.BorderVNP.Shortening.PublicEndpoints.storedSite_occupied ..))
  constructor
  · intro e
    simpa [endpointFields,Function.comp_def,constants_eval] using location e true
  · intro e
    simpa [endpointFields,Function.comp_def,constants_eval] using location e false
  · intro p
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,
      ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [addr,Nat.mod_eq_of_lt ((site (N.attach p)).isLt.trans_le vf)]
  · intro e
    simpa only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inl] using
      (names.widths (edge e)).trans (Packing.Names.width_slot N edge dummy e)
  · intro p
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),sizes]
  · intro i hi
    simpa only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inl] using
      (names.widths i).trans (Packing.Names.unused_row N edge dummy i hi).2.2
  · intro i hi
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits i),holes i hi]

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCompilerRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

/-- Each private lineage exposes precisely the executable retained or born
site installed at its true host by the crossing stage. -/
theorem privatePrograms_program (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program =
      roundSites e s.input s.label s.perm s.orient (0,false) q seedName position siteID edgeID portID
        (fun u => (old u.1 u.2).program)
        (fun u => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot) portID
          u e s.label s.perm seedName s.orient (0,false) q edgeID) v := by
  rcases v with oldV | fresh <;> rfl

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedKernelPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedKernel

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PreparedBins Shortening.StaticRows Physical
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {X Y G T T' : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype T] [Fintype T']

/-- A scheduled assignment is read at the native histogram word coordinates. -/
theorem scheduled_eval (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T)
    (x : X → Bool) (g : G → Bool) :
    (scheduled f guess out).eval (Sum.elim x g) = (f.eval (Sum.elim x (g ∘ guess))) ∘ Sum.map out id := by
  have hread : (Frame.initial (Sum.map (id : X → X) guess)).eval (Sum.elim x g) = Sum.elim x (g ∘ guess) := by
    funext j
    cases j <;> simp
  funext j
  simp only [scheduled,Frame.select_eval,Frame.subst_eval,hread,Function.comp_apply]

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {B : Fin b → Type} [∀ i, Fintype (B i)] {lev w : ℕ → ℕ}

omit [NeZero D] [∀ i, Fintype (B i)] in
/-- Native count bits use the same index and physical seed as the history codec. -/
theorem fields_at_pin (i : Fin b) (g : Pin (Cube D) B lev e.count w i.val → Bool)
    (a : Seed (Cube D) B lev i) (t : Fin e.count) (j : Fin (w i.val)) :
    (g ∘ pinEquiv (e := e) w i) (a,t,j) = fields (e := e) w i g a t j := rfl

/-- The actual histogram encoded through scheduled pins pulls back to the
very word emitted by the physical branch encoder. -/
theorem word_at_pin (i : Fin b) {child : Fin k → PlacedPack D P bits K (Cube D) (lev i.val)}
    (s : Stage m (B i) (lev (i.val+1)) child) (room : ∀ a, s.matched a < 2^(w i.val)) (hist : s.Index e) :
    let g := (fields (B := B) (I := Cube D) (depth := lev) (e := e) w i).symm
      ((BankCircuit.branches e s.matched room).symm hist).val
    g ∘ pinEquiv (e := e) w i = NamedReceipt.word s room hist := by
  intro g
  funext ⟨a,t,j⟩
  rw [fields_at_pin]
  exact congrFun (congrFun (congrFun ((fields (e := e) w i).apply_symm_apply _) a) t) j

end PackedHistoryCircuit.Normalized.NamedKernel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryLeafPrograms
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {I P K : Type} [Fintype I] [Fintype P] {bits : P → ℕ} {A : ℕ → Type*} {depth : ℕ → ℕ}
  (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- Restricting the actual nested presentation returns the programs of the
corresponding flat child block, including the original per-copy ordering. -/
theorem subInitial_nested (n : ℕ) (flat : Fin (k^(n+1)) → A 0)
    (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout) (j : Fin k) :
    subInitial (view := view) n (leavesEquiv k _ (n+1) flat)
      (nestedPrivatePrograms (fun x => (view 0 x).pack) (n+1) flat initial) j =
      nestedPrivatePrograms (fun x => (view 0 x).pack) n (fun i => flat (copyIndex k n (j,i)))
        (fun i => initial (copyIndex k n (j,i))) := by
  funext v
  rfl

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkFlat
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Diagonal.ExternalSew Diagonal.CellEntries
open Epoch.Round VPVNP.VerifierNetwork

open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 1500000

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable (codec : Codec F.system G) (step : Steps k b W G) (read : PrivateOutput view W)

omit [NeZero D] [Field K] in
private theorem flat_leaves {σ : Type} [Fintype σ] (x : σ → Bool) (n : ℕ)
    (flat : Fin (k^n) → A 0) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (f : Fin (k^n) → Frame σ (W 0)) (hr : ∀ i, read 0 (flat i) (pr i) ((f i).eval x)) :
    PrivateLeaves read x n (leavesEquiv k _ n flat) (nestedPrivatePrograms (fun z => (view 0 z).pack) n flat pr)
      (leavesEquiv k _ n f) := by
  induction n with
  | zero =>
    dsimp only [PrivateLeaves,nestedPrivatePrograms]
    change read 0 (flat 0) _ ((f 0).eval x)
    refine (congrArg (fun s => read 0 (flat 0) s ((f 0).eval x)) ?_).mpr (hr 0)
    funext v
    rfl
  | succ n ih =>
    intro j
    let sub := fun i => flat (copyIndex k n (j,i))
    let prior := fun i => pr (copyIndex k n (j,i))
    let nested := nestedPrivatePrograms (fun z => (view 0 z).pack) (n+1) flat pr
    have eq : privateChild (leavesEquiv k _ (n+1) flat) nested j =
        nestedPrivatePrograms (fun z => (view 0 z).pack) n sub prior := subInitial_nested view n flat pr j
    change PrivateLeaves read x n (leavesEquiv k _ n sub) (privateChild (leavesEquiv k _ (n+1) flat) nested j) _
    rw [eq]
    exact ih sub prior (fun i => f (copyIndex k n (j,i))) (fun i => hr _)

/-- The flat physical gate list on the encoded local histograms has the
readback property of the exact recursively saved private programs. -/
theorem private_flat_output
    (next : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (pr : ∀ j, Site.Programs (view i.val (c j)).pack.layout) (y : Fin k → W i.val → Bool),
      (∀ j, read i.val (c j) (pr j) (y j)) →
      read (i.val+1) (F.advance i c q) (F.savePrivatePrograms store rows number i c q pr)
        (fun z => (step i.val i.isLt).eval (Sum.elim (fun t => y t.1 t.2) (codec.word i.val i.isLt c q)) (.inl z)))
    (flat : Fin (k^b) → A 0) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (y : Fin (k^b) × W 0 → Bool) (leaf : ∀ i, read 0 (flat i) (pr i) (fun z => y (i,z))) (q : F.Hist flat) :
    let nested := nestedPrivatePrograms (fun z => (view 0 z).pack) b flat pr
    let root := F.replayPrivatePrograms store rows number b le_rfl (leavesEquiv k _ b flat) nested q
    read b ((flatChoice F.system flat).term q) root
      (fun z => (flatEpoch step).eval (Sum.elim y (flatWord codec flat q)) (.inl z)) := by
  intro nested root
  let leafF (i : Fin (k^b)) : Frame (Fin (k^b) × W 0) (W 0) := Frame.initial fun z => (i,z)
  have readF (i) : (leafF i).eval y = fun z => y (i,z) := funext (Frame.initial_eval _ _)
  have hl := flat_leaves read y b flat pr leafF (fun i => (readF i).symm ▸ leaf i)
  exact F.private_output store rows number codec step read y next b le_rfl (leavesEquiv k _ b flat)
    nested (leavesEquiv k _ b leafF) hl q

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedNamedProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins Shortening.PublicParallel Shortening.StaticRows NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ)
    (V E : ℕ → ℕ) (w : ℕ) (cap : ℕ → ℕ) {Extra : ℕ → Type v}
    (keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop) (hk : 0<k)

variable {p last high V E w cap keep hk} in
/-- The actual source order numbers both output rectangles throughout all accepted branches. -/
theorem NamedRun.fixed_directory_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist,
        (∀ v, ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val) ∧
        ∀ z, ((r.directory i c hist).cables z).val = (r.program.stage i c).cableNumber e seed.toEmbedding hist z :=
  ⟨r.seedCount i,r.seedCode i,r.numbered i⟩

variable {p last high V E w cap keep hk} in
/-- The fixed site ordering of all physical branch successors. -/
theorem NamedRun.fixed_site_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist v,
        ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val := by
  obtain ⟨n,seed,names⟩ := r.fixed_directory_numbers i
  exact ⟨n,seed,fun c hist => (names c hist).1⟩

variable {p last high V E w cap keep hk} in
/-- Specialize the one fixed stage-wide seed ordering to the chosen child words. -/
theorem NamedRun.site_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ hist v, ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
        (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val := by
  obtain ⟨seeds,seed,hs⟩ := r.fixed_site_numbers i
  exact ⟨seeds,seed,hs c⟩

/-- Each retained old site occupies its original within-copy sparse row. -/
theorem NamedRun.retained_sites {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (v : (raw fun j => (c j).val.placed).layout.Site) :
    ((r.directory i c q).sites (.inl v)).val = ((parallelName fun j => (c j).val.names.sites) v).val := by
  obtain ⟨_,_,names⟩ := r.site_numbers i c
  exact names q (.inl v)

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedNamedRowStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing CellEntries
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Shortening.PublicParallel
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem storedSiteName {D l V E : ℕ} {K P : Type} {bits : P → ℕ}
    (result saved : PlacedPack D P bits K (Cube D) l) (rows : Normalized.Directory result V E)
    (names : Normalized.Directory saved V E) (hs : saved = result.dense rows.cables)
    (hd : HEq names rows.dense) (v : result.pack.layout.Site) :
    let store : Storage result.pack.layout saved.pack.layout := by rw [hs]; exact Storage.dense _ rows.cables
    (names.sites (store.site v)).val = (rows.sites v).val := by
  subst saved
  cases eq_of_heq hd
  rfl

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {source : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ t, source.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, source.Node last high V E w k i}
variable (r : source.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (source.NamedGood last high V E w cap keep) i.val)
    (hist : (r.program.stage i c).Index e)

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeNamed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Shortening Shortening.Adaptive Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Epoch Epoch.Round Diagonal.ExternalSew Diagonal.CellEntries
open VPVNP.VerifierNetwork (Frame)
open OAI.Computability.BorderVNP.Diagonal.ExternalSew.RowTrace (storedSiteName)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {last high : ℕ}
variable {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type*}
variable {keep : ∀ t, path.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, path.Node last high V E w k i}
variable (run : path.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
variable (hist : (run.program.stage i c).Index e)
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B)
variable {d d' : ℕ} (oldRoom : V i.val ≤ 2^d) (newRoom : k*V i.val ≤ 2^d')
variable (f : Frame (Fin k × Pins R B d) (Fin k × Pins R B d'))
variable (carry : Carries (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f) (x : Fin k × Pins R B d → Bool)
variable (states : ∀ j : Fin k, (c j).val.placed.pack.layout.Site → Site)
variable (image : ∀ j, S.Image (fun z => x (j,z)) ((c j).val.names.sites.trans Fin.valEmbedding) (states j))

omit [Fintype R] [Fintype B] in
include image in
private theorem live_old (j : Fin k) (a : R) (ha : a ∈ S.rows) (enabled : x (j,.inl (a,.inl ())) = true) :
    ∃ u, owner (fun z => x (j,z)) a = ((Fin.castLEEmb oldRoom) u).val := by
  obtain ⟨v,hv⟩ := (image j).owners a ha enabled
  exact ⟨(c j).val.names.sites v,hv⟩

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Epoch Epoch.Round Shortening.StaticRows Shortening.PublicParallel Cover
open PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (i : Fin b)

local notation3 (prettyPrint := false) "Seeds" => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1))

/-- Both returned directories use this one code for every physical branch. -/
theorem directorySeed_spec (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) :
    (∀ v, ((r.directory i c q).sites v).val = (siteRows e (r.program.stage i c).input
      (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding v).val) ∧
    ∀ z, ((r.directory i c q).cables z).val =
      (r.program.stage i c).cableNumber e (r.directorySeed i).toEmbedding q z :=
  by
    have castSpec {n : ℕ} (code : Seeds ≃ Fin n) (hn : n = Fintype.card Seeds)
        (old : (∀ v, ((r.directory i c q).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) code.toEmbedding v).val) ∧
          ∀ z, ((r.directory i c q).cables z).val = (r.program.stage i c).cableNumber e code.toEmbedding q z) :
        (∀ v, ((r.directory i c q).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) (code.trans (finCongr hn)).toEmbedding v).val) ∧
          ∀ z, ((r.directory i c q).cables z).val =
            (r.program.stage i c).cableNumber e (code.trans (finCongr hn)).toEmbedding q z := by
      subst n
      exact old
    exact castSpec (r.seedCode i) (seedCard r i) (r.numbered i c q)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedPortSave
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicRelative Shortening.PublicParallel
open Shortening.StaticRows Shortening.CombiningStep Shortening.PublicEndpoints Packing Inherited CellAddressCircuit
open DirectoryCircuit
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {D m b k np last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
local notation3 (prettyPrint := false) "sd" => (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "seedN" => Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)))

local notation3 (prettyPrint := false) "vs" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) sd

variable {σ : Type} {C d a : ℕ} (F : Fields (V (i.val+1)) (E (i.val+1)) np C d a w σ)
    (ports : Port k P (i.val+1) ↪ Fin np) {x : σ → Bool}

/-- The true named result rows are precisely the arithmetic rows of the
preselected code at the static site and cable capacities. -/
theorem resultFieldRows (sv : V (i.val+1) = siteCapacity e (k*V i.val) seedN)
    (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN)
    (raw : Views.EndpointData ((st).result e q).pack.layout F (dir).sites (dir).cables ports x) :
    Views.EndpointData ((st).result e q).pack.layout (F.castRect sv se) vs (r.resultCableRows i c q) ports x := by
  have ids := r.directorySeed_spec i c q
  exact raw.castRect F ports sv se ids.1 ids.2

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkReceipt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Epoch Epoch.Round Cover PackedHistoryCircuit.Normalized
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicEndpoints NamedKernel Physical
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
variable (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)

local notation3 (prettyPrint := false) "child" => fun z : Fin k × src.StatePins last high V E w i.val => (c z.1).val.words z.2
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "actual" => NamedReceipt.word st (r.fits i c) q
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim child actual) ∘ Sum.inl

/-- The raw physical node and the normalized named machine give the same
saved bits when each is run on its actual encoding of this histogram. -/
theorem geometry_words : geom = (r.program.advance i c q).val.words := by
  let g := (r.program.codec r.fits).word i.val i.isLt c q
  let pin := pinEquiv (I := Cube D) (B := fun i => (src.pattern i).bins.Bin)
    (depth := src.asPath.depth last high) (e := e) (fun _ => w) i
  have hword : g ∘ pin = actual := word_at_pin (B := fun i => (src.pattern i).bins.Bin)
    (lev := src.asPath.depth last high) (w := fun _ => w) i st (r.fits i c) q
  have heval := scheduled_eval (nodes i) pin id child g
  rw [hword] at heval
  have h := r.correct.next i.val i.isLt c (fun j => (c j).val.words) g q (fun _ => rfl) rfl
  change ((scheduled (nodes i) pin id).eval (Sum.elim child g) ∘ Sum.inl) = _ at h
  exact (funext fun z => (congrFun heval (.inl z)).symm).trans h

omit [NeZero D] [Field K] in
private theorem reads_saved {Q B : Type} {bs : Q → ℕ} {lev s t : ℕ}
    (p saved : PlacedPack D Q bs K (Cube D) lev) (dir : Directory p s t) (ns : Directory saved s t)
    (eq : saved = p.dense dir.cables) (ids : HEq ns dir.dense) {x : Inputs B s t w w → Bool}
    (ready : PublicEndpoints.Represents saved.pack.layout ns.sites ns.cables ns.dummy x) :
    PublicEndpoints.Represents (p.dense dir.cables).pack.layout dir.dense.sites dir.dense.cables dir.dummy x := by
  subst saved
  cases eq_of_heq ids
  exact ready

/-- The saved endpoint bits consumed by the work scan satisfy the real
padded directory on this very selected physical node output. -/
theorem geometry_endpoints :
    let dir := r.directory i c q
    PublicEndpoints.Represents (((st).result e q).dense dir.cables).pack.layout dir.dense.sites dir.dense.cables dir.dummy
      ((geom ∘ Sum.inr) ∘ Sum.inr) := by
  intro dir
  rw [r.geometry_words i c q]
  let result := r.program.advance i c q
  exact reads_saved ((st).result e q) result.val.placed dir result.val.names (r.stored i c q) (r.saved_names i c q)
    result.property.reads.geometry.names

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening Shortening.Adaptive
open scoped Classical

/-- Repeating argument headers preserves their physical width and all holes. -/
theorem PortTable.Widths.parallel {P : Type} {p : PortTable P} {bits : P → ℕ} {w : ℕ} (h : p.Widths bits w)
    (k V : ℕ) : (p.parallel k V).Widths (fun a => bits a.2) w := by
  constructor
  · rintro ⟨i,a⟩
    change p.fields.width ((finProdFinEquiv.symm (finProdFinEquiv (i,p.row a))).2) = bits a
    simpa only [Equiv.symm_apply_apply] using h.live a
  · intro i hi
    obtain ⟨⟨j,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hv : r ∉ Set.range p.row := by rintro ⟨a,rfl⟩; exact hi ⟨(j,a),rfl⟩
    change p.fields.width ((finProdFinEquiv.symm (finProdFinEquiv (j,r))).2) = 0
    simpa only [Equiv.symm_apply_apply] using h.holes r hv
  · exact fun i => h.fit (finProdFinEquiv.symm i).2

/-- All nested width words are therefore known before a child or branch is selected. -/
theorem PortTable.Widths.path {P : Type} {p : PortTable P} {bits : P → ℕ} {w : ℕ} (h : p.Widths bits w)
    (k : ℕ) (V : ℕ → ℕ) (n : ℕ) : (p.path k V n).Widths (width bits k n) w := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.parallel k (V n)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenOldPorts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Cover Crossing Shortening Shortening.PublicParallel PackedHistoryCircuit.Normalized
open scoped Classical

variable {D k V np lev w : ℕ} {P I K : Type} [Fintype I] {bits : P → ℕ}
    (children : Fin k → PlacedPack D P bits K I lev) (sites : ∀ j,(children j).pack.layout.Site ↪ Fin V)
    (port : P ↪ Fin np) (header : Ports np)

/-- Every original argument occupies its fixed parallel port slot. Its physical
host is the child's host displaced by the full child site rectangle. -/
theorem Ports.raw_parallel (old : ∀ j,header.Reads (children j).pack.layout (sites j) port)
    (width : (PortTable.mk np port header).Widths bits w) :
    (header.parallel k V).Reads (raw children).layout (parallelName sites) (Parallel.portRows k port) := by
  have full := width.parallel k V
  refine ⟨?_,full.live,full.holes⟩
  rintro ⟨j,p⟩
  change (finProdFinEquiv.symm (finProdFinEquiv (j,port p))).1.val*V+
    header.host (finProdFinEquiv.symm (finProdFinEquiv (j,port p))).2 =
      (parallelName sites ⟨j,(children j).pack.layout.attach p⟩).val
  rw [finProdFinEquiv.symm_apply_apply,(old j).attach]
  change _+_ = _+V*j.val
  ac_rfl

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeSave
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Shortening Shortening.Adaptive Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Epoch Epoch.Round Diagonal.ExternalSew Diagonal.CellEntries
open VPVNP.VerifierNetwork (Frame)

open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000

variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {last high : ℕ}
variable {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type*}
variable {keep : ∀ t, path.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, path.Node last high V E w k i}
variable (run : path.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
variable (hist : (run.program.stage i c).Index e)
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B)
variable {d d' : ℕ} (oldRoom : V i.val ≤ 2^d) (newRoom : k*V i.val ≤ 2^d')
variable (f : Frame (Fin k × Pins R B d) (Fin k × Pins R B d'))
variable (carry : Carries (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f) (x : Fin k × Pins R B d → Bool)
variable (states : ∀ j : Fin k, (c j).val.placed.pack.layout.Site → Site)
variable (image : ∀ j, S.Image (fun z => x (j,z)) ((c j).val.names.sites.trans Fin.valEmbedding) (states j))

local notation3 (prettyPrint := false) "dir" => run.directory i c hist

include carry image in
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The carried child tape is a complete old-row section in the very same
physical directory used to save the chosen histogram. -/
theorem carried_section :
    (S.parallel k).Section ((f.eval x) ∘ parallelPin) ((dir).sites.trans Fin.valEmbedding)
      (fun v => v.elim (fun z => (states z.1 z.2).rows) (fun _ => [])) := by
  have old := OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.live_old i c S oldRoom x states image
  constructor
  · rintro ⟨j,a⟩ hrow alive
    have ha : a ∈ S.rows := by
      change (j,a) ∈ (List.finRange k).flatMap (fun t => S.rows.map (t,·)) at hrow
      obtain ⟨t,_,hm⟩ := List.mem_flatMap.mp hrow
      obtain ⟨u,ha,hz⟩ := List.mem_map.mp hm
      have hu : u = a := congrArg Prod.snd hz
      exact hu ▸ ha
    have present : x (j,.inl (a,.inl ())) = true := (carry.active x j a) ▸ alive
    obtain ⟨v,hv⟩ := (image j).owners a ha present
    have he := carry.owner x j a ((c j).val.names.sites v) hv
    exact ⟨.inl ⟨j,v⟩,he.trans (SourcePath.NamedRun.retained_sites path last high V E w cap keep hk run i c hist ⟨j,v⟩).symm⟩
  · rintro (⟨j,v⟩|⟨a,v⟩)
    · rw [S.parallel_at]
      change _ = ((states j v).rows.map marked)
      have key := SourcePath.NamedRun.retained_sites path last high V E w cap keep hk run i c hist ⟨j,v⟩
      change ((dir).sites (.inl ⟨j,v⟩)).val = ((Fin.castLEEmb newRoom) (flat j ((c j).val.names.sites v))).val at key
      rw [show ((dir).sites.trans Fin.valEmbedding) (.inl ⟨j,v⟩) = _ from key,
        parallel_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x old]
      exact (image j).records v
    · rw [S.parallel_at]
      change _ = []
      apply fresh_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x old
      obtain ⟨_,seed,names⟩ := run.site_numbers i c
      intro j u
      change (flat j u).val ≠ ((dir).sites (.inr ⟨a,v⟩)).val
      rw [names]
      have bound : k*V i.val ≤
          ((siteRows e (run.program.stage i c).input (parallelName fun j => (c j).val.names.sites)
            seed.toEmbedding) (.inr ⟨a,v⟩)).val := Nat.le_add_right _ _
      exact Nat.ne_of_lt ((flat j u).isLt.trans_le bound)

section Dense

variable {Q : Type} {widths : Q → ℕ} {D' lev nSite nEdge : ℕ} {K' : Type}
    {fin fin' : Fintype Q} {d₀ : ℕ} (before after : PlacedPack D' Q widths K' (Cube D') lev)
    (source : Directory before nSite nEdge) (saved : Directory after nSite nEdge)
    (st : after = before.dense source.cables) (names : HEq saved source.dense)
    (programs : @Site.Programs D' Q fin widths before.pack.layout) (bits₀ : Pins R B d₀ → Bool)

omit [Fintype R] [Fintype B] in
include names in
/-- After the stable cable sort, the saved host has the same public row fields and
the exact program transported by the concrete private history recursion. -/
theorem dense_image (h : S.Image bits₀ (source.sites.trans Fin.valEmbedding) (fun v => (programs v).program)) :
    S.Image bits₀ (saved.sites.trans Fin.valEmbedding)
      (fun v => (carryPrivatePrograms before after source.cables st (fin' := fin') programs v).program) := by
  subst after
  cases eq_of_heq names
  exact h

end Dense

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedCarry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open VPVNP.VerifierNetwork
open scoped Classical

variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] {k s d w : ℕ}
    (oldRoom : s ≤ 2^d) (newRoom : k*s ≤ 2^w) (childPin : Fin k × Pins R B d → σ)

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing Packing.Inherited Inherited.FrozenTape
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m b k last high w d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
    {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : Schema R B)
    (oldRoom : V i.val ≤ 2^d)
    (physicalFit : siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))) ≤ 2^w)
    (childPin : Fin k × Pins R B d → σ) (x : σ → Bool)
    (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)

local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "seed" => (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "site₁" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) seed

include q in
set_option backward.isDefEq.respectTransparency false in
/-- Every carried row is the row of the genuine old child at the address of
the saved physical directory. The fresh sites receive empty carried sections.
The circuit and its size bound are uniform in both child choices and histogram. -/
theorem carried_tape
    (image : ∀ j : Fin k, S.Image (fun pin => x (childPin (j,pin))) ((c j).val.names.sites.trans Fin.valEmbedding)
      (fun v => (old j v).program)) :
    let newRoom := (Nat.le_add_right _ _).trans physicalFit
    (S.parallel k).Section ((carryFrame oldRoom newRoom childPin).eval x)
      ((site₁).trans ((Fin.castLEEmb physicalFit).trans Fin.valEmbedding))
      (carriedRows e (st).input (fun z => (old z.1 z.2).program)) := by
  intro newRoom
  let pass := exists_carry (Row := R) (Payload := B) (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom)
  let frame := pass.choose
  have h := carried_section r i c q S oldRoom newRoom frame pass.choose_spec.2 (x ∘ childPin)
    (fun j v => (old j v).program) image
  have bitsEq : (carryFrame oldRoom newRoom childPin).eval x = (frame.eval (x ∘ childPin)) ∘ parallelPin := by
    funext z
    simp only [carryFrame,parallelFramePins,Frame.select_eval,Frame.subst_eval,Function.comp_apply]
    exact congrArg (fun y => frame.eval y (parallelPin z)) (funext fun _ => Frame.initial_eval _ _ _)
  have keyEq : ((r.directory i c q).sites.trans Fin.valEmbedding) =
      ((site₁).trans ((Fin.castLEEmb physicalFit).trans Fin.valEmbedding)) := by
    apply DFunLike.ext
    exact (r.directorySeed_spec i c q).1
  rw [bitsEq,← keyEq]
  exact h

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedInstall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows DirectoryCircuit
open Shortening.CombiningStep PackedHistoryCircuit.Normalized
open scoped Classical

variable {D m : ℕ} [NeZero D] {K P A : Type} [Field K] [Fintype P] [Fintype A]
    {bits : P → ℕ} (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {s s' n n' old np d : ℕ} (site : (output e p bin perm positive first q).layout.Site ↪ Fin s)
    (site' : (output e p bin perm positive first q).layout.Site ↪ Fin s')
    (edge : (output e p bin perm positive first q).layout.Edge ↪ Fin n)
    (edge' : (output e p bin perm positive first q).layout.Edge ↪ Fin n')
    (original : p.layout.Edge ↪ Fin old) (port : P ↪ Fin np) (seedName : A → ℕ) (position : e.Entry → ℕ)
    (state : p.layout.Site → Site) {R B : Type*} (S : Schema R B) (x : Pins R B d → Bool)

/-- Equality of numeric names and of their public capacities transports every
row and each site's program across the two physical rectangle casts. -/
theorem round_image_cast (hs : s = s') (hn : n = n') (vs : ∀ v,(site v).val=(site' v).val)
    (ve : ∀ z,(edge z).val=(edge' z).val)
    (h : S.Image x (site.trans Fin.valEmbedding)
      (roundSites e p bin perm positive first q seedName position site edge port state
        (fun v => Layer.orderedCuts p original port v e bin perm seedName positive first q edge))) :
    S.Image x (site'.trans Fin.valEmbedding)
      (roundSites e p bin perm positive first q seedName position site' edge' port state
        (fun v => Layer.orderedCuts p original port v e bin perm seedName positive first q edge')) := by
  subst s'; subst n'
  have siteEq : site = site' := DFunLike.ext _ _ fun v => Fin.ext (vs v)
  have edgeEq : edge = edge' := DFunLike.ext _ _ fun z => Fin.ext (ve z)
  simpa only [siteEq,edgeEq] using h

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing.DirectoryCircuit Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (port : P ↪ Fin np)
    (names : ∀ i : Fin b, Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)) → ℕ)
    (position : e.Entry → ℕ) (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
    {R B : Type*} (S : Schema R B) {d : ℕ} (out : FrozenTape.Pins R B d → Bool)

local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
local notation3 (prettyPrint := false) "seed" => (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "source" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "priorID" => CutCircuit.denseRows (source).layout (st).slot
local notation3 (prettyPrint := false) "port₁" => Parallel.nestedPorts k port (i.val+1)
local notation3 (prettyPrint := false) "site₁" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) seed
local notation3 (prettyPrint := false) "edge₁" => outputRows e (st).input (st).label (st).perm (st).orient (0,false) q priorID seed

set_option backward.isDefEq.respectTransparency false in
/-- On the attained histogram, the concrete node image is the full image of the
actual saved private programs. This uses both real directory-number equations
from the same seed choice, and the named run's exact second dense sort. -/
theorem installed_tape
    (sRect : V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))))
    (eRect : E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))))
    (himg : S.Image out ((site₁).trans Fin.valEmbedding)
      (roundSites e (st).input (st).label (st).perm (st).orient (0,false) q (names i) position site₁ edge₁ port₁
        (fun z => (old z.1 z.2).program)
        (fun v => Layer.orderedCuts (st).input priorID port₁ v e (st).label (st).perm (names i) (st).orient (0,false) q edge₁))) :
    S.Image out ((r.program.advance i c q).val.names.sites.trans Fin.valEmbedding)
      (fun v => (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows port names) position i c q old v).program) := by
  have physical := r.directorySeed_spec i c q
  have rowCount : (st).rowCount = k*E i.val := (r.installed i c).capacity
  have he : edgeCapacity e (st).rowCount (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))) = E (i.val+1) := by rw [rowCount]; exact eRect.symm
  have saved := FrozenTape.round_image_cast e (st).input (st).label (st).perm (st).orient (0,false) q site₁
    (dir).sites edge₁ (dir).cables priorID port₁ (names i) position (fun z => (old z.1 z.2).program) S out
    sRect.symm he (fun v => (physical.1 v).symm) (fun z => (physical.2 z).symm) himg
  let programs := (st).privatePrograms e q old (dir).sites (dir).cables port₁ (names i) position
  have actual : S.Image out ((dir).sites.trans Fin.valEmbedding) (fun v => (programs v).program) := by
    have same := funext ((st).privatePrograms_program e q old (dir).sites (dir).cables port₁ (names i) position)
    rw [show (fun v => (programs v).program) = _ from same]
    exact saved
  exact FrozenTape.dense_image S ((st).result e q) (r.program.advance i c q).val.placed dir
    (r.program.advance i c q).val.names (r.stored i c q) (r.saved_names i c q) programs out actual

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedReady
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening Shortening.StaticRows DirectoryCircuit

variable {D m rows V seeds n' b w : ℕ} {K : Type*} [Field K] {P A σ : Type} {bits : P → ℕ}
    (e : PaidIdentity K D m) (pop : PublicPopulation.Pins (Fin rows) σ b w) (col : Columns σ rows D w)
    (code : A ↪ Fin (2^b)) (seed : A ≃ Fin seeds) (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (orient : p.layout.Edge → Bool)
    (sites : p.layout.Site ↪ Fin V) (slot : p.layout.Edge ↪ Fin rows) (x : σ → Bool)

/-- Changing only the type-level seed count keeps all actual measured fields,
including the pointer to the chosen dummy site at every vacant candidate. -/
theorem ready_reseed (h : seeds = n')
    (source : ∃ dummy, Ready e pop col code seed p bin orient sites slot dummy x) :
    ∃ dummy, Ready e pop col code (seed.trans (finCongr h)) p bin orient sites slot dummy x := by
  cases h
  exact source

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows Shortening.PublicDenseReceipt
open Epoch Epoch.Round Packing.DirectoryCircuit Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000

variable {D m b k last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    {σ : Type} (select : (r.operands i).Pin → σ) (x : σ → Bool)

local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "source" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × path.StatePins last high V E w i.val => (c z.1).val.words z.2)

set_option backward.isDefEq.respectTransparency false in
/-- The retained selected rows are ready for the literal shared source, using
the same stage-wide seed ordering as the public work and tape circuits. -/
theorem frozen_ready (read : x ∘ select = (O).frame.eval words) :
    (st).perm = (O).perm ∧ ∃ dummy,
      Ready e (mapPins select (O).pop) (mapColumns select (O).col) (O).code (r.directorySeed i)
        source (st).bin (st).positive site slot dummy x := by
  have stage := r.operand_read i c
  refine ⟨stage.1,?_⟩
  have sizes : r.seedCount i = Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
      (path.asPath.depth last high (i.val+1))) := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (r.seedCode i)).symm
  have sr := ready_reseed e (O).pop (O).col (O).code (r.seedCode i) source (st).bin (st).positive
    site (parallelName fun j => (c j).val.names.cables) ((O).frame.eval words) sizes stage.2
  have ids : parallelName (fun j => (c j).val.names.cables) = slot :=
    DFunLike.ext _ _ fun z => Fin.ext ((r.installed i c).slots z).symm
  rw [ids,← read] at sr
  obtain ⟨dummy,ready⟩ := sr
  exact ⟨dummy,ready_map e select (O).pop (O).col (O).code (r.directorySeed i) source (st).bin (st).positive
    site slot dummy x ready⟩

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenFixedInstall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing.DirectoryCircuit Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (port : P ↪ Fin np)
    (names : ∀ i : Fin b, Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)) → ℕ)
    (position : e.Entry → ℕ) (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
    {R B : Type*} (S : Schema R B) {d : ℕ} (out : FrozenTape.Pins R B d → Bool)

local notation3 (prettyPrint := false) "A" => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "oldID" => CutCircuit.denseRows (raw (fun j => (c j).val.placed)).layout (st).slot
local notation3 (prettyPrint := false) "site" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "port₁" => Parallel.nestedPorts k port (i.val+1)
local notation3 (prettyPrint := false) "edge" => outputRows e (st).input (st).label (st).perm (st).orient (0,false) q oldID (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "physical" => r.resultCableRows i c q

set_option backward.isDefEq.respectTransparency false in
/-- The one physical kernel may use the fixed edge capacity throughout. Its site
and cable numbers still install the true saved private programs. -/
theorem fixed_installed_tape (sv : V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card A))
    (se : E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card A))
    (img : S.Image out ((site).trans Fin.valEmbedding)
      (roundSites e (st).input (st).label (st).perm (st).orient (0,false) q (names i) position site physical port₁
        (fun z => (old z.1 z.2).program)
        (fun v => Layer.orderedCuts (st).input oldID port₁ v e (st).label (st).perm (names i) (st).orient (0,false) q physical))) :
    S.Image out ((r.program.advance i c q).val.names.sites.trans Fin.valEmbedding)
      (fun v => (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows port names) position i c q old v).program) := by
  apply r.installed_tape i c q port names position old S out sv se
  exact round_image_cast e (st).input (st).label (st).perm (st).orient (0,false) q site site physical edge
    oldID port₁ (names i) position (fun z => (old z.1 z.2).program) S out rfl
    (congrArg (fun z => edgeCapacity e z (Fintype.card A)) (r.installed i c).capacity.symm)
    (fun _ => rfl) (fun _ => rfl) img

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedResultFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open CellAddressCircuit Shortening.PublicEndpoints PackedHistoryCircuit.TerminalCells

/-- Each successor site key is its actual row ordinal in the frozen
rectangle, also after pin selection and capacity transport. -/
theorem Ports.sharedResultSite {np v e v' e' w : ℕ} {B σ τ : Type*}
    (header : Ports np) (fit : v ≤ 2^w) (pin : Inputs B v e w w → σ)
    (sv : v = v') (se : e = e') (select : σ ⊕ Bool → τ) (i : Fin v') :
    ((header.sharedResultFields fit pin sv se select).sites i).val = i.val :=
  (endpointFields fit pin header.host header.width).castRect_site sv se i

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicRelative Shortening.PublicParallel
open Shortening.StaticRows Shortening.CombiningStep Shortening.PublicEndpoints Packing Inherited CellAddressCircuit
open DirectoryCircuit Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {D m b k np last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
variable (header : WorkWords.Ports np) (port : Port k P i.val ↪ Fin np)
    (oldReads : ∀ j, header.Reads (c j).val.placed.pack.layout (c j).val.names.sites port)
    (small : (WorkWords.PortTable.mk _ port header).Widths (Shortening.Adaptive.width bits k i.val) w)
local notation3 (prettyPrint := false) "next" => header.parallel k (V i.val)
local notation3 (prettyPrint := false) "portRows" => Parallel.portRows k port
local notation3 (prettyPrint := false) "child" => fun z : Fin k × path.StatePins last high V E w i.val => (c z.1).val.words z.2
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim child (NamedReceipt.word st (r.fits i c) q)) ∘ Sum.inl

include oldReads small in
/-- The literal output of the selected geometry node supplies all seven
endpoint columns on its original combining result. -/
theorem rawResultPortEndpoints (fit : V (i.val+1) ≤ 2^w) :
    let pin := fun z : Inputs (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D))
      (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
      (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : path.StatePins last high V E w (i.val+1))
    Views.EndpointData ((st).result e q).pack.layout
      (TerminalCells.endpointFields fit pin (next).host (next).width) (dir).sites (dir).cables portRows
      ((constants _).eval geom) := by
  intro pin
  let result := (st).result e q
  let saved := result.dense (dir).cables
  let n := (dir).dense
  have hw := small.parallel k (V i.val)
  have portRead : (next).Reads saved.pack.layout n.sites portRows := by
    refine ⟨?_,hw.live,hw.holes⟩
    rintro ⟨j,z⟩
    have pair := finProdFinEquiv.symm_apply_apply (j,port z)
    have prior := NamedRun.retained_sites path last high V E w cap keep hk r i c q ⟨j,(c j).val.placed.pack.layout.attach z⟩
    change (finProdFinEquiv.symm (finProdFinEquiv (j,port z))).1.val * V i.val +
      header.host (finProdFinEquiv.symm (finProdFinEquiv (j,port z))).2 =
      ((dir).sites (.inl ⟨j,(c j).val.placed.pack.layout.attach z⟩)).val
    rw [pair,(oldReads j).attach,prior]
    change j.val * V i.val + _ = _ + V i.val * j.val
    ac_rfl
  let fields := TerminalCells.endpointFields fit pin (next).host (next).width
  have endpoints := TerminalCells.named_endpoints fit pin (next).host (next).width saved.pack.layout n.sites n.cables
    (dir).dummy portRows geom (r.geometry_endpoints i c q) portRead.attach portRead.size hw.fit portRead.hole
  exact Views.EndpointData.of_named_save result saved dir n fields portRows rfl HEq.rfl endpoints

local notation3 (prettyPrint := false) "seedN" => Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)))
local notation3 (prettyPrint := false) "site" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding

include oldReads small in
/-- The selected successor fields in the combined source represent every
original output endpoint at its actual static arithmetic name. -/
theorem sharedResultEndpoints (fit : V (i.val+1) ≤ 2^w)
    (sv : V (i.val+1) = siteCapacity e (k*V i.val) seedN)
    (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN) {τ : Type}
    (select : (path.StatePins last high V E w (i.val+1) ⊕ Bool) → τ) (y : τ → Bool) (wires : y ∘ select = (constants _).eval geom) :
    let pin := fun z : Inputs (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D))
      (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
      (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : path.StatePins last high V E w (i.val+1))
    Views.EndpointData ((st).result e q).pack.layout ((next).sharedResultFields (w := w) (v := V (i.val+1)) (e := E (i.val+1)) fit pin sv se select)
      site (r.resultCableRows i c q) portRows y := by
  intro pin
  have nativeEnds := r.rawResultPortEndpoints i c q header port oldReads small fit
  let F := TerminalCells.endpointFields fit pin (next).host (next).width
  have sized := r.resultFieldRows i c q F portRows sv se nativeEnds
  exact Views.EndpointData.mapPins (F.castRect sv se) portRows select y wires sized

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedResultPresence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicRelative Shortening.PublicParallel
open Shortening.StaticRows Shortening.CombiningStep Shortening.PublicEndpoints Packing Inherited CellAddressCircuit
open DirectoryCircuit Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {D m b k np last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
local notation3 (prettyPrint := false) "child" => fun z : Fin k × path.StatePins last high V E w i.val => (c z.1).val.words z.2
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim child (NamedReceipt.word st (r.fits i c) q)) ∘ Sum.inl

local notation3 (prettyPrint := false) "seedN" => Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)))

private theorem original_range {D s a lev : ℕ} {P K : Type} {bits : P → ℕ}
    (p saved : PlacedPack D P bits K (Cube D) lev) (rows : Directory p s a) (names : Directory saved s a)
    (stored : saved = p.dense rows.cables) (hn : HEq names rows.dense) :
    Set.range names.cables = Set.range rows.cables := by
  subst saved
  cases eq_of_heq hn
  exact densePublicRows_range p.pack.layout rows.cables

/-- The real presence output of the physical serializer distinguishes every
occupied arithmetic row, including live cables of width zero. -/
theorem resultOccupied (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN) (a : Fin (edgeCapacity e (k*E i.val) seedN)) :
    (geom) (Sum.inl (Fin.cast se.symm a) : path.StatePins last high V E w (i.val+1)) = true ↔ a ∈ Set.range (r.resultCableRows i c q) := by
  let row := Fin.cast se.symm a
  let saved := r.program.advance i c q
  let pin : path.StatePins last high V E w (i.val+1) := Sum.inl row
  have hw : (geom) pin = saved.val.words pin := congrFun (r.geometry_words i c q) pin
  have oldRange := original_range ((st).result e q) saved.val.placed dir saved.val.names
    (r.stored i c q) (r.saved_names i c q)
  change (geom) pin = true ↔ _
  rw [hw,saved.property.reads.present row,oldRange]
  have ids := (r.directorySeed_spec i c q).2
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,Fin.ext ((ids z).symm.trans (congrArg Fin.val hz))⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,Fin.ext (ids z)⟩

/-- The public occupancy selector in the same common frame names the exact
image of the unsorted successor cables. -/
theorem sharedResultOccupied (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN) {τ : Type}
    (select : (path.StatePins last high V E w (i.val+1) ⊕ Bool) → τ) (y : τ → Bool) (wires : y ∘ select = (constants _).eval geom)
    (a : Fin (edgeCapacity e (k*E i.val) seedN)) :
    y (select (.inl (Sum.inl (Fin.cast se.symm a) : path.StatePins last high V E w (i.val+1)))) = true ↔ a ∈ Set.range (r.resultCableRows i c q) := by
  let pin : path.StatePins last high V E w (i.val+1) := Sum.inl (Fin.cast se.symm a)
  have val := congrFun wires (Sum.inl pin)
  change y (select (Sum.inl pin)) = true ↔ _
  simp only [Function.comp_apply,constants_eval,Sum.elim_inl] at val
  exact (congrArg (· = true) val).to_iff.trans (r.resultOccupied i c q se a)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNodeEnumeration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.SeedIntervals StaticRows DirectoryCircuit CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D m n s old np C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K]
    {e : PaidIdentity K D m} {first : Fin D × Bool} {hm : 0 < m}
    {A : Type} {left right : Fintype A} {seed : A ↪ Fin n}
    {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] {S : Schema R B}
    {carried : Frame σ (Pins R B d')} {oldF : Fields s old np C d k w σ}
    {newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ}
    {cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)}
    {work extent : Fin s → Fin w → σ} {before : Fin old → σ} {used : Fin np → Bool}
    {after : Fin (edgeCapacity e old n) → σ} {x : σ → Bool} {V : Type*} {key : V ↪ ℕ} {states : V → Site}

/-- The numerical rows and chronological order of the native node agree
when the same count gates are viewed with either seed enumeration. -/
theorem image_enumeration {l : CountFrame (σ := σ) left e.count w} {r : CountFrame (σ := σ) right e.count w}
    (counts : HEq l r)
    (image : letI := left
      (schema e first (A := A) S old np w).Image
        ((frame e first hm seed carried oldF newF cut l work extent before used after).eval x) key states) :
    letI := right
    (schema e first (A := A) S old np w).Image
      ((frame e first hm seed carried oldF newF cut r work extent before used after).eval x) key states := by
  have same : left = right := Subsingleton.elim _ _
  subst right
  cases counts
  exact image

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedPortHeaders
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.Adaptive Diagonal.ExternalSew.RowTrace
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical

variable {P : Type} {np : ℕ} (p : Ports np) (leaf : P ↪ Fin np) (k : ℕ) (V : ℕ → ℕ)

/-- The work compiler and the private tape emitter enumerate identical slots. -/
theorem Ports.nested_table (j : ℕ) :
    (PortTable.mk np leaf p).path k V j =
      ⟨Parallel.nestedCapacity k np j,Parallel.nestedPorts k leaf j,p.nested k V j⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [PortTable.path,ih]; rfl

/-- The occupied port widths, hole widths and width-word fits all propagate
through a path of the actual nested private-program rows. -/
theorem Ports.nested_widths {bits : P → ℕ} {w : ℕ}
    (small : (PortTable.mk np leaf p).Widths bits w) (j : ℕ) :
    (PortTable.mk _ (Parallel.nestedPorts k leaf j) (p.nested k V j)).Widths (Shortening.Adaptive.width bits k j) w := by
  rw [← p.nested_table leaf k V]
  exact small.path k V j

open Crossing Epoch Epoch.Round Cover Packing
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
variable (S : SiteSchedule e) (start : ℕ)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenOldFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.OldFields

open Crossing Shortening DirectoryCircuit ParseBatchSort CellAddressCircuit VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {D m rows sites np b w : ℕ} {σ : Type*} [Fintype σ]
    (pop : PublicPopulation.Pins (Fin rows) σ b w) (col : Columns σ rows D w)

/-- The original selected fields keep their wire identities. -/
theorem original (x : σ → Bool) (v : σ) : (frame pop col).eval x (.inl v) = x v := by simp [frame]

/-- Both constant values are shared by the old and the new virtual fields. -/
theorem literal (x : σ → Bool) (b : Bool) : (frame pop col).eval x (.inr (.inr b)) = b := by
  simp [frame,expr,StatementCircuit.Expr.eval]

/-- The width of a vacant row is always zero, and an occupied row reads the selected population field. -/
theorem masked (x : σ → Bool) (r : Fin rows) (j : Fin w) :
    (frame pop col).eval x (.inr (.inl (r,j))) = (x (col.occupied r) && x (pop.width r j)) := by
  simp [frame,expr,StatementCircuit.Expr.eval]

variable (fit : sites ≤ 2^w) (host width : Fin np → ℕ)

variable [NeZero D] {K P A : Type} [Field K] [Fintype P] [Fintype A] {bits : P → ℕ} {n : ℕ}
    (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (positive : p.layout.Edge → Bool) (code : A ↪ Fin (2^b)) (seed : A ≃ Fin n)
    (site : p.layout.Site ↪ Fin sites) (slot : p.layout.Edge ↪ Fin rows) (port : P ↪ Fin np)
    (dummy : Fin (StaticRows.edgeCapacity e rows n) → StaticRows.SiteShape e (densePack p slot) A)

omit [NeZero D] [Fintype P] [Fintype A] in
/-- Every real endpoint, including every original grouped port, and every
unused physical width are represented in the old virtual incidence frame. -/
theorem represented (x : σ → Bool) (ready : Ready e pop col code seed p bin positive site slot dummy x)
    (attach : ∀ a,host (port a) = (site (p.layout.attach a)).val) (sizes : ∀ a,width (port a) = bits a)
    (fits : ∀ i,width i < 2^w) (holes : ∀ i,i ∉ Set.range port → width i = 0) :
    Views.EndpointData p.layout (fields col fit host width) site slot port ((frame pop col).eval x) := by
  constructor
  · intro z
    simpa only [fields,Function.comp_def,original,Fin.castLEEmb_apply,Fin.val_castLE] using (ready.endpoints z).1
  · intro z
    simpa only [fields,Function.comp_def,original,Fin.castLEEmb_apply,Fin.val_castLE] using (ready.endpoints z).2
  · intro a
    simp only [fields,Function.comp_def,literal,ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [attach,Nat.mod_eq_of_lt ((site (p.layout.attach a)).isLt.trans_le fit)]
  · intro z
    have live := (ready.occupied (slot z)).2 ⟨z,rfl⟩
    simpa only [fields,Function.comp_def,masked,live,Bool.true_and] using ready.widths z
  · intro a
    simp only [fields,Function.comp_def,literal,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),sizes]
  · intro i hi
    have gone : x (col.occupied i) = false := Bool.eq_false_iff.mpr fun on => hi ((ready.occupied i).1 on)
    simp only [fields,Function.comp_def,masked,gone,Bool.false_and]
    exact OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value w
  · intro i hi
    simp only [fields,Function.comp_def,literal,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),holes i hi]

end Packing.Inherited.FrozenTape.OldFields

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSharedNode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Shared

open Crossing Shortening Shortening.PublicDenseReceipt Shortening.SeedIntervals Shortening.StaticRows
open DirectoryCircuit CellAddressCircuit PackedHistoryCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D rows w : ℕ} {Input MeasuredInput A Widths : Type}
    [Fintype Input] [Fintype MeasuredInput] [Fintype Widths] (O : Operands MeasuredInput A D rows w)
    (fromGeo : MeasuredInput → Input) (next : Frame Input (Widths ⊕ Unit))

theorem source_input (x : Input → Bool) (z : Input) :
    (source O fromGeo next).eval x (input z) = x z := by
  simp only [source,input,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inl]

theorem source_selected (x : Input → Bool) (z : O.Pin) :
    (source O fromGeo next).eval x (selected z) = O.frame.eval (x ∘ fromGeo) z := by
  simp only [source,selected,operand,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,
    parallelFrame_eval_inl]
  exact congrArg (fun y => O.frame.eval y z) (funext fun j => Frame.initial_eval fromGeo x j)

theorem source_widths (x : Input → Bool) (z : Widths) :
    (source O fromGeo next).eval x (widths z) = next.eval x (.inl z) := by
  simp only [source,widths,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,parallelFrame_eval_inr]

theorem source_literal (x : Input → Bool) (b : Bool) :
    (source O fromGeo next).eval x (literal b) = b := by
  simp only [source,literal,Frame.subst_eval,OldFields.literal]

variable {Tape : Type} [Fintype Tape] (emit : Frame (Context Input O.Pin Widths rows w) Tape)

theorem install_widths (x : Input → Bool) (z : Widths) :
    (install O fromGeo next emit).eval x (.inl (.inl z)) = next.eval x (.inl z) := by
  simp [install,source_widths]

theorem install_tape (x : Input → Bool) (z : Tape) :
    (install O fromGeo next emit).eval x (.inl (.inr z)) = emit.eval ((source O fromGeo next).eval x) z := by
  simp [install]

end Packing.Inherited.FrozenTape.Shared

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort Shortening.PublicParallel WorkWords VPVNP.VerifierNetwork
open scoped Classical

variable {σ : Type*} {k V w : ℕ}

/-- Every flattened public slot selects its own child, site, field and bit. -/
theorem childWidth_flat {Geo : Type} (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool)
    (i : Fin k) (z : Fin V) (bit : Fin w) :
    childWidth pin extent (flat i z) bit = pin i (.inr (z,extent,bit)) := by
  simp only [childWidth,flat,Equiv.symm_apply_apply]

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop}
variable (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np) (bound : ℕ → ℕ)
variable {σ : Type*} (x : σ → Bool)
variable (pin : Fin k → WithWidths (src.StatePins last high V E w i.val) (V i.val) w → σ)
variable (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (x ∘ pin j))
include previous

/-- On every genuine named child valuation the flat raw parallel pack has
exactly the work, extent and incoming operands required by the frozen node's
image theorem. The child geometry is the original named geometry. -/
theorem frozen_node_widths :
    let p := raw (fun j => (c j).val.placed)
    let names := parallelName (fun j => (c j).val.names.sites)
    let states (v : p.layout.Site) := (old v.1 v.2).program
    (∀ j, x ∘ pin j ∘ Sum.inl = (c j).val.words) ∧
    (∀ v : p.layout.Site, ParseBatchSort.value (x ∘ childWidth pin false (names v)) = (states v).work) ∧
    (∀ v : p.layout.Site, ParseBatchSort.value (x ∘ childWidth pin true (names v)) = (states v).size) ∧
    ∀ v : p.layout.Site,(states v).incoming = incoming p.layout v := by
  intro p names states
  refine ⟨fun j => (previous j).geometry,?_,?_,?_⟩
  · rintro ⟨j,v⟩
    have read := ((previous j).widths false).live v
    change ParseBatchSort.value (fun z => x (childWidth pin false (flat j ((c j).val.names.sites v)) z)) = _
    simpa only [childWidth_flat,assignedColumn,VPVNP.VerifierNetwork.Frame.initial_eval,Function.comp_apply,
      Bool.false_eq_true,ite_false] using read
  · rintro ⟨j,v⟩
    have read := ((previous j).widths true).live v
    change ParseBatchSort.value (fun z => x (childWidth pin true (flat j ((c j).val.names.sites v)) z)) = _
    simpa only [childWidth_flat,assignedColumn,VPVNP.VerifierNetwork.Frame.initial_eval,Function.comp_apply,
      ite_true] using read
  · rintro ⟨j,v⟩
    exact (old j v).size.trans ((Inherited.Parallel.incoming_eq (fun j => (c j).val.placed.pack.layout) j v).symm)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedEmitReadback
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open VPVNP.VerifierNetwork

variable {I Old New : Type} {fi : Fintype I} {fo : Fintype Old} [fn : Fintype New]
    (f : @Frame I Old fi fo) (wire : New → Old)

/-- Selecting the chronological format's output wires preserves the gate count. -/
@[simp] theorem keepPins_size : @Frame.size I New fi fn (keepPins f wire) = @Frame.size I Old fi fo f :=
  @Frame.select_size I Old New fi fo fn f wire

/-- The selected wire is the computed bit of the actual emitter, using its source enumeration. -/
theorem keepPins_eval (x : I → Bool) :
    @Frame.eval I New fi fn (keepPins f wire) x = (@Frame.eval I Old fi fo f x) ∘ wire :=
  funext (@Frame.select_eval I Old New fi fo fn f wire x)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w

local notation3 (prettyPrint := false) "native" i => node r i (fmt (Fin.val i)) header leaf rect edgeRect fits hm

private theorem read_cast (bound : ℕ → ℕ) (j : ℕ) (a : NamedState.Admissible (src.NamedGood last high V E w cap keep) j)
    (p : Site.Programs a.val.placed.pack.layout) {F G : Format} (same : F = G)
    (y : G.Output (geo j) (V j) w w → Bool) (read : Read header leaf bound j G a p y) :
    Read header leaf bound j F a p (y ∘ cast (congrArg (fun S : Format => S.Output (geo j) (V j) w w) same)) := by
  cases same
  exact read

variable (seeds : ∀ i : Fin b, ProgramSchemas.Seeds src last high i → ℕ) (number : e.Entry → ℕ)
variable (bound : ℕ → ℕ) (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)
variable (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
variable (y : Fin k → (ProgramSchemas.inner src last high k E np w base i.val).Output
    (src.StatePins last high V E w i.val) (V i.val) w w → Bool)
local notation3 (prettyPrint := false) "saved" => r.program.savePrivatePrograms r.saveNames
  (r.privateSiteRows leaf seeds) number i c q old
local notation3 (prettyPrint := false) "g" => (r.program.codec r.fits).word i.val i.isLt c q
local notation3 (prettyPrint := false) "localWord" => NamedReceipt.word (r.program.stage i c) (r.fits i c) q
local notation3 (prettyPrint := false) "assign" => Sum.elim (fun z : Fin k × pins i.val => y z.1 z.2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
/-- A genuine local histogram is read on the scheduled pins at exactly its
canonical count word. This transports the full physical read through the
successor-format equality. -/
theorem steps_read_of_node
    (checked : Read header leaf bound (i.val+1) (ProgramSchemas.innerRound src last high k E np w i (fmt i.val))
      (r.program.advance i c q) saved (((native i).eval (assign localWord)) ∘ Sum.inl)) :
    Read header leaf bound (i.val+1) (fmt (i.val+1)) (r.program.advance i c q) saved
      (((steps r base header leaf rect edgeRect fits hm i.val i.isLt).eval (assign g)) ∘ Sum.inl) := by
  let guess := pinEquiv (I := Cube D) (B := fun t => (src.pattern t).bins.Bin)
    (depth := src.asPath.depth last high) (e := e) (fun _ => w) i
  let same := ProgramSchemas.inner_next src last high k E np w base i
  let back := cast (congrArg (fun F : Format => F.Output (geo (i.val+1)) (V (i.val+1)) w w) same)
  have hw : g ∘ guess = localWord := word_at_pin (B := fun t => (src.pattern t).bins.Bin)
    (lev := src.asPath.depth last high) (w := fun _ => w) i (r.program.stage i c) (r.fits i c) q
  have eval := scheduled_eval (native i) guess back (fun z : Fin k × pins i.val => y z.1 z.2) g
  rw [hw] at eval
  have eqn : ((steps r base header leaf rect edgeRect fits hm i.val i.isLt).eval (assign g)) ∘ Sum.inl =
      ((native i).eval (assign localWord) ∘ Sum.inl) ∘ back := funext fun z => congrFun eval (.inl z)
  rw [eqn]
  exact read_cast header leaf bound (i.val+1) (r.program.advance i c q) saved same _ checked

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i

local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool) (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "x" => (sourceWith r i S next).eval a₀
local notation3 (prettyPrint := false) "x₀" => (Shared.front (O) basePin next).eval a₀

include previous in
/-- The projection used by the selected front reads exactly the child's certified geometric output. -/
theorem input_geometry : a₀ ∘ basePin = words := funext fun z => congrFun (previous z.1).widths.geometry z.2

include previous in
/-- The complete shared input contains the very selected population frame for these true children. -/
theorem selected_image : x ∘ Shared.selected = (O).frame.eval words := by
  have hg := input_geometry r i S header leaf c q old y bound previous
  funext z
  exact (Shared.source_selected (O) basePin next a₀ z).trans (congrArg (fun u => (O).frame.eval u z) hg)

include previous in
/-- The native pre-stage has one represented old endpoint directory. All old
holes now read as zero-width rows, including those with an arbitrary unused
population width in the measured frame. -/
theorem old_endpoints (base : (PortTable.mk np leaf header).Widths bits w) :
    Views.EndpointData (p).layout (oldFields r i S header rect fits) site slot port x := by
  have hg := input_geometry r i S header leaf c q old y bound previous
  have read : x₀ ∘ Shared.operand = (O).frame.eval words := by
    funext z
    change (Shared.front (O) basePin next).eval a₀ (.inr (.inl z)) = _
    simp only [Shared.front,Frame.withInput_eval_inr,parallelFrame_eval_inl,Frame.subst_eval]
    have h := funext fun u => Frame.initial_eval basePin a₀ u
    rw [show (Frame.initial basePin).eval a₀ = a₀ ∘ basePin from h,hg]
  obtain ⟨_,dummy,ready⟩ := r.frozen_ready i c Shared.operand x₀ read
  let oldPorts := Parallel.nestedPorts k leaf i.val
  have widths₀ := header.nested_widths leaf k V base i.val
  have before := Ports.raw_parallel (fun j => (c j).val.placed) (fun j => (c j).val.names.sites) oldPorts oldHeader
    (fun j => (previous j).widths.ports) widths₀
  have got := OldFields.represented (mapPins Shared.operand (O).pop) (mapColumns Shared.operand (O).col)
    (rawFit e (rect i) (fits i))
    (nextHeader).host (nextHeader).width e p (st).bin (st).positive (O).code (r.directorySeed i) site slot port
    dummy x₀ ready before.attach before.size (widths₀.parallel k (V i.val)).fit before.hole
  have mask : x = (OldFields.frame (mapPins Shared.operand (O).pop) (mapColumns Shared.operand (O).col)).eval x₀ := by
    funext z; exact Frame.subst_eval _ _ _ _
  rw [mask]
  exact got

include previous in
/-- On these actual inputs the selected counts give both the measured block
number and the separate multiplicity of each entry of the true histogram. -/
theorem count_words (a : A i) (u : Option (Fin e.count)) :
    value (fun j => (operands r i S hm).counts.eval x (a,u,j)) = u.elim ((st).matched a) (q a).val := by
  have read := selected_image r i S header leaf c q old y next bound previous
  obtain ⟨perm,_,ready⟩ := r.frozen_ready i c Shared.selected x read
  have mul : 0 < widthMultiplier e := by unfold widthMultiplier; omega
  have hits := (operands r i S hm).histogram (p).layout (st).bin slot x ready.population
    (fun b => (Nat.le_mul_of_pos_left _ mul).trans_lt (ready.room b))
  cases u with
  | none => simpa only [Option.elim_none,Stage.matched_eq,perm] using hits.1 a
  | some u =>
    have eqn : (fun j => (operands r i S hm).counts.eval x (a,some u,j)) =
        fun j => NamedReceipt.word (st) (r.fits i c) q (a,u,j) := by
      funext j
      exact (hits.2 a u j).trans (Shared.source_input (O) basePin next a₀ (.inr (a,u,j)))
    rw [eqn]
    exact (NamedReceipt.word_value (st) (r.fits i c) q a u).symm

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i

local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val)
    (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val)
    (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool)
    (next : Frame ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
      Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (names : ∀ j : Fin b, ProgramSchemas.Seeds path last high j → ℕ) (position : e.Entry → ℕ)
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c

local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "x" => (sourceWith r i S next).eval a₀
local notation3 (prettyPrint := false) "current" => r.program.advance i c q
local notation3 (prettyPrint := false) "pr" => r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf names)
  position i c q old
local notation3 (prettyPrint := false) "sID" => siteRows e (st).input site (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim words (NamedReceipt.word (st) (r.fits i c) q)) ∘ Sum.inl
/-- The successor's checked routed fields and the two constant references
are exactly the corresponding pins in the shared gate list. -/
theorem returned_wires (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl)) :
    x ∘ resultPin r i S = (Diagonal.ExternalSew.FieldExport.constants _).eval geom := by
  funext z
  rcases z with z|z
  · rw [Diagonal.ExternalSew.FieldExport.constants_eval]
    exact (Shared.source_widths (O) basePin next a₀ (.inl z)).trans
      ((congrFun returned.geometry z).trans (congrFun (r.geometry_words i c q).symm z))
  · rw [Diagonal.ExternalSew.FieldExport.constants_eval]
    exact Shared.source_literal (O) basePin next a₀ z

include previous in
/-- Every live cable and external port of the returned stage has its true
endpoint and width in the chosen source. Empty cable and port slots read zero. -/
theorem new_endpoints (base : (PortTable.mk np leaf header).Widths bits w)
    (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl)) :
    Views.EndpointData ((st).result e q).pack.layout (newFields r i S header rect edgeRect fits)
      sID (r.resultCableRows i c q) port x := by
  have wires := returned_wires r i S header leaf c q old y next names position bound returned
  have small := header.nested_widths leaf k V base i.val
  exact r.sharedResultEndpoints i c q oldHeader (Parallel.nestedPorts k leaf i.val)
    (fun j => (previous j).widths.ports) small (fits i) (rect i) (edgeRect i) (resultPin r i S) x wires

/-- An enabled slot is exactly one of the physical output cables before
the second dense save of the selected stage. -/
theorem new_occupied (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl))
    (a : Fin (edgeCapacity e (k*E i.val) (Fintype.card (A i)))) :
    x (newOccupied r i S edgeRect a) = true ↔ a ∈ Set.range (r.resultCableRows i c q) :=
  r.sharedResultOccupied i c q (edgeRect i) (resultPin r i S) x
    (returned_wires r i S header leaf c q old y next names position bound returned) a

/-- The actual returned owner code uses the site's scheduled numeric row. -/
theorem site_keys :
    (sID).trans ((newFields r i S header rect edgeRect fits).sites.trans Fin.valEmbedding) =
      (sID).trans Fin.valEmbedding := by
  apply DFunLike.ext
  intro v
  exact Ports.sharedResultSite ..

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

private theorem keepPins_image {I R B V : Type} {fi : Fintype I} {w : ℕ} {f₁ f₂ : Fintype (Pins R B w)}
    {raw : @Frame I (Pins R B w) fi f₁} {schema : Schema R B} {x : I → Bool} {key : V ↪ ℕ} {program : V → Site}
    (image : schema.Image (@Frame.eval I _ fi f₁ raw x) key program) :
    schema.Image (@Frame.eval I _ fi f₂ (keepPins raw (fun z => z)) x) key program := by
  rw [keepPins_eval]
  exact image

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool) (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (names : ∀ j : Fin b, ProgramSchemas.Seeds path last high j → ℕ) (position : e.Entry → ℕ)
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c

local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)

local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)

local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "x" => (sourceWith r i S next).eval a₀
local notation3 (prettyPrint := false) "current" => r.program.advance i c q
local notation3 (prettyPrint := false) "pr" => r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf names)
  position i c q old
local notation3 (prettyPrint := false) "result" => nodeWith r i S header leaf rect edgeRect fits hm next
local notation3 (prettyPrint := false) "format₁" => ProgramSchemas.innerRound path last high k E np w i S
local notation3 (prettyPrint := false) "sID" => siteRows e (st).input site (r.directorySeed i).toEmbedding

local notation3 (prettyPrint := false) "factor" => (path.pattern i).record
local notation3 (prettyPrint := false) "T" => bound i.val
local notation3 (prettyPrint := false) "M" => InheritedBank.loadMultiplier e*factor*k*T
local notation3 (prettyPrint := false) "U" => (measured_population_cap (I := Cube D) (B := (path.pattern i).bins.Bin) e H).choose*(factor*k*T)

attribute [local irreducible] FrozenTape.Node.frame FrozenTape.Node.schema keepPins selectedPass carryFrame
  VPVNP.VerifierNetwork.Frame.eval roundSites siteRows

include previous in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The returned program's full sparse tape is installed on its physical site
names, together with the checked geometry, private widths and exact child bank
histories. The shared masked source and the emitted records are actual gates. -/
theorem readWith (base : (PortTable.mk np leaf header).Widths bits w) (positive : 0<T)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w)
    (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl)) :
    Read header leaf bound (i.val+1) format₁ current pr ((result).eval a₀ ∘ Sum.inl) := by
  have projections : ((result).eval a₀ ∘ Sum.inl) ∘ Sum.inl = next.eval a₀ ∘ Sum.inl :=
    funext (Shared.install_widths (O) basePin next (emit r i S header leaf rect edgeRect fits hm) a₀)
  constructor
  · rw [projections]
    exact returned
  have read := selected_image r i S header leaf c q old y next bound previous
  obtain ⟨perm,dummy,ready⟩ := r.frozen_ready i c Shared.selected x read
  have incoming := old_endpoints r i S header leaf rect fits c q old y next bound previous base
  have gotCounts := count_words r i S header leaf hm c q old y next bound previous
  have childPin (j : Fin k) (z : ww i.val) : x (Shared.input (.inl (j,.inl z))) = y j (.inl z) :=
    Shared.source_input (O) basePin next a₀ (.inl (j,.inl z))
  have childProof (j : Fin k) : WidthRead header leaf bound i.val (c j) (old j)
      (x ∘ (fun z : ww i.val => Shared.input (.inl (j,.inl z)))) := by
    rw [show (x ∘ (fun z : ww i.val => Shared.input (.inl (j,.inl z)))) = y j ∘ Sum.inl from funext (childPin j)]
    exact (previous j).widths
  obtain ⟨_,hw,he,hi⟩ := frozen_node_widths i c old header leaf bound x
    (fun j z => Shared.input (.inl (j,.inl z))) childProof
  have ends := new_endpoints r i S header leaf rect edgeRect fits c q old y next names position bound previous base returned
  have used := new_occupied r i S header leaf edgeRect c q old y next names position bound returned
  let fit₁ : siteCapacity e (k*V i.val) (Fintype.card (A i)) ≤ 2^w := (rect i).symm.le.trans (fits i)
  let fit₀ : V i.val ≤ 2^w := (Nat.le_mul_of_pos_left _ hk).trans
    (rawFit e (rect i) (fits i))
  let tapePin := fun z : Fin k × FrozenTape.Pins S.Rows S.Payload w => (Shared.input (.inl (z.1,.inr z.2)) : ctx)
  have childTape (j : Fin k) : S.schema.Image (fun z => x (tapePin (j,z))) ((c j).val.names.sites.trans Fin.valEmbedding)
      (fun v => (old j v).program) := by
    rw [show (fun z => x (tapePin (j,z))) = y j ∘ Sum.inr from funext fun z =>
      Shared.source_input (O) basePin next a₀ (.inl (j,.inr z))]
    exact (previous j).tape
  have carryOk := r.carried_tape i c q S.schema fit₀ fit₁ tapePin x old childTape
  have keys := site_keys r i S header rect edgeRect fits c
  have oldKeys : (sID).trans ((Fin.castLEEmb fit₁).trans Fin.valEmbedding) = (sID).trans Fin.valEmbedding :=
    DFunLike.ext _ _ fun _ => rfl
  rw [oldKeys,← keys] at carryOk
  let pass := operands r i S hm
  have clip : InheritedHook.ComputesCuts (m := m) (mapPins Shared.selected (O).pop) (O).code (st).perm pass.cut :=
    perm.symm ▸ pass.clips
  have hp (u) : portUsed (k := k) i leaf u = true ↔ u ∈ Set.range port := decide_eq_true_iff
  let selectedStage : Stage m (path.pattern i).bins.Bin (path.asPath.depth last high (i.val+1))
      (fun j => (c j).val.placed) := st
  have image := selectedStage.frozen_node_fixed (rows := k*E i.val) (sites := k*V i.val) (n := Fintype.card (A i))
    (np := Parallel.nestedCapacity k np (i.val+1)) e q (fun j => (old j).bankFields) (S.schema.parallel k) (r.installed i c).capacity
    (mapPins Shared.selected (O).pop) (mapColumns Shared.selected (O).col) (O).code (r.directorySeed i)
    site port dummy (oldFields r i S header rect fits) (newFields r i S header rect edgeRect fits)
    Shared.literal pass.counts pass.cut (carry r i S rect fits) (oldWord r i S false) (oldWord r i S true)
    (portUsed (k := k) i leaf) (newOccupied r i S edgeRect) (fun z => (old z.1 z.2).program) (names i) position
    hm H hk (r.installed i c).measure.some x (Shared.source_literal (O) basePin next a₀) ready clip incoming ends
    used gotCounts carryOk hw he hi (fun _ => Nat.le_add_right _ _) hp (r.installed i c).records positive
    (fun j => (previous j).widths.capacity) le_rfl le_rfl room
  dsimp only [selectedStage] at image
  rw [keys] at image
  dsimp only [pass,mapColumns] at image
  have final := r.fixed_installed_tape i c q leaf names position old (format₁).schema ((emit r i S header leaf rect edgeRect fits hm).eval x)
    (rect i) (edgeRect i) (by
      unfold emit
      apply keepPins_image
      have schemaEq : (format₁).schema = FrozenTape.Node.schema e (0,false) («A» := A i)
          (S.schema.parallel k) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) w := by
        dsimp only [ProgramSchemas.innerRound,Format.round,Format.ofSchema,ProgramSchemas.Seeds]
        exact congrArg (fun ft : Fintype (A i) => @FrozenTape.Node.schema D m K _ e (0,false) (A i) ft _ _
          (S.schema.parallel k) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) w) (Subsingleton.elim _ _)
      rw [schemaEq]
      dsimp only [SourcePath.namedView,SourcePath.NamedRun.resultCableRows]
      exact FrozenTape.Node.image_enumeration (l := (operands r i S hm).counts) (r := (operands r i S hm).counts) HEq.rfl image)
  have out : ((result).eval a₀ ∘ Sum.inl) ∘ Sum.inr = (emit r i S header leaf rect edgeRect fits hm).eval x :=
    funext (Shared.install_tape (O) basePin next (emit r i S header leaf rect edgeRect fits hm) a₀)
  rw [out]
  exact final

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool)
    (names : ∀ j : Fin b, ProgramSchemas.Seeds path last high j → ℕ) (position : e.Entry → ℕ)
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "current" => r.program.advance i c q
local notation3 (prettyPrint := false) "pr" => r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf names)
  position i c q old
local notation3 (prettyPrint := false) "result" => node r i S header leaf rect edgeRect fits hm
local notation3 (prettyPrint := false) "format₁" => ProgramSchemas.innerRound path last high k E np w i S

local notation3 (prettyPrint := false) "factor" => (path.pattern i).record
local notation3 (prettyPrint := false) "T" => bound i.val
local notation3 (prettyPrint := false) "M" => InheritedBank.loadMultiplier e*factor*k*T
local notation3 (prettyPrint := false) "U" => (measured_population_cap (I := Cube D) (B := (path.pattern i).bins.Bin) e H).choose*(factor*k*T)

include previous in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Every attained histogram receives the actual geometry, both physical width
columns, and every ordered row of each true saved private program. -/
theorem node_read (base : (PortTable.mk np leaf header).Widths bits w)
    (positive : ∀ j : Fin b,0<bound j.val)
    (growth : ∀ j : Fin b, InheritedBank.loadMultiplier e*(path.pattern j).record*k*bound j.val ≤ bound (j.val+1))
    (word : ∀ j : Fin b,2*bound (j.val+1)<2^w)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    Read header leaf bound (i.val+1) format₁ current pr ((result).eval a₀ ∘ Sum.inl) := by
  let prior := fun j : Fin k => y j ∘ Sum.inl
  have hw := r.widthNode_read header leaf rect fits names position bound base positive growth word i c q old prior
    (fun j => (previous j).widths)
  let select : ((Fin k × ww i.val) ⊕ Words (A i) e.count w) → input :=
    Sum.map (fun z => (z.1,Sum.inl z.2)) id
  let oldWords := Sum.elim (fun z : Fin k × ww i.val => prior z.1 z.2) (NamedReceipt.word (st) (r.fits i c) q)
  have assigned : (Frame.initial select).eval a₀ = oldWords := by
    funext z
    cases z <;> exact Frame.initial_eval select a₀ _
  have equal : (widthStep r i S header rect fits).eval a₀ ∘ Sum.inl = (r.widthNode header rect fits i).eval oldWords ∘ Sum.inl := by
    funext z
    exact (Frame.subst_eval _ _ _ _).trans (congrArg (fun y => (r.widthNode header rect fits i).eval y (.inl z)) assigned)
  apply readWith r i S header leaf rect edgeRect fits hm c q old y (widthStep r i S header rect fits)
    names position bound previous base (positive i) room
  rw [equal]
  exact hw

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
variable (seeds : ∀ i : Fin b, ProgramSchemas.Seeds src last high i → ℕ) (number : e.Entry → ℕ)
    (bound : ℕ → ℕ) (widths : (PortTable.mk np leaf header).Widths bits w)
    (positive : ∀ i : Fin b, 0 < bound i.val)
    (growth : ∀ i : Fin b, loadMultiplier e*(src.pattern i).record*k*bound i.val ≤ bound (i.val+1))
    (word : ∀ i : Fin b, 2*bound (i.val+1) < 2^w)
    (hookRoom : ∀ i : Fin b, HookTape.sourceRoom e (0,false)
      (loadMultiplier e*(src.pattern i).record*k*bound i.val)
      ((measured_population_cap (I := Cube D) (B := (src.pattern i).bins.Bin) e H).choose*
        ((src.pattern i).record*k*bound i.val)) < 2^w)
local notation3 (prettyPrint := false) "at₀" => NamedState.Admissible (src.NamedGood last high V E w cap keep) 0
local notation3 (prettyPrint := false) "frames" => steps r base header leaf rect edgeRect fits hm

include widths positive growth word hookRoom in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
/-- Executing the fixed flat inner circuit on the genuine histogram returns
the complete geometry, widths and frozen chronology of the original replay. -/
theorem reductionHelperac694eef1c7b (flat : Fin (k^b) → at₀) (prior : ∀ i, Site.Programs (flat i).val.placed.pack.layout)
    (x : Fin (k^b) × (pins 0) → Bool)
    (start : ∀ i, Read header leaf bound 0 (fmt 0) (flat i) (prior i) (fun z => x (i,z)))
    (q : r.program.Hist flat) :
    let codec := r.program.codec r.fits
    let nested := nestedPrivatePrograms (fun z : at₀ => z.val.placed.pack) b flat prior
    let state := (flatChoice r.program.system flat).term q
    let replay := r.program.replayPrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number
      b le_rfl (leavesEquiv k _ b flat) nested q
    Read header leaf bound b (fmt b) state replay
      (fun z => (flatEpoch frames).eval (Sum.elim x (flatWord codec flat q)) (.inl z)) := by
  let read j := Read (path := src) (keep := keep) (last := last) (high := high) (cap := cap)
    (V := V) (E := E) (w := w) (Extra := Extra) header leaf bound j (fmt j)
  apply r.program.private_flat_output r.saveNames (r.privateSiteRows leaf seeds) number
    (r.program.codec r.fits) frames read _ flat prior x start q
  intro i c q prior y previous
  apply steps_read_of_node r base header leaf rect edgeRect fits hm seeds number bound i c q prior y
  exact node_read r i (fmt i.val) header leaf rect edgeRect fits hm c q prior y seeds number bound previous
    widths positive growth word (hookRoom i)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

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
open OAI.Computability.BorderVNP.PackedHistoryCircuit
open OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized
open OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SourcePath
open OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SourcePath.NamedRun
open OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape
open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
variable (seeds : ∀ i : Fin b, ProgramSchemas.Seeds src last high i → ℕ) (number : e.Entry → ℕ)
    (bound : ℕ → ℕ) (widths : (PortTable.mk np leaf header).Widths bits w)
    (positive : ∀ i : Fin b, 0 < bound i.val)
    (growth : ∀ i : Fin b, loadMultiplier e*(src.pattern i).record*k*bound i.val ≤ bound (i.val+1))
    (word : ∀ i : Fin b, 2*bound (i.val+1) < 2^w)
    (hookRoom : ∀ i : Fin b, HookTape.sourceRoom e (0,false)
      (loadMultiplier e*(src.pattern i).record*k*bound i.val)
      ((measured_population_cap (I := Cube D) (B := (src.pattern i).bins.Bin) e H).choose*
        ((src.pattern i).record*k*bound i.val)) < 2^w)
local notation3 (prettyPrint := false) "at₀" => NamedState.Admissible (src.NamedGood last high V E w cap keep) 0
local notation3 (prettyPrint := false) "frames" => steps r base header leaf rect edgeRect fits hm
include widths positive growth word hookRoom in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
theorem solution (flat : Fin (k^b) → at₀) (prior : ∀ i, Site.Programs (flat i).val.placed.pack.layout)
    (x : Fin (k^b) × (pins 0) → Bool)
    (start : ∀ i, Read header leaf bound 0 (fmt 0) (flat i) (prior i) (fun z => x (i,z)))
    (q : r.program.Hist flat) :
    let codec := r.program.codec r.fits
    let nested := nestedPrivatePrograms (fun z : at₀ => z.val.placed.pack) b flat prior
    let state := (flatChoice r.program.system flat).term q
    let replay := r.program.replayPrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number
      b le_rfl (leavesEquiv k _ b flat) nested q
    Read header leaf bound b (fmt b) state replay
      (fun z => (flatEpoch frames).eval (Sum.elim x (flatWord codec flat q)) (.inl z)) := by
  first
  | exact @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape.reductionHelperac694eef1c7b
  | apply OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape.reductionHelperac694eef1c7b <;> assumption
end
