-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled.tapeSteps_project
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T21:51:37.179606+00:00
-- url     : https://prove2.me/submissions/d3d09368-ebb0-412c-bf5d-52e26a7796ff

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_40.Def_BorderCalendar433D02
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_13.hex_0a.Def_BorderPacket433D01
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
-- OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP.VerifierNetwork

variable {σ Pre Geo Word : Type*} [Fintype σ] [Fintype Pre] [Fintype Geo] [Fintype Word]
    (source : Frame σ Pre) (geometry : Frame Pre (Geo ⊕ Unit))
    (emit : Frame (Pre ⊕ (Geo ⊕ Unit)) Word)

/-- Geometry and guard have exactly the values obtained before appending local records. -/
theorem joint_geometry (x : σ → Bool) (z : Geo) :
    (joint source geometry emit).eval x (.inl (.inl z)) = geometry.eval (source.eval x) (.inl z) := by
  simp [joint,Frame.subst_eval]

/-- The physical bank guard survives the addition of local payload words unchanged. -/
theorem joint_flag (x : σ → Bool) :
    (joint source geometry emit).eval x (.inr ()) = geometry.eval (source.eval x) (.inr ()) := by
  simp [joint,Frame.subst_eval]

variable {Old New : Type*} [Fintype Old] [Fintype New]

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryAllWordProjection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {k b : ℕ} {W V G : ℕ → Type}
    [∀ j, Fintype (W j)] [∀ j, Fintype (V j)] [∀ j, Fintype (G j)]

variable {σ τ : Type*} [Fintype σ] [Fintype τ]
    {pick : ∀ j, V j → W j} {aug : Steps k b W G} {plain : Steps k b V G}

/-- The retained output and the physical validity bit of the entire tree
are preserved on every choice string, including malformed ones. The two
initial frames can read different input domains. -/
theorem StepsProject.tree (project : StepsProject pick aug plain) (n : ℕ) (hn : n ≤ b)
    (fs : Leaves k (Frame σ (W 0)) n) (gs : Leaves k (Frame τ (V 0)) n)
    (x : σ → Bool) (y : τ → Bool)
    (leaves : LeavesProject (fun (f : Frame σ (W 0)) (h : Frame τ (V 0)) => f.eval x ∘ pick 0 = h.eval y) n fs gs)
    (g : Slot k G n → Bool) :
    output aug n hn fs x g ∘ pick n = output plain n hn gs y g ∧
      flag aug n hn fs x g = flag plain n hn gs y g := by
  induction n with
  | zero =>
    have initial : (fs : Frame σ (W 0)).eval x ∘ pick 0 = (gs : Frame τ (V 0)).eval y := leaves
    exact ⟨(congrArg (fun f => f ∘ pick 0) (output_zero aug fs x g)).trans
      (initial.trans (output_zero plain gs y g).symm), (flag_zero aug fs x g).trans (flag_zero plain gs y g).symm⟩
  | succ n ih =>
    have children (i : Fin k) := ih (by omega) (fs i) (gs i) (leaves i) (childGuess g i)
    have inputs : localInput aug n hn fs x g ∘ Sum.map (Prod.map id (pick n)) id =
        localInput plain n hn gs y g := by
      funext z
      cases z with
      | inl z => exact congrFun (children z.1).1 z.2
      | inr z => rfl
    have node (r : Result (V (n+1))) :
        (aug n hn).eval (localInput aug n hn fs x g) (Sum.map (pick (n+1)) id r) =
        (plain n hn).eval (localInput plain n hn gs y g) r :=
      (project n hn _ r).trans (congrArg (fun x => (plain n hn).eval x r) inputs)
    constructor
    · funext z
      change output aug (n+1) hn fs x g (pick (n+1) z) = output plain (n+1) hn gs y g z
      rw [output_succ, output_succ]
      exact node (.inl z)
    · apply Bool.eq_iff_iff.mpr
      rw [flag_succ, flag_succ]
      exact and_congr (forall_congr' fun i => iff_of_eq (congrArg (· = true) (children i).2))
        (iff_of_eq (congrArg (· = true) (node (.inr ()))))

/-- Projecting a flattened epoch preserves every compiled state bit and the
flag for every original input, without a precondition on the guess word. -/
theorem StepsProject.flatEpoch (project : StepsProject pick aug plain)
    (x : LocalPins (k^b) (W 0) (Slot k G b) → Bool) (r : Result (V b)) :
    (flatEpoch aug).eval x (Sum.map (pick b) id r) =
      (flatEpoch plain).eval (x ∘ Sum.map (Prod.map id (pick 0)) id) r := by
  let xa : Fin (k^b) × W 0 → Bool := fun j => x (.inl j)
  let xp : Fin (k^b) × V 0 → Bool := fun j => xa (j.1, pick 0 j.2)
  let g : Slot k G b → Bool := fun j => x (.inr j)
  have mapped {U Z : Type} (rel : U → Z → Prop) (t : ℕ)
      (u : Fin (k^t) → U) (z : Fin (k^t) → Z) (all : ∀ i, rel (u i) (z i)) :
      LeavesProject rel t (leavesEquiv k U t u) (leavesEquiv k Z t z) := by
    induction t with
    | zero => exact all 0
    | succ t ih => exact fun i => ih (fun j => u (copyIndex k t (i,j))) (fun j => z (copyIndex k t (i,j))) (fun _ => all _)
  have leaves : LeavesProject (fun (f : Frame (Fin (k^b) × W 0) (W 0)) (h : Frame (Fin (k^b) × V 0) (V 0)) =>
      f.eval xa ∘ pick 0 = h.eval xp) b (OAI.Computability.BorderVNP.PackedHistoryCircuit.leafFrames k b (W 0)) (OAI.Computability.BorderVNP.PackedHistoryCircuit.leafFrames k b (V 0)) := by
    unfold OAI.Computability.BorderVNP.PackedHistoryCircuit.leafFrames
    apply mapped
    intro i
    funext z
    exact (Frame.initial_eval _ xa (pick 0 z)).trans (Frame.initial_eval (fun v : V 0 => (i,v)) xp z).symm
  have all := project.tree b le_rfl _ _ xa xp leaves g
  have left : Sum.elim xa g = x := by funext z; cases z <;> rfl
  have right : Sum.elim xp g = x ∘ Sum.map (Prod.map id (pick 0)) id := by funext z; cases z <;> rfl
  cases r with
  | inl v =>
    have hv := congrFun all.1 v
    simpa only [Function.comp_apply, output, left, right, PackedHistoryCircuit.flatEpoch, Sum.map_inl] using hv
  | inr v =>
    cases v
    simpa only [flag, left, right, PackedHistoryCircuit.flatEpoch, Sum.map_inr, id_eq] using all.2

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryWrappedProjection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork

variable {k b : ℕ} {V W G : ℕ → Type} [∀ j,Fintype (V j)] [∀ j,Fintype (W j)] [∀ j,Fintype (G j)]
variable {pick : ∀ j, V j → W j} {aug : Steps k b W G} {plain : Steps k b V G}
variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

/-- The physical input preparation and final placement may use all child arrays.
When their geometric fields commute on arbitrary valuations and the true inner
kernels do as well, the whole epoch projects on every word and every flag. -/
theorem StepsProject.wrappedEpoch (project : StepsProject pick aug plain) (before : Y → X) (after : U → Z)
    (a : Frame X (Fin (k^b) × W 0)) (v : Frame Y (Fin (k^b) × V 0))
    (endA : Frame (X ⊕ W b) Z) (endV : Frame (Y ⊕ V b) U)
    (prep : ∀ x i j, a.eval x (i,pick 0 j) = v.eval (x ∘ before) (i,j))
    (post : ∀ x y j,endA.eval (Sum.elim x y) (after j) = endV.eval (Sum.elim (x ∘ before) (y ∘ pick b)) j)
    (xg : X ⊕ Slot k G b → Bool) (result : Result U) :
    (PackedHistoryCircuit.wrappedEpoch a aug endA).eval xg (Sum.map after id result) =
      (PackedHistoryCircuit.wrappedEpoch v plain endV).eval (xg ∘ Sum.map before id) result := by
  let x := xg ∘ Sum.inl
  let g := xg ∘ Sum.inr
  have left : xg = Sum.elim x g := by funext z; cases z <;> rfl
  have right : xg ∘ Sum.map before id = Sum.elim (x ∘ before) g := by funext z; cases z <;> rfl
  have mid : Sum.elim (a.eval x) g ∘ Sum.map (Prod.map id (pick 0)) id = Sum.elim (v.eval (x ∘ before)) g := by
    funext z; cases z with
    | inl z => exact prep x z.1 z.2
    | inr z => rfl
  have inside (r : Result (V b)) := (project.flatEpoch (Sum.elim (a.eval x) g) r).trans
    (congrArg (fun y => (PackedHistoryCircuit.flatEpoch plain).eval y r) mid)
  rw [right,left]
  cases result with
  | inr z =>
    cases z
    exact (wrappedEpoch_flag a aug endA x g).trans ((inside (.inr ())).trans (wrappedEpoch_flag v plain endV _ g).symm)
  | inl z =>
    let wa := fun j => (PackedHistoryCircuit.flatEpoch aug).eval (Sum.elim (a.eval x) g) (.inl j)
    let wv := fun j => (PackedHistoryCircuit.flatEpoch plain).eval (Sum.elim (v.eval (x ∘ before)) g) (.inl j)
    have root : wa ∘ pick b = wv := funext fun j => inside (.inl j)
    have terminal := post x wa z
    rw [root] at terminal
    exact (congrFun (wrappedEpoch_state a aug endA x g) (after z)).trans
      (terminal.trans (congrFun (wrappedEpoch_state v plain endV _ g) z).symm)

end PackedHistoryCircuit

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

end PackedHistoryCircuit.Normalized.NamedKernel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {k oldV rootV newV w : ℕ}

variable (geom : Frame ((Fin k × X) ⊕ Y) Z) (h : newV = rootV)

variable (x : Fin k × WithWidths X oldV w → Bool) (y : WithWidths Y rootV w → Bool)

/-- The geometric columns use exactly the original terminal placement. -/
theorem returnFrame_geom (j : Z) : (returnFrame geom h).eval (Sum.elim x y) (.inl j) =
    geom.eval (Sum.elim (fun a => x (a.1,.inl a.2)) (y ∘ Sum.inl)) j := by
  have wire : (Frame.initial geometryPin).eval (Sum.elim x y) =
      Sum.elim (fun a : Fin k × X => x (a.1,.inl a.2)) (y ∘ Sum.inl) := by
    funext z; cases z <;> simp [geometryPin]
  simp only [returnFrame,Frame.select_eval,Sum.elim_inl,Frame.withInput_eval_inr,Frame.subst_eval,wire]

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkCompilationReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "rootPins" => WithWidths (stagePins S.rounds) (V S.rounds) w

/-- Geometric outputs of the width-augmented post-frame are the original assigned outputs. -/
theorem widthPost_geo (x : Fin (fan S) × child → Bool) (y : rootPins → Bool) (j : outer (t+1)) :
    A.widthPost.eval (Sum.elim x y) (.inl j) = A.post.eval (Sum.elim (fun a => x (a.1,.inl a.2)) (y ∘ Sum.inl)) j :=
  returnFrame_geom ..

variable (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (number : e.Entry → ℕ) (q : A.epoch.F.Hist (A.epoch.run c).flat)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPrepFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.Prep

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressViews
open scoped Classical

variable {s : Shape} {V E w n : ℕ} (extra : ℕ) (hv : V = (s.subdivide extra).sites)
variable {σ B : Type} [Fintype σ]
variable (previous : Fin s.sites × Fin w → σ) (endpoint : Inputs B V E w w → σ)
variable (p : Ports n) (fit : V ≤ 2^w)

variable {D : ℕ} {Q : Type} [Fintype Q] {bits : Q → ℕ} (N : Network D Q bits)
variable (sites : N.Site ↪ Fin V) (edges : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (ports : Q ↪ Fin n)
variable (x : σ → Bool) (programs : Site.Programs N)

variable {k : ℕ} {Old : Type} [Fintype Old] [Fintype B]

local notation3 (prettyPrint := false) "geo" => SavedPins B V E w

variable (g : Frame (Fin k × Old) (Fin k × SavedPins B V E w))

variable (x' : Fin k × WithWidths Old s.sites w → Bool)

/-- The geometric assignment of each child in the augmented pre-frame. -/
theorem batch_geo (i : Fin k) (j : geo) : (batch extra hv p fit g).eval x' (i,.inl j) =
    g.eval (fun z => x' (z.1,.inl z.2)) (i,j) := by
  have eq : (Frame.initial (fun z : Fin k × Old => (z.1,Sum.inl z.2))).eval x' =
      fun z => x' (z.1,.inl z.2) := by funext z; exact Frame.initial_eval ..
  simp [batch,shapePass,Frame.subst_eval,eq]

end Packing.Inherited.WorkWords.Prep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenPrepBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit WorkWords Subdivision Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork ParseBatchSort

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
local notation3 (prettyPrint := false) "newS" => (s.subdivide extra).sites
local notation3 (prettyPrint := false) "newE" => (s.subdivide extra).edges

local notation3 (prettyPrint := false) "Y" => WithWidths (SavedPins B newS newE w) newS w

variable (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np) (fit : (s.subdivide extra).sites ≤ 2^w)

local notation3 (prettyPrint := false) "initial" => earlier (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T

variable (pre : Frame (Fin k × WithWidths Old s.sites w) (Fin k × WithWidths (SavedPins B (s.subdivide extra).sites (s.subdivide extra).edges w) (s.subdivide extra).sites w))

variable (x : Fin k × T.Output Old s.sites w w → Bool)

/-- The shared prepared geometry and widths are exactly those computed by the original pre-frame. -/
theorem batch_geo (i : Fin k) (j : Y) :
    (batch T prior ports fit pre).eval x (i,.inl j) = pre.eval (fun z => x (z.1,.inl z.2)) (i,j) := by
  have sel : (Frame.initial (fun z : Fin k × WithWidths Old s.sites w => (z.1,Sum.inl z.2))).eval x =
      fun z => x (z.1,.inl z.2) := funext (Frame.initial_eval _ _)
  simp only [batch,Frame.subst_eval,Frame.select_eval,Frame.withInput_eval_inl,joint,constants_eval,Sum.elim_inl,
    Frame.withInput_eval_inr,sel]

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPrep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "outer" => Pins S start shape w

local notation3 (prettyPrint := false) "leafData" => Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

variable (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites) {n : ℕ} (p : WorkWords.Ports n) (fit : V 0 ≤ 2^w)

variable (y : Fin (fan S) → WithWidths (Pins S start shape w t) (shape t).sites w → Bool)

/-- Geometric pins from this common pass are the previously compiled subdivision pins. -/
theorem widthPre_geo (i : Fin (fan S)) (j : stagePins 0) :
    (A.widthPre hv p fit).eval (Function.uncurry y) (i,.inl j) = A.pre.eval (fun z => y z.1 (.inl z.2)) (i,j) :=
  Prep.batch_geo (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre (Function.uncurry y) i j

variable (rows : A.epoch.F.SiteRows)
variable (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
variable (old : ∀ i, Site.Programs (c i).val.pack.layout)
variable (port : WorkWords.Ports (rows.nPort 0))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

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

variable (fit : sites ≤ 2^w) (host width : Fin np → ℕ)

variable [NeZero D] {K P A : Type} [Field K] [Fintype P] [Fintype A] {bits : P → ℕ} {n : ℕ}
    (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (positive : p.layout.Edge → Bool) (code : A ↪ Fin (2^b)) (seed : A ≃ Fin n)
    (site : p.layout.Site ↪ Fin sites) (slot : p.layout.Edge ↪ Fin rows) (port : P ↪ Fin np)
    (dummy : Fin (StaticRows.edgeCapacity e rows n) → StaticRows.SiteShape e (densePack p slot) A)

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

theorem source_widths (x : Input → Bool) (z : Widths) :
    (source O fromGeo next).eval x (widths z) = next.eval x (.inl z) := by
  simp only [source,widths,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,parallelFrame_eval_inr]

theorem source_guard (x : Input → Bool) :
    (source O fromGeo next).eval x guard = next.eval x (.inr ()) := by
  simp only [source,guard,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,parallelFrame_eval_inr]

variable {Tape : Type} [Fintype Tape] (emit : Frame (Context Input O.Pin Widths rows w) Tape)

theorem install_widths (x : Input → Bool) (z : Widths) :
    (install O fromGeo next emit).eval x (.inl (.inl z)) = next.eval x (.inl z) := by
  simp [install,source_widths]

theorem install_guard (x : Input → Bool) :
    (install O fromGeo next emit).eval x (.inr ()) = next.eval x (.inr ()) := by
  simp [install,source_guard]

end Packing.Inherited.FrozenTape.Shared

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSelectedPre
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing Inherited WorkWords FrozenTape EnrichedOuter
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "shape₀" => boundaryShape S start t
local notation3 (prettyPrint := false) "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 (prettyPrint := false) "new" => before S start t 0
local notation3 (prettyPrint := false) "leafB" => ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

local notation3 (prettyPrint := false) "widths" => (C.atLevel t ht).widthPre
variable (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)

variable (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

/-- Both augmented geometry columns come from the very same true width-bearing pre-frame. -/
theorem tapePre_width (i : Fin (fan S)) (j : WithWidths
    (S.source.StatePins S.last (S.high (offset S start t)) (fun z => (before S start t z).sites)
      (fun z => (before S start t z).edges) w 0) (new).sites w) :
    (tapePre C base t ht ports fit).eval x (i,.inl j) =
      ((widths) rfl ports fit).eval (fun z => x (z.1,.inl z.2)) (i,j) :=
  PrepBatch.batch_geo (s := shape₀) (extra := interiors S) (B := leafB) Fmt
    (priorEndpoints (S := S) (start := start) (w := w) t) ports fit ((widths) rfl ports fit) x i j

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSelectedReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open VPVNP.VerifierNetwork

variable {k : ℕ} {X Y Z OldTape RootTape : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype OldTape] [Fintype RootTape] (post : Frame ((Fin k × X) ⊕ Y) Z)

variable (x : Fin k × (X ⊕ OldTape) → Bool) (y : Y ⊕ RootTape → Bool)

/-- The computed geometry and widths use the original return's input fields. -/
theorem forwardRoot_post (z : Z) : (forwardRoot post).eval (Sum.elim x y) (.inl z) =
    post.eval (Sum.elim (fun i => x (i.1,.inl i.2)) (y ∘ Sum.inl)) z := by
  have eqn : (Frame.initial (Sum.map (fun a : Fin k × X => (a.1,.inl a.2)) (Sum.inl : Y → Y ⊕ RootTape))).eval
      (Sum.elim x y) = Sum.elim (fun i => x (i.1,.inl i.2)) (y ∘ Sum.inl) := by
    funext a; cases a <;> simp
  simp [forwardRoot,eqn]

end Packing.Inherited.FrozenTape.ProgramSchemas

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Inherited FrozenTape
open ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)

variable (pre : Frame (Fin (fan S) × ProgramSchemas.outerPins S start w base t)
      (Fin (fan S) × ProgramSchemas.stagePins S start w base t 0))
    (nodes : Steps S.fanIn S.rounds (ProgramSchemas.stagePins S start w base t) (Count S start t (fun _ => w)))

variable (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (guess : Slot S.fanIn (Count S start t (fun _ => w)) S.rounds → Bool)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenBoundaryProjection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (t : ℕ) (ht : t<T)

local notation3 (prettyPrint := false) "geo" j => S.source.StatePins S.last (S.high (offset S start t))
  (fun z => (before S start t z).sites) (fun z => (before S start t z).edges) w j
local notation3 (prettyPrint := false) "outer" j => Boundary.Pins S start (boundaryShape S start) w j
local notation3 (prettyPrint := false) "full" j => outerPins S start w base j

/-- Every geometry bit entering the inner history is the original subdivision
bit, for arbitrary child words including all padding and tape payloads. -/
theorem tapePre_geometry (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)
    (x : Fin (fan S) × (full t) → Bool) (i : Fin (fan S)) (j : geo 0) :
    (R.tapePre base t ht ports fit).eval x (i,.inl (.inl j)) =
      (R.machine t ht).pre.eval (fun z => x (z.1,.inl (.inl z.2))) (i,j) :=
  (R.tapePre_width base t ht ports fit x i (.inl j)).trans
    ((R.atLevel t ht).widthPre_geo rfl ports fit (fun i z => x (i,.inl z)) i j)

/-- The final placement uses exactly the original child and root geometry
for every input, including roots produced by rejected histogram words. -/
theorem tapePost_geometry (x : Fin (fan S) × (full t) → Bool) (y : stagePins S start w base t S.rounds → Bool)
    (j : outer (t+1)) :
    (R.tapePost base t ht).eval (Sum.elim x y) (.inl (.inl j)) =
      (R.machine t ht).post.eval (Sum.elim (fun z => x (z.1,.inl (.inl z.2))) (fun z => y (.inl (.inl z)))) j :=
  (forwardRoot_post (R.atLevel t ht).widthPost x y (.inl j)).trans
    ((R.atLevel t ht).widthPost_geo (fun z => x (z.1,.inl z.2)) (y ∘ Sum.inl) j)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch Shortening Packing Packing.Inherited Packing.Inherited.FrozenTape
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open SelectedSchedule TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable {σ : Type} [Fintype σ] (f : Frame σ (Pins S (d+1) (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (d+1)) (60*logWidth r n) 0))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows PackedHistoryCircuit VPVNP.VerifierNetwork

open scoped Classical

private theorem jointAt_project {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K]
    {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]
    (e : Crossing.PaidIdentity K D m) (seed : A ↪ Fin n) (p : Ports np)
    (eq : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
    (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))
    (y : Fin k → WithWidths Old V w → Bool) (g : A × Fin e.count × Fin w → Bool)
    (z : SavedPins B V' E w ⊕ Unit) :
    (jointAt e seed p eq fit geom).eval (Sum.elim (fun t => y t.1 t.2) g) (Sum.map Sum.inl id z) =
      geom.eval (Sum.elim (fun t => y t.1 (.inl t.2)) g) z := by
  subst V'
  let x := Sum.elim (fun t : Fin k × WithWidths Old V w => y t.1 t.2) g
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  have projected : (OAI.Computability.BorderVNP.Packing.Inherited.WorkWords.shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := A) (B := B) (Old := Old) e geom).eval x =
      geom.eval (Sum.elim (fun t => y t.1 (.inl t.2)) g) := by
    funext z
    rw [OAI.Computability.BorderVNP.Packing.Inherited.WorkWords.shape, Frame.subst_eval]
    congr 1
    funext t
    cases t <;> exact Frame.initial_eval _ x _
  change (jointNode e seed (p.parallel k V).host (p.parallel k V).width fit geom).eval x _ = _
  rcases z with z | u
  · simp only [Sum.map_inl, jointNode, Retained.joint_geometry, hx, projected]
  · cases u
    simp only [Sum.map_inr, id_eq, jointNode, Retained.joint_flag, hx, projected]

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.Inherited Packing.Inherited.FrozenTape
open Packing.Inherited.WorkWords NamedKernel Physical VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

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

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
    (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
    (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool)
    (g : Words (ProgramSchemas.Seeds path last high i) e.count w → Bool)

local notation3 (prettyPrint := false) "result" => node r i S header leaf rect edgeRect fits hm
local notation3 (prettyPrint := false) "full" => Sum.elim (fun t : Fin k × child => y t.1 t.2) g
local notation3 (prettyPrint := false) "prior" => fun t : Fin k × geo i.val => y t.1 (.inl (.inl t.2))

private theorem widthStep_project (z : (geo (i.val+1)) ⊕ Unit) :
    (widthStep r i S header rect fits).eval full (Sum.map Sum.inl id z) = (nodes i).eval (Sum.elim prior g) z := by
  let select := Sum.map (fun t : Fin k × ww i.val => ((t.1,Sum.inl t.2) : Fin k × child)) (id : Words (A i) e.count w → _)
  let old := fun (j : Fin k) (t : ww i.val) => y j (.inl t)
  have assigned : (Frame.initial select).eval full = Sum.elim (fun t => old t.1 t.2) g := by
    funext t
    cases t <;> exact Frame.initial_eval select full _
  unfold widthStep
  rw [Frame.subst_eval, assigned]
  exact WorkWords.jointAt_project e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i)
    (nodes i) old g z

/-- The native node tests every guess with the named geometric circuit's own guard. -/
theorem node_guard : (result).eval full (.inr ()) = (nodes i).eval (Sum.elim prior g) (.inr ()) := by
  unfold node nodeWith
  rw [Shared.install_guard]
  exact widthStep_project r i S header rect fits y g (.inr ())

/-- Every geometry output of the native node agrees with the named geometric circuit
on the projected children and the same guessed histogram. -/
theorem node_geometry (z : geo (i.val+1)) :
    (result).eval full (.inl (.inl (.inl z))) = (nodes i).eval (Sum.elim prior g) (.inl z) := by
  unfold node nodeWith
  rw [Shared.install_widths]
  exact widthStep_project r i S header rect fits y g (.inl z)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenOuterProjection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (t : ℕ) (ht : t<T) (header : WorkWords.Ports (portSlots S start t 0))
    (fits : (before S start t 0).sites ≤ 2^w)
local notation3 (prettyPrint := false) "geo" j => Boundary.Pins S start (boundaryShape S start) w j
local notation3 (prettyPrint := false) "full" j => outerPins S start w base j

/-- The actual prepared and returned tape frame projects on all words whenever
the inner combining nodes project on all words. The original outer child geometry
and every selected root pin are passed to the same public placement procedure. -/
theorem tapeStep_project
    (nodes : Steps S.fanIn S.rounds (stagePins S start w base t) (Count S start t (fun _ => w)))
    (correct : StepsProject (fun _ z => .inl (.inl z)) nodes (R.machine t ht).step)
    (xg : LocalPins (fan S) (full t) (Machine.Guess S start (fun _ _ => w) t) → Bool) (r : Result (geo (t+1))) :
    (R.tapeStep base t ht (R.tapePre base t ht header fits) nodes).eval xg (Sum.map (fun z => .inl (.inl z)) id r) =
      (R.machine.steps t ht).eval (xg ∘ Sum.map (Prod.map id (fun z => .inl (.inl z))) id) r := by
  let before (z : Fin (fan S) × (geo t)) : Fin (fan S) × (full t) := (z.1,.inl (.inl z.2))
  let after (z : geo (t+1)) : full (t+1) := .inl (.inl z)
  exact correct.wrappedEpoch before after (R.tapePre base t ht header fits) (R.machine t ht).pre
    (R.tapePost base t ht) (R.machine t ht).post (R.tapePre_geometry base t ht header fits)
    (R.tapePost_geometry base t ht) xg r

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeInnerProjection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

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

private theorem cast_geometry {F G : Format} (same : F = G) {X : Type} {v w : ℕ} (z : X) :
    cast (congrArg (fun S : Format => S.Output X v w w) same) (.inl (.inl z)) = .inl (.inl z) := by
  cases same
  rfl

private theorem scheduled_projection {k v v' w : ℕ} {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (prior next actual : Format) (same : next = actual) (pin : Y → B)
    (kernel : Frame ((Fin k × prior.Output A v w w) ⊕ Y) (actual.Output X v' w w ⊕ Unit))
    (node : Frame ((Fin k × A) ⊕ Y) (X ⊕ Unit))
    (hnode : ∀ (y : Fin k → prior.Output A v w w → Bool) (g : Y → Bool),
      (∀ z : X, kernel.eval (Sum.elim (fun z => y z.1 z.2) g) (.inl (.inl (.inl z))) =
        node.eval (Sum.elim (fun z => y z.1 (.inl (.inl z.2))) g) (.inl z)) ∧
      kernel.eval (Sum.elim (fun z => y z.1 z.2) g) (.inr ()) =
        node.eval (Sum.elim (fun z => y z.1 (.inl (.inl z.2))) g) (.inr ()))
    (x : (Fin k × prior.Output A v w w) ⊕ B → Bool) (result : X ⊕ Unit) :
    let back := cast (congrArg (fun F : Format => F.Output X v' w w) same)
    (scheduled kernel pin back).eval x (Sum.map (fun z => .inl (.inl z)) id result) =
    (scheduled node pin id).eval (x ∘ Sum.map (Prod.map id (fun z => .inl (.inl z))) id) result := by
  intro back
  let y := fun (a : Fin k) (z : prior.Output A v w w) => x (.inl (a,z))
  let g := fun z : B => x (.inr z)
  let child := fun z : Fin k × A => y z.1 (.inl (.inl z.2))
  have aug := scheduled_eval kernel pin back (fun z : Fin k × prior.Output A v w w => y z.1 z.2) g
  have orig := scheduled_eval node pin id child g
  have xsplit : Sum.elim (fun z : Fin k × prior.Output A v w w => y z.1 z.2) g = x := by funext z; cases z <;> rfl
  have plain : Sum.elim child g = x ∘ Sum.map (Prod.map id (fun z : A => .inl (.inl z))) id := by
    funext z; cases z <;> rfl
  rw [xsplit] at aug
  rw [plain] at orig
  rw [aug, orig]
  cases result with
  | inl z =>
    change kernel.eval _ (.inl (back (.inl (.inl z)))) = node.eval _ (.inl z)
    rw [show back (.inl (.inl z)) = .inl (.inl z) from cast_geometry same z]
    exact (hnode y (g ∘ pin)).1 z
  | inr z =>
    cases z
    exact (hnode y (g ∘ pin)).2

/-- Both geometry and the validity bit of a scheduled inner tape node agree
with the original named kernel for every assignment of its child and count pins. -/
theorem steps_project : StepsProject (fun _ z => .inl (.inl z))
    (steps r base header leaf rect edgeRect fits hm) (src.namedKernels last high V E w nodes) := by
  intro j hj x result
  let i : Fin b := ⟨j,hj⟩
  exact scheduled_projection (fmt j) (fmt (j+1)) _ (ProgramSchemas.inner_next src last high k E np w base i)
    (pinEquiv (I := Cube D) (B := fun t => (src.pattern t).bins.Bin)
      (depth := src.asPath.depth last high) (e := e) (fun _ => w) i)
    (node r i (fmt j) header leaf rect edgeRect fits hm) (nodes i)
    (fun y g => ⟨node_geometry r i (fmt j) header leaf rect edgeRect fits hm y g,
      node_guard r i (fmt j) header leaf rect edgeRect fits hm y g⟩) x result

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter SourcePath.NamedRun
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

private theorem resize_project {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) {V G : ℕ → Type}
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (V i)] [∀ i, Fintype (G i)]
    (pick : ∀ p i, V i → W p i) {f : Steps k b (W a) G} {plain : Steps k b V G}
    (project : StepsProject (pick a) f plain) :
    StepsProject (pick c) (resizeSteps h W G f) plain := by
  subst c
  exact project

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)
    (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "high" => S.high (offset S start t)
local notation3 (prettyPrint := false) "beginFmt" => installed S start w t (epoch S start w base t)
local notation3 (prettyPrint := false) "geo" j => S.source.StatePins S.last high (fun i => (before S start t i).sites)
  (fun i => (before S start t i).edges) w j
local notation3 (prettyPrint := false) "fmt(" p "," j ")" => inner S.source S.last high S.fanIn (fun i => (before S start t i).edges) p w beginFmt j
local notation3 (prettyPrint := false) "state(" p "," j ")" => (fmt(p,j)).Output (geo j) (before S start t j).sites w w

/-- The inner tape stages of the selected machine preserve the original
geometric states and guard on every histogram assignment, through the actual
transport to the public port numbering. -/
theorem stageSteps_project :
    StepsProject (fun _ z => .inl (.inl z)) (R.stageSteps base header leaf wr hm t ht)
      (R.machine t ht).step := by
  exact resize_project (input_port_count (S := S) (start := start) t) (fun p j => state(p,j))
    (fun _ _ z => .inl (.inl z))
    (NativeTape.steps_project (R.atLevel t ht).program beginFmt (header.outer S start t) (privatePorts S leaf t)
      (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativeProjection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)

/-- Every augmented outer step evaluates to its original state and flag on
the public geometry pins, on every possible child and histogram assignment. -/
theorem tapeSteps_project :
    StepsProject (fun _ z => .inl (.inl z)) (R.tapeSteps base header leaf wr hm) R.machine.steps := by
  intro t ht xg result
  exact R.tapeStep_project base t ht (prepHeader (S:=S) t header) (wr.initial t ht)
    (R.stageSteps base header leaf wr hm t ht) (R.stageSteps_project base header leaf wr hm t ht) xg result

variable {σ : Type} [Fintype σ] (init : Frame σ (outerPins S start w base 0))
    (source : Frame σ (Boundary.Pins S start (boundaryShape S start) w 0))
    (x : σ → Bool) (same : init.eval x ∘ (fun z => .inl (.inl z)) = source.eval x)
include same

variable (bottom : Admissible (Boundary.Good (S:=S) (start:=start) (bits:=bits)
    (shape:=boundaryShape S start) (w:=w) budget) 0) (seedRead : source.eval x = bottom.val.words)
variable {reserve : ℕ} (widths : ℕ → ℕ) (order : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j)) (fit : broadcastWidth (fan S) widths T ≤ reserve)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled.tapeSteps_project := @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled.tapeSteps_project
