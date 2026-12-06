-- Prove2me | solution 1 for Tile.Negative.ThreeD.not_simulates_T18_of_temperatureOne_dim3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:47:36.642293+00:00
-- url     : https://prove2.me/submissions/9a45d1ae-6799-4bfa-a33b-659593766f65

import Mathlib.Logic.Relation
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_4a.hex_f7.Def_Tile_Negative_ThreeD_DoubleWindow
import Definitions.hex_2f.hex_61.Def_Tile_Negative_ThreeD_PathReplay
import Definitions.hex_90.hex_b2.Def_Tile_Negative_ThreeD_ArmClassification
import Definitions.hex_ec.hex_18.Def_Tile_Simulation_Dynamics
import Theorems.hex_14.hex_08.Thm_Tile_Witness_T18_FiniteProduces_exists_reachableShape
import Theorems.hex_20.hex_23.Thm_Tile_Witness_T18_bottomValue_roleTrack
import Theorems.hex_40.hex_79.Thm_Tile_Witness_T18_roleAt_eq_some_of_bottomValue
import Theorems.hex_55.hex_c6.Thm_Tile_Witness_T18_roleAt_eq_some_of_topValue
import Theorems.hex_2d.hex_53.Thm_Tile_Witness_T18_topValue_roleTrack

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Model.Dynamics
section

namespace Tile

namespace Model

namespace Dynamics

namespace OmegaRun

/-- Every finite stage of an omega run is reached by a finite prefix. -/
theorem finiteProduces_state {State : Type*} {M : Dynamics State}
    {initial : State} (run : M.OmegaRun initial) (n : Nat) :
    M.FiniteProduces initial (run.state n) := by
  induction n with
  | zero =>
      change Relation.ReflTransGen M.step initial (run.state 0)
      rw [run.start]
  | succ n ih =>
      exact ih.tail (by simpa [Nat.add_comm] using run.step n)

end OmegaRun

end Dynamics

end Model

end Tile



end

-- source: Tile.Geometry.WalkConstancy
section

namespace Tile

namespace Geometry

/-- A value that is constant across every supported edge of a walk equals its
value at the endpoint everywhere on that walk. -/
theorem value_eq_end_of_walk
    {V : Type*} {G : SimpleGraph V} {first last : V}
    (value : V → Bool) (walk : G.Walk first last)
    (hcompatible : ∀ ⦃x y⦄, x ∈ walk.support → y ∈ walk.support →
      G.Adj x y → value x = value y) :
    ∀ p ∈ walk.support, value p = value last := by
  induction walk with
  | nil =>
      intro p hp
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
      subst p
      rfl
  | @cons first second last hedge rest ih =>
      have hrestCompatible : ∀ ⦃x y⦄,
          x ∈ rest.support → y ∈ rest.support →
            G.Adj x y → value x = value y := by
        intro x y hx hy hxy
        exact hcompatible (by simp [hx]) (by simp [hy]) hxy
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (hcompatible (by simp) (by simp) hedge).trans
          (ih hrestCompatible second rest.start_mem_support)
      · exact ih hrestCompatible p hp

/-- Tail form of `value_eq_end_of_walk`.  It excludes the start vertex, which
is useful when compatibility is known only for the old portion of a route. -/
theorem value_eq_end_on_walk_tail
    {V : Type*} {G : SimpleGraph V} {first last : V}
    (value : V → Bool) (walk : G.Walk first last)
    (hcompatible : ∀ ⦃x y⦄,
      x ∈ walk.support.tail → y ∈ walk.support.tail →
        G.Adj x y → value x = value y) :
    ∀ p ∈ walk.support.tail, value p = value last := by
  cases walk with
  | nil => simp
  | @cons first second last hedge rest =>
      intro p hp
      exact value_eq_end_of_walk value rest
        (by
          intro x y hx hy hxy
          exact hcompatible hx hy hxy)
        p hp

end Geometry

end Tile



end

-- source: Tile.Negative.Counting
section

namespace Tile

namespace Negative

@[simp]
theorem flatArmSlotCapacity_three (scale : ℕ) :
    flatArmSlotCapacity 3 scale = 10 * scale ^ 2 := by
  simp [flatArmSlotCapacity, transverseCrossBlocks]

/-- Padding is injective on lists that fit in the declared capacity. -/
theorem padMovieEntries_injective_of_length_le
    {slots : ℕ} {Label : Type*}
    {first second : List (Fin slots × Label)}
    (hfirst : first.length ≤ slots) (hsecond : second.length ≤ slots)
    (heq : padMovieEntries first = padMovieEntries second) :
    first = second := by
  apply List.ext_getElem?
  intro index
  by_cases hindex : index < slots
  · exact congrFun heq ⟨index, hindex⟩
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by omega)]

end Negative

end Tile



end

-- source: Tile.Blocks.Embedding
section

namespace Tile

namespace Blocks

namespace SliceEmbedding

variable {targetDim simulatorDim : ℕ}

@[simp]
theorem project_embed_apply (e : SliceEmbedding targetDim simulatorDim)
    (p : Geometry.Position targetDim) :
    e.project (e.embed p) = p :=
  e.project_embed p

end SliceEmbedding

end Blocks

end Tile



end

-- source: Tile.Blocks.Index
section

namespace Tile

namespace Blocks

@[simp]
theorem scaleVector_neg {d : ℕ} (scale : ℕ+)
    (k : Geometry.Position d) :
    scaleVector scale (-k) = -scaleVector scale k := by
  ext i
  simp [scaleVector]

/-- Translating backward by a scale-aligned macroblock vector subtracts that
macroblock vector from the block address. -/
theorem blockIndex_translate_neg_scale {d : ℕ} (scale : ℕ+)
    (k p : Geometry.Position d) :
    blockIndex scale
        (Geometry.Position.translate (-scaleVector scale k) p) =
      Geometry.Position.translate (-k) (blockIndex scale p) := by
  rw [← scaleVector_neg]
  exact blockIndex_translate_scale scale (-k) p

end Blocks

end Tile



end

-- source: Tile.Geometry.Face
section

namespace Tile

namespace Geometry

namespace Face

/-- Translation of oriented faces is injective. -/
theorem translate_injective {d : ℕ} (v : Position d) :
    Function.Injective (translate v) := by
  intro first second heq
  apply Face.ext
  · exact Position.translate_injective v
      (congrArg Face.cell heq)
  · simpa [translate] using congrArg Face.direction heq

@[simp]
theorem translate_neg {d : ℕ} (v : Position d) (f : Face d) :
    (f.translate v).translate (-v) = f := by
  apply Face.ext
  · simp [translate, Position.translate]
  · rfl

@[simp]
theorem translate_neg_left {d : ℕ} (v : Position d) (f : Face d) :
    (f.translate (-v)).translate v = f := by
  simpa using translate_neg (-v) f

end Face

end Geometry

end Tile



end

-- source: Tile.Geometry.Reachability
section

namespace Tile

namespace Geometry

/-- If every edge of a new relation is either old or exceptional, then every
new-relation path is wholly old or contains an exceptional edge.  This is the
graph-theoretic kernel behind locating the first newly completed visual path. -/
theorem reflTransGen_old_or_exceptional {α : Type*}
    {old new exceptional : α → α → Prop}
    (hedge : ∀ ⦃x y⦄, new x y → old x y ∨ exceptional x y)
    {x y : α} (hpath : Relation.ReflTransGen new x y) :
    Relation.ReflTransGen old x y ∨ ∃ first second, exceptional first second := by
  induction hpath with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | tail hprefix hlast ih =>
      rcases ih with hold | ⟨u, v, hexceptional⟩
      · rcases hedge hlast with holdLast | hexceptional
        · exact Or.inl (hold.tail holdLast)
        · exact Or.inr ⟨_, _, hexceptional⟩
      · exact Or.inr ⟨u, v, hexceptional⟩

end Geometry

end Tile



end

-- source: Tile.Geometry.Separator
section

namespace Tile

namespace Geometry

namespace Window

namespace FiniteOverride

/-- Anchor translation is exactly generic window translation globally. -/
theorem toWindow_translate {d : ℕ} (v : Position d)
    (descriptor : FiniteOverride d) :
    (descriptor.translate v).toWindow = descriptor.toWindow.translate v := by
  funext p
  have hp : p = Position.translate v (Position.translate (-v) p) := by simp
  rw [hp, toWindow_translate_apply, Window.translate_apply]

end FiniteOverride

namespace HalfspaceOverride

end HalfspaceOverride

end Window

end Geometry

end Tile



end

-- source: Tile.Assembly.Omega
section

namespace Tile

namespace Configuration

namespace OmegaChain

variable {location payload : Type*}

/-- Each single cell has stabilized by some finite stage.  Empty limit cells
are empty at every stage; occupied limit cells stabilize from their first
appearance onward. -/
theorem eventually_eq_limit (chain : OmegaChain location payload)
    (p : location) :
    ∃ N, ∀ n, N ≤ n → chain.state n p = chain.limit p := by
  cases hlimit : chain.limit p with
  | none =>
      refine ⟨0, ?_⟩
      intro n _
      cases hstage : chain.state n p with
      | none => rfl
      | some value =>
          have := chain.stage_le_limit n p value hstage
          rw [hlimit] at this
          contradiction
  | some value =>
      rcases (chain.limit_eq_some_iff p value).mp hlimit with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hNn
      have hvalue : chain.state n p = some value :=
        chain.mono hNn p value hN
      exact hvalue

/-- Every finite observation region agrees exactly with the omega limit after
one common finite stage. -/
theorem finite_eventually_eq_limit (chain : OmegaChain location payload)
    (region : Finset location) :
    ∃ N, ∀ n, N ≤ n → ∀ p ∈ region,
      chain.state n p = chain.limit p := by
  classical
  induction region using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert p region hp ih =>
      rcases ih with ⟨N, hN⟩
      rcases chain.eventually_eq_limit p with ⟨P, hP⟩
      refine ⟨max N P, ?_⟩
      intro n hn q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hP n ((Nat.le_max_right N P).trans hn)
      · exact hN n ((Nat.le_max_left N P).trans hn) q hq

/-- If an immutable omega union has finite support, then the entire
configuration—not merely each fixed finite observation—has stabilized at one
finite stage. -/
theorem eventually_eq_limit_of_finite_support
    (chain : OmegaChain location payload)
    (hfinite : chain.limit.support.Finite) :
    ∃ N, ∀ n, N ≤ n → chain.state n = chain.limit := by
  classical
  let region : Finset location := hfinite.toFinset
  rcases chain.finite_eventually_eq_limit region with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  funext p
  cases hlimit : chain.limit p with
  | none =>
      cases hstage : chain.state n p with
      | none => rfl
      | some value =>
          have hpersist := chain.stage_le_limit n p value hstage
          rw [hlimit] at hpersist
          contradiction
  | some value =>
      have hp : p ∈ region := by
        change p ∈ hfinite.toFinset
        rw [hfinite.mem_toFinset]
        change chain.limit p ≠ none
        simp [hlimit]
      simpa [hlimit] using hN n hn p hp

end OmegaChain

end Configuration

end Tile



end

-- source: Tile.ATAM.Binding
section

namespace Tile

namespace ATAM

/-- A post-placement bond avoiding the fresh cell was already present before
the placement. -/
theorem Bonded.of_place_of_away {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {p x y : Geometry.Position d}
    {tile : TileType d PortState}
    (hbonded : Bonded law (assembly.place p tile) x y)
    (hx : x ≠ p) (hy : y ≠ p) :
    Bonded law assembly x y := by
  rcases hbonded with ⟨face, hcell, hneighbor, hpositive⟩
  refine ⟨face, hcell, hneighbor, ?_⟩
  unfold PositiveBond at hpositive ⊢
  rw [faceStrength_place_of_away law assembly p tile face
    (fun heq => hx (hcell.symm.trans heq))
    (fun heq => hy (hneighbor.symm.trans heq))] at hpositive
  exact hpositive

/-- Every bond after a one-cell placement is old or incident to the fresh
cell. -/
theorem Bonded.place_old_or_incident {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {p x y : Geometry.Position d}
    {tile : TileType d PortState}
    (hbonded : Bonded law (assembly.place p tile) x y) :
    Bonded law assembly x y ∨ x = p ∨ y = p := by
  by_cases hx : x = p
  · exact Or.inr (Or.inl hx)
  · by_cases hy : y = p
    · exact Or.inr (Or.inr hy)
    · exact Or.inl (hbonded.of_place_of_away hx hy)

end ATAM

end Tile



end

-- source: Tile.Blocks.Content
section

namespace Tile

namespace Blocks

/-- Physical subconfiguration extension induces pointwise block-content
extension. -/
theorem extract_mono {d : ℕ} {payload : Type*} (scale : ℕ+)
    {small large : Configuration (Geometry.Position d) payload}
    (hsub : Configuration.IsSubconfiguration small large)
    (q : Geometry.Position d) :
    Configuration.IsSubconfiguration (extract scale small q)
      (extract scale large q) := by
  intro r value hvalue
  exact hsub (cellOf scale q r) value hvalue

/-- Placing a cell outside a macroblock leaves that block's extracted content
literally unchanged. -/
theorem extract_place_of_blockIndex_ne {d : ℕ} {payload : Type*}
    (scale : ℕ+) (c : Configuration (Geometry.Position d) payload)
    (p : Geometry.Position d) (value : payload) (q : Geometry.Position d)
    (hblock : blockIndex scale p ≠ q) :
    extract scale (c.place p value) q = extract scale c q := by
  funext offset
  rw [extract_apply, extract_apply]
  have hcell : cellOf scale q offset ≠ p := by
    intro heq
    apply hblock
    have hindex := congrArg (blockIndex scale) heq
    simpa using hindex.symm
  exact Configuration.place_of_ne c value hcell

/-- Moving a block index by `k` moves each of its cells by exactly the scaled
physical vector. -/
theorem cellOf_translate_block {d : ℕ} (scale : ℕ+)
    (k q : Geometry.Position d) (r : Offset d scale) :
    cellOf scale (Geometry.Position.translate k q) r =
      Geometry.Position.translate (scaleVector scale k) (cellOf scale q r) := by
  ext i
  simp only [cellOf, Geometry.Position.translate_apply, scaleVector]
  ring

end Blocks

namespace Configuration.OmegaChain

end Configuration.OmegaChain

end Tile



end

-- source: Tile.Blocks.Representation
section

namespace Tile

namespace Blocks

namespace Representation

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

/-- Extending a simulator configuration can never change an already decoded
target tile. -/
theorem represented_mono
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {small large : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsub : Configuration.IsSubconfiguration small large) :
    Configuration.IsSubconfiguration (R.represented slice small)
      (R.represented slice large) := by
  intro q target htarget
  exact R.valid (extract_mono scale hsub (slice.embed q)) htarget

/-- A target coordinate is represented exactly when its canonical simulator
block decodes to some tile. -/
theorem mem_represented_support_iff
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (q : Geometry.Position targetDim) :
    q ∈ (R.represented slice simulator).support ↔
      ∃ target, R.decode (extract scale simulator (slice.embed q)) = some target := by
  change R.decode (extract scale simulator (slice.embed q)) ≠ none ↔ _
  constructor
  · intro hoccupied
    cases hdecode : R.decode (extract scale simulator (slice.embed q)) with
    | none => exact (hoccupied hdecode).elim
    | some target => exact ⟨target, rfl⟩
  · rintro ⟨target, hdecode⟩
    rw [hdecode]
    simp

end Representation

end Blocks

end Tile



end

-- source: Tile.Blocks.Clean
section

namespace Tile

namespace Blocks

namespace WithinOneFace

end WithinOneFace

/-- Membership in the executable neighborhood has exactly the abstract
same-or-face-adjacent meaning. -/
theorem mem_faceNeighborhood_iff {d : ℕ}
    (p q : Geometry.Position d) :
    p ∈ faceNeighborhood q ↔ WithinOneFace p q := by
  constructor
  · intro hp
    rcases Finset.mem_insert.mp hp with heq | hp
    · exact Or.inl heq
    · rcases Finset.mem_image.mp hp with ⟨direction, _, hdirection⟩
      apply Or.inr
      simpa [hdirection] using (Geometry.Adjacent.of_step q direction).symm
  · rintro (rfl | hadj)
    · exact Finset.mem_insert_self _ _
    · rcases hadj.symm with ⟨direction, hdirection⟩
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr
        ⟨direction, Finset.mem_univ _, hdirection.symm⟩

theorem mem_nearBlocks_iff {simulatorDim targetDim : ℕ}
    (slice : SliceEmbedding targetDim simulatorDim)
    (targetCells : Finset (Geometry.Position targetDim))
    (p : Geometry.Position simulatorDim) :
    p ∈ nearBlocks slice targetCells ↔
      ∃ q ∈ targetCells, WithinOneFace p (slice.embed q) := by
  simp only [nearBlocks, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hp⟩
    exact ⟨q, hq, (mem_faceNeighborhood_iff p (slice.embed q)).mp hp⟩
  · rintro ⟨q, hq, hp⟩
    exact ⟨q, hq, (mem_faceNeighborhood_iff p (slice.embed q)).mpr hp⟩

/-- Finite physical support has a uniform upper bound on each macroblock
coordinate.  The bound is obtained from the finite image of the support under
the Euclidean block-address map. -/
theorem exists_blockIndex_axis_upperBound
    {simulatorDim : ℕ} {simulatorTile : Type*}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsupport : simulator.support.Finite) (scale : ℕ+)
    (axis : Fin simulatorDim) :
    ∃ bound : ℤ, ∀ cell ∈ simulator.support,
      blockIndex scale cell axis ≤ bound := by
  let coordinates : Set ℤ :=
    (fun cell => blockIndex scale cell axis) '' simulator.support
  have hfinite : coordinates.Finite := hsupport.image _
  rcases hfinite.exists_le with ⟨bound, hbound⟩
  refine ⟨bound, ?_⟩
  intro cell hcell
  exact hbound _ ⟨cell, hcell, rfl⟩

/-- No block strictly beyond a support bound can be occupied.  This is the
semantic replacement for choosing a diagram far enough east of a fixed finite
seed. -/
theorem not_occupiedBlock_of_axis_gt_upperBound
    {simulatorDim : ℕ} {simulatorTile : Type*}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {scale : ℕ+} {axis : Fin simulatorDim} {bound : ℤ}
    (hbound : ∀ cell ∈ simulator.support,
      blockIndex scale cell axis ≤ bound)
    {block : Geometry.Position simulatorDim} (hfar : bound < block axis) :
    ¬OccupiedBlock scale simulator block := by
  intro hoccupied
  rcases (occupiedBlock_iff_exists_physical simulator block).mp hoccupied with
    ⟨cell, hcellBlock, hcellSupport⟩
  have hindex : blockIndex scale cell = block :=
    (mem_cells_iff scale block cell).mp hcellBlock
  have hle := hbound cell hcellSupport
  rw [hindex] at hle
  omega

/-- An unoccupied macroblock has the literal empty finite content. -/
theorem extract_eq_empty_of_not_occupiedBlock
    {simulatorDim : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {p : Geometry.Position simulatorDim}
    (hempty : ¬OccupiedBlock scale simulator p) :
    extract scale simulator p = Configuration.empty := by
  funext offset
  cases hvalue : extract scale simulator p offset with
  | none => rfl
  | some value =>
      have hoffset : offset ∈ (extract scale simulator p).support := by
        change extract scale simulator p offset ≠ none
        rw [hvalue]
        simp
      exact (hempty ⟨offset, hoffset⟩).elim

/-- Finite physical and represented support force the decoder to leave the
empty block undefined.  Otherwise every empty canonical block would decode to
the same tile, producing infinitely many represented cells. -/
theorem Representation.emptyUndefined_of_finite_supports
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    [Infinite (Geometry.Position targetDim)]
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (hsimulator : simulator.support.Finite)
    (hrepresented : (R.represented slice simulator).support.Finite) :
    R.EmptyUndefined := by
  classical
  let sampledOccupied : Set (Geometry.Position targetDim) :=
    (fun cell => slice.project (blockIndex scale cell)) '' simulator.support
  have hsampled : sampledOccupied.Finite := hsimulator.image _
  have hbad :
      ((R.represented slice simulator).support ∪ sampledOccupied).Finite :=
    hrepresented.union hsampled
  rcases hbad.exists_notMem with ⟨q, hq⟩
  have hqRepresented : q ∉ (R.represented slice simulator).support := by
    intro hmem
    exact hq (Or.inl hmem)
  have hqSampled : q ∉ sampledOccupied := by
    intro hmem
    exact hq (Or.inr hmem)
  have hqEmpty : ¬OccupiedBlock scale simulator (slice.embed q) := by
    intro hoccupied
    rcases (occupiedBlock_iff_exists_physical simulator
      (slice.embed q)).mp hoccupied with ⟨cell, hcellBlock, hcellSupport⟩
    apply hqSampled
    refine ⟨cell, hcellSupport, ?_⟩
    have hindex := (mem_cells_iff scale (slice.embed q) cell).mp hcellBlock
    change slice.project (blockIndex scale cell) = q
    rw [hindex, slice.project_embed_apply]
  have hextract :
      extract scale simulator (slice.embed q) = Configuration.empty :=
    extract_eq_empty_of_not_occupiedBlock hqEmpty
  have hdecode : R.represented slice simulator q = none := by
    cases hvalue : R.represented slice simulator q with
    | none => rfl
    | some target =>
        apply False.elim
        apply hqRepresented
        change R.represented slice simulator q ≠ none
        rw [hvalue]
        simp
  change R.decode (extract scale simulator (slice.embed q)) = none at hdecode
  rw [hextract] at hdecode
  exact hdecode

/-- With an empty-undefined decoder, every represented target tile is backed
by an actually occupied canonical simulator macroblock. -/
theorem Representation.occupiedBlock_of_mem_represented_support
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (hempty : R.EmptyUndefined) {q : Geometry.Position targetDim}
    (hq : q ∈ (R.represented slice simulator).support) :
    OccupiedBlock scale simulator (slice.embed q) := by
  by_contra hnot
  have hextract :
      extract scale simulator (slice.embed q) = Configuration.empty :=
    extract_eq_empty_of_not_occupiedBlock hnot
  rcases (R.mem_represented_support_iff slice simulator q).mp hq with
    ⟨target, hdecode⟩
  rw [hextract, hempty] at hdecode
  contradiction

/-- A finite physical assembly has a finite decoded image once empty blocks
are required to decode as empty.  This is the precise replacement for the
visual assumption that only drawn macroblocks can carry represented tiles:
every represented coordinate is charged to an occupied physical cell in its
canonical macroblock. -/
theorem Representation.finite_represented_support_of_finite_support
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (hempty : R.EmptyUndefined) (hsimulator : simulator.support.Finite) :
    (R.represented slice simulator).support.Finite := by
  classical
  apply (hsimulator.image
    (fun cell => slice.project (blockIndex scale cell))).subset
  intro q hq
  have hoccupied := R.occupiedBlock_of_mem_represented_support
    slice simulator hempty hq
  rcases (occupiedBlock_iff_exists_physical simulator
      (slice.embed q)).mp hoccupied with
    ⟨cell, hcellBlock, hcellSupport⟩
  refine ⟨cell, hcellSupport, ?_⟩
  have hindex : blockIndex scale cell = slice.embed q :=
    (mem_cells_iff scale (slice.embed q) cell).mp hcellBlock
  change slice.project (blockIndex scale cell) = q
  rw [hindex, slice.project_embed_apply]

/-- If placing one physical tile makes a previously empty macroblock
occupied, the fresh cell belongs to exactly that macroblock. -/
theorem OccupiedBlock.blockIndex_of_place_of_not_occupied
    {d : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    {assembly : Configuration (Geometry.Position d) simulatorTile}
    {cell : Geometry.Position d} {tile : simulatorTile}
    {block : Geometry.Position d}
    (hafter : OccupiedBlock scale (assembly.place cell tile) block)
    (hbefore : ¬OccupiedBlock scale assembly block) :
    blockIndex scale cell = block := by
  rcases (occupiedBlock_iff_exists_physical
    (assembly.place cell tile) block).mp hafter with
    ⟨witness, hwitnessBlock, hwitnessOccupied⟩
  by_cases hwitness : witness = cell
  · subst witness
    exact (mem_cells_iff scale block cell).mp hwitnessBlock
  · have hold : witness ∈ assembly.support := by
      change assembly witness ≠ none
      rw [← Configuration.place_of_ne assembly tile hwitness]
      exact hwitnessOccupied
    apply False.elim
    apply hbefore
    exact (occupiedBlock_iff_exists_physical assembly block).mpr
      ⟨witness, hwitnessBlock, hold⟩

/-- If the macroblock containing a physical cell is empty, that particular
cell is vacant.  This is the direct bridge from a geometric empty-block
certificate to a one-tile replay freshness obligation. -/
theorem vacant_of_not_occupiedBlock
    {d : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    {assembly : Configuration (Geometry.Position d) simulatorTile}
    {cell : Geometry.Position d}
    (hempty : ¬OccupiedBlock scale assembly (blockIndex scale cell)) :
    Configuration.Vacant assembly cell := by
  cases hcell : assembly cell with
  | none => exact hcell
  | some tile =>
      exact (hempty ((occupiedBlock_iff_exists_physical assembly
        (blockIndex scale cell)).mpr
        ⟨cell, (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl,
          by simp [Configuration.support, hcell]⟩)).elim

/-- Clean mapping to a finite represented support forces the entire simulator
configuration to be finite.  The proof first bounds occupied macroblocks by a
finite full-grid face neighborhood and then expands each finite macroblock.
This is the drawing-free finiteness argument used when an omega production has
a finite decoded image. -/
theorem finite_support_of_mapsCleanlyTo
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    (htarget : target.support.Finite) : simulator.support.Finite := by
  classical
  rcases hclean with horigin | hregular
  · apply (cells scale (Geometry.Position.origin :
        Geometry.Position simulatorDim)).finite_toSet.subset
    intro cell hcell
    have hoccupied :
        OccupiedBlock scale simulator (blockIndex scale cell) :=
      (occupiedBlock_iff_exists_physical simulator
        (blockIndex scale cell)).mpr
        ⟨cell, (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl,
          hcell⟩
    have hindex := horigin (blockIndex scale cell) hoccupied
    exact (mem_cells_iff scale Geometry.Position.origin cell).mpr hindex
  · let targetCells : Finset (Geometry.Position targetDim) := htarget.toFinset
    let macroblocks : Finset (Geometry.Position simulatorDim) :=
      nearBlocks slice targetCells
    let region : Finset (Geometry.Position simulatorDim) :=
      physicalCells scale macroblocks
    apply region.finite_toSet.subset
    intro cell hcell
    have hoccupied :
        OccupiedBlock scale simulator (blockIndex scale cell) :=
      (occupiedBlock_iff_exists_physical simulator
        (blockIndex scale cell)).mpr
        ⟨cell, (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl,
          hcell⟩
    rcases hregular (blockIndex scale cell) hoccupied with
      ⟨q, hq, hface⟩
    have hqFinite : q ∈ targetCells := by
      simpa [targetCells] using hq
    have hblock : blockIndex scale cell ∈ macroblocks := by
      exact (mem_nearBlocks_iff slice targetCells _).mpr
        ⟨q, hqFinite, hface⟩
    exact (mem_physicalCells_iff scale macroblocks cell).mpr
      ⟨blockIndex scale cell, hblock,
        (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl⟩

end Blocks

end Tile



end

-- source: Tile.ATAM.System
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A finite one-tile history preserves finiteness of support.  This is a
property of standard aTAM growth, not of the model-neutral dynamics layer. -/
theorem FiniteProduces.finite_support (S : System d Label)
    {before after : S.State} (hproduces : S.FiniteProduces before after)
    (hbefore : before.1.support.Finite) : after.1.support.Finite := by
  change Relation.ReflTransGen S.OneStep before after at hproduces
  induction hproduces with
  | refl => exact hbefore
  | @tail middle finish hprefix hstep ih =>
      rcases hstep with ⟨p, tile, _htile, _hfree, hfinish⟩
      rw [hfinish, Configuration.support_place]
      exact ih.insert p

/-- Every finite production from the fixed finite seed has finite support. -/
theorem FiniteProduces.finite_support_of_seed (S : System d Label)
    {after : S.State} (hproduces : S.FiniteProduces S.seedState after) :
    after.1.support.Finite :=
  hproduces.finite_support S S.seed_finite

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.Sequence
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace OmegaSequence

/-- A finite-support omega result has already appeared exactly at one finite
stage, and all later stages are equal to it. -/
theorem finite_result_stabilizes (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial)
    (hfinite : (run.limitState S).1.support.Finite) :
    ∃ N, ∀ n, N ≤ n → run.state n = run.limitState S := by
  have hrawFinite : (run.limitRaw S).support.Finite := hfinite
  rcases (run.toOmegaChain S).eventually_eq_limit_of_finite_support
      hrawFinite with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  apply Subtype.ext
  exact hN n hn

end OmegaSequence

theorem FiniteProduces.toProduces (S : System d Label) {before after : S.State}
    (h : S.FiniteProduces before after) : S.Produces before after :=
  Or.inl h

/-- An omega production with finite-support result is in fact witnessed by a
finite prefix. -/
theorem OmegaProduces.toFiniteProduces_of_finite_result
    (S : System d Label) {before after : S.State}
    (h : S.OmegaProduces before after)
    (hfinite : after.1.support.Finite) :
    S.FiniteProduces before after := by
  rcases h with ⟨run, hresult⟩
  subst after
  rcases run.finite_result_stabilizes S hfinite with ⟨N, hN⟩
  change S.dynamics.FiniteProduces before (run.limitState S)
  rw [← hN N (Nat.le_refl N)]
  exact run.finiteProduces_state N

/-- Every broad production ending in finite support admits a finite history. -/
theorem Produces.toFiniteProduces_of_finite_result
    (S : System d Label) {before after : S.State}
    (h : S.Produces before after)
    (hfinite : after.1.support.Finite) :
    S.FiniteProduces before after := by
  rcases h with hfiniteProduce | homega
  · exact hfiniteProduce
  · exact homega.toFiniteProduces_of_finite_result S hfinite

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.FiniteRun
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PlacementRun

/-- Forget explicit placement labels to recover ordinary finite production. -/
theorem toFiniteProduces (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    S.FiniteProduces before finish := by
  induction run with
  | nil => exact Relation.ReflTransGen.refl
  | @cons before finish placement rest enabled tail ih =>
      exact (Relation.ReflTransGen.single
        (S.canAttach_oneStep before placement.position placement.tile enabled)).trans ih

/-- A finite run from a state not satisfying `P` to one satisfying `P`
contains an exact first transition into `P`.  The theorem exposes both run
fragments and the genuine enabled placement at the boundary; no decidability
or monotonicity assumption on `P` is required. -/
theorem exists_first_transition (S : System d Label)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    (P : S.State → Prop) (hstart : ¬P start) (hfinish : P finish) :
    ∃ (leading : List S.Placement) (placement : S.Placement)
        (trailing : List S.Placement) (before : S.State)
        (enabled : S.CanAttach before placement.position placement.tile),
      placements = leading ++ placement :: trailing ∧
        S.PlacementRun start leading before ∧
          ¬P before ∧
            P (S.attachState before placement.position placement.tile enabled) ∧
              S.PlacementRun
                (S.attachState before placement.position placement.tile enabled)
                trailing finish := by
  classical
  induction run with
  | nil => exact (hstart hfinish).elim
  | @cons before finish first rest firstEnabled tail ih =>
      let next := S.attachState before first.position first.tile firstEnabled
      by_cases hnext : P next
      · refine ⟨[], first, rest, before, firstEnabled, rfl,
          PlacementRun.nil before, hstart, hnext, ?_⟩
        exact tail
      · rcases ih hnext hfinish with
          ⟨leading, placement, trailing, middle, enabled, hrest,
            hleading, hmiddle, hafter, htrailing⟩
        refine ⟨first :: leading, placement, trailing, middle, enabled, ?_, ?_,
          hmiddle, hafter, htrailing⟩
        · simp only [List.cons_append, hrest]
        · exact PlacementRun.cons firstEnabled hleading

end PlacementRun

end System

end ATAM

end Tile



end

-- source: Tile.Witness.T18.Shape
section

namespace Tile

namespace Witness

namespace T18

open ATAM

@[simp] theorem north_step : north.step = point 0 1 := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

@[simp] theorem south_step : south.step = point 0 (-1) := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

@[simp] theorem west_step : west.step = point (-1) 0 := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

@[simp]
theorem translate_north (x y : ℤ) :
    Geometry.Position.translate north.step (point x y) = point x (y + 1) := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨by simp, by
    simp [Geometry.Position.translate]
    omega⟩

@[simp]
theorem translate_south (x y : ℤ) :
    Geometry.Position.translate south.step (point x y) = point x (y - 1) := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨by simp, by
    simp [Geometry.Position.translate]
    omega⟩

theorem initialShape_valid : initialShape.Valid := trivial

theorem tailValue_roleTrack {tail : TailStage} {p : Geometry.Position 2}
    {role : Role} (hvalue : tailValue tail p = some role) :
    role.track = .tail := by
  cases tail <;> simp [tailValue] at hvalue <;> aesop

theorem tailValue_axis {tail : TailStage} {p : Geometry.Position 2}
    {role : Role} (hvalue : tailValue tail p = some role) :
    0 < p 0 ∧ p 1 = 0 := by
  cases tail <;> simp [tailValue] at hvalue <;> aesop <;> omega

@[simp]
theorem initialShape_assembly : shapeAssembly initialShape = rawSeed := by
  funext p
  by_cases hp : p = Geometry.Position.origin
  · subst p
    simp [shapeAssembly, roleAt]
  · simp [shapeAssembly, roleAt, initialShape, topValue, bottomValue,
      tailValue, hp]

/-- Abstract transitions cannot violate the only cross-branch invariant. -/
theorem Next.valid {before after : Shape} {p : Geometry.Position 2}
    {role : Role} (hnext : Next before p role after)
    (hvalid : before.Valid) : after.Valid := by
  cases hnext <;> simp_all [Shape.Valid]
  all_goals
    rename_i n other tail
    cases tail <;> simp_all

end T18

end Witness

end Tile



end

-- source: Tile.ATAM.Replay
section

namespace Tile

namespace ATAM

/-- A positive binding-graph edge together with the endpoint tile values is
exactly an oriented positive replay step from the second endpoint back to the
first.  This removes a recurring diagram-level orientation conversion from
later replay arguments. -/
theorem PositiveRouteStep.of_bonded {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState}
    {parentPosition childPosition : Geometry.Position d}
    {parentTile childTile : TileType d PortState}
    (hparent : assembly parentPosition = some parentTile)
    (hchild : assembly childPosition = some childTile)
    (hbonded : Bonded law assembly parentPosition childPosition) :
    PositiveRouteStep law (parentPosition, parentTile)
      (childPosition, childTile) := by
  rcases hbonded with ⟨face, hcell, hneighbor, hpositive⟩
  refine ⟨face.direction.opposite, ?_, ?_⟩
  · rw [← hneighbor, ← hcell]
    exact face.mate_neighbor
  · unfold PositiveBond faceStrength at hpositive
    rw [hcell, hneighbor, hparent, hchild] at hpositive
    rw [bondStrength_reverse]
    exact hpositive

/-- Common translation preserves a labeled positive replay step. -/
theorem PositiveRouteStep.translate {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {parent child : Geometry.Position d × TileType d PortState}
    (v : Geometry.Position d) (hstep : PositiveRouteStep law parent child) :
    PositiveRouteStep law
      (Geometry.Position.translate v parent.1, parent.2)
      (Geometry.Position.translate v child.1, child.2) := by
  rcases hstep with ⟨direction, hposition, hstrength⟩
  refine ⟨direction, ?_, hstrength⟩
  ext i
  have hi := congrFun hposition i
  simp only [Geometry.Position.translate_apply] at hi ⊢
  omega

/-- Translate every coordinate of a labeled positive path by one common
vector, preserving tile labels and oriented positive bonds. -/
theorem PositiveLabeledPath.translate {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {parent : Geometry.Position d × TileType d PortState}
    {tail : List (Geometry.Position d × TileType d PortState)}
    (v : Geometry.Position d) (hpath : PositiveLabeledPath law parent tail) :
    PositiveLabeledPath law
      (Geometry.Position.translate v parent.1, parent.2)
      (tail.map fun node =>
        (Geometry.Position.translate v node.1, node.2)) := by
  induction hpath with
  | nil => exact .nil _
  | cons hstep _ ih =>
      exact .cons (hstep.translate v) ih

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- One explicitly oriented predecessor bond reaching the system threshold
enables a fresh inventory tile at any temperature. -/
theorem CanAttach.of_thresholdRouteStep (S : System d Label)
    (current : S.State)
    {parent child : Geometry.Position d × TileType d (GluePort Label)}
    (hparent : current.1 parent.1 = some parent.2)
    (hchildInventory : child.2 ∈ S.tileSet)
    (hchildFree : Configuration.Vacant current.1 child.1)
    (hroute : ThresholdRouteStep S.temperature
      S.glue.interactionLaw parent child) :
    S.CanAttach current child.1 child.2 := by
  rcases hroute with ⟨direction, hposition, hstrength⟩
  refine ⟨hchildInventory,
    enabledAt_of_singleSideSufficient hchildFree ⟨direction, ?_⟩⟩
  unfold contribution
  rw [hposition, hparent]
  exact hstrength

/-- A fully labeled, collision-free positive-bond route can be replayed from
an occupied endpoint at temperature one.  Besides placing every listed tile,
the returned history is pointwise unchanged off the route.  The latter clause
lets geometric consumers prove that a local replay cannot silently modify a
distant macroblock. -/
theorem replayPositivePath (S : System d Label)
    (htemperature : S.TemperatureOne) (current : S.State)
    (parent : Geometry.Position d × TileType d (GluePort Label))
    (tail : List (Geometry.Position d × TileType d (GluePort Label)))
    (hparent : current.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hnodup : (tail.map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet)
    (hvacant : ∀ node ∈ tail,
      Configuration.Vacant current.1 node.1) :
    ∃ finish : S.State,
      S.FiniteProduces current finish ∧
        (∀ node ∈ tail, finish.1 node.1 = some node.2) ∧
          ∀ p, p ∉ tail.map Prod.fst → finish.1 p = current.1 p := by
  induction tail using List.rec generalizing current parent with
  | nil => exact ⟨current, Relation.ReflTransGen.refl, by simp, by simp⟩
  | cons child rest ih =>
      cases hchain with
      | cons hroute hchainRest =>
          have hchildFree : Configuration.Vacant current.1 child.1 :=
            hvacant child (by simp)
          have hchildInventory : child.2 ∈ S.tileSet :=
            hinventory child (by simp)
          have hattach : S.CanAttach current child.1 child.2 :=
            CanAttach.of_positiveRouteStep S htemperature current hparent
              hchildInventory hchildFree hroute
          let next := S.attachState current child.1 child.2 hattach
          have hcurrentStep : S.OneStep current next :=
            S.canAttach_oneStep current child.1 child.2 hattach
          have hchildAtNext : next.1 child.1 = some child.2 := by
            rw [S.attachState_val]
            exact Configuration.place_same current.1 child.1 child.2
          have hnodupParts : child.1 ∉ rest.map Prod.fst ∧
              (rest.map Prod.fst).Nodup := by
            simpa using (List.nodup_cons.mp hnodup)
          have hrestVacant : ∀ node ∈ rest,
              Configuration.Vacant next.1 node.1 := by
            intro node hnode
            have hne : node.1 ≠ child.1 := by
              intro heq
              apply hnodupParts.1
              exact List.mem_map.mpr ⟨node, hnode, heq⟩
            rw [S.attachState_val]
            unfold Configuration.Vacant
            rw [Configuration.place_of_ne current.1 child.2 hne]
            exact hvacant node (List.mem_cons_of_mem child hnode)
          have hrestInventory : ∀ node ∈ rest, node.2 ∈ S.tileSet := by
            intro node hnode
            exact hinventory node (List.mem_cons_of_mem child hnode)
          rcases ih next child hchildAtNext hchainRest hnodupParts.2
              hrestInventory hrestVacant with
            ⟨finish, hnextFinish, hrestPlaced, hrestUnchanged⟩
          have hnextSubFinish := hnextFinish.isSubconfiguration S
          refine ⟨finish,
            (Relation.ReflTransGen.single hcurrentStep).trans hnextFinish,
            ?_, ?_⟩
          · intro node hnode
            rcases List.mem_cons.mp hnode with hEq | hnode
            · subst node
              exact hnextSubFinish child.1 child.2 hchildAtNext
            · exact hrestPlaced node hnode
          · intro p hp
            have hpParts : p ≠ child.1 ∧ p ∉ rest.map Prod.fst := by
              simpa using hp
            calc
              finish.1 p = next.1 p := hrestUnchanged p hpParts.2
              _ = current.1 p := by
                rw [S.attachState_val]
                exact Configuration.place_of_ne current.1 child.2 hpParts.1

end System

end ATAM

end Tile



end

-- source: Tile.Negative.ThreeD.Critical
section

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

/-- A box cell is a collar cell at macro-row `0` and its own macro-height. -/
theorem inCriticalBox3_implies_inCriticalCollar3
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale column p) :
    InCriticalCollar3 scale column p := by
  obtain ⟨z, hzlower, hzupper, hp⟩ := hp
  exact ⟨0, z, by omega, by omega, hzlower, hzupper, hp⟩

/-- Every cell of the complete replay region lies in macro-row `-1`, `0` or
`1`.  In particular replay can never touch either arm lane at macro-row `±3`.
The bound is independent of the critical column, of the scale, and — this is
the new content in three dimensions — of the macro-height. -/
theorem InCriticalReplayRegion3.blockRow_bounds
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale column p) :
    -1 ≤ Blocks.blockIndex scale p 1 ∧
      Blocks.blockIndex scale p 1 ≤ 1 := by
  rcases hp with ⟨y, z, hylower, hyupper, _, _, hwest | heast⟩ |
    ⟨z, _, _, hflagpole⟩
  · rw [hwest]; simpa using ⟨hylower, hyupper⟩
  · rw [heast]; simpa using ⟨hylower, hyupper⟩
  · rw [hflagpole]; simp

/-- The macro-row filter actually consumed by the replay layer: the replay
region is disjoint from the two arm lanes at macro-rows `3` and `-3`. -/
theorem InCriticalReplayRegion3.blockRow_ne_three
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale column p) :
    Blocks.blockIndex scale p 1 ≠ 3 ∧
      Blocks.blockIndex scale p 1 ≠ -3 := by
  have hbounds := hp.blockRow_bounds
  omega

/-- The fresh tile of a port incidence lies in the eighteen-block collar.

This is the one proof with genuinely new three-dimensional content: when the
fresh tile is the *external* endpoint, its macroblock is the box cell's
macroblock shifted by one macro-row, so its collar witness must reuse the box
cell's own macro-height `z`.  A collar restricted to the decoded `z = 0` slice
would make this statement false — take the box cell in the keystone shadow
`![column, 0, 1]` and the neighbour in `![column, 1, 1]`. -/
theorem PortIncident3.child_inCriticalCollar3
    {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {before : RawAssembly 3 PortState} {child : Geometry.Position 3}
    {tile : TileType 3 PortState} {sign : Geometry.AxisSign}
    (incident : PortIncident3 scale column law before child tile sign) :
    InCriticalCollar3 scale column child := by
  rcases incident.incident with hcell | hneighbor
  · rw [← hcell]
    exact inCriticalBox3_implies_inCriticalCollar3 incident.cell_in_box
  · rw [← hneighbor]
    obtain ⟨z, hzlower, hzupper, hbox⟩ := incident.cell_in_box
    refine ⟨sign.coefficient, z, ?_, ?_, hzlower, hzupper, ?_⟩
    · cases sign <;> simp [Geometry.AxisSign.coefficient]
    · cases sign <;> simp [Geometry.AxisSign.coefficient]
    · rcases hbox with hwest | heast
      · left
        calc
          Blocks.blockIndex scale incident.neighbor =
              Geometry.Position.translate ![0, sign.coefficient, 0]
                (Blocks.blockIndex scale incident.cell) :=
            incident.neighbor_block
          _ = ![column - 1, sign.coefficient, z] := by
            rw [hwest]
            funext i
            fin_cases i <;> simp
      · right
        calc
          Blocks.blockIndex scale incident.neighbor =
              Geometry.Position.translate ![0, sign.coefficient, 0]
                (Blocks.blockIndex scale incident.cell) :=
            incident.neighbor_block
          _ = ![column, sign.coefficient, z] := by
            rw [heast]
            funext i
            fin_cases i <;> simp

/-- Whatever the cause, the fresh tile lies in the eighteen-block collar. -/
theorem BoxCriticalCause3.child_inCriticalCollar3
    {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {before : RawAssembly 3 PortState} {child : Geometry.Position 3}
    {tile : TileType 3 PortState}
    (cause : BoxCriticalCause3 scale column law before child tile) :
    InCriticalCollar3 scale column child := by
  cases cause with
  | northPort incident | southPort incident =>
      exact incident.child_inCriticalCollar3
  | internal incident =>
      rcases incident.incident with hfirst | hsecond
      · rw [← hfirst]
        exact inCriticalBox3_implies_inCriticalCollar3 incident.first_in_box
      · rw [← hsecond]
        exact inCriticalBox3_implies_inCriticalCollar3 incident.second_in_box

/-- A one-cell placement can create the first region-complete box connection
only by creating a north-port bond, a south-port bond, or an internal region
bond, and in each case the new bond is explicitly incident to the fresh cell.

The argument is graph-theoretic and dimension-free: if both external port
bonds already existed, then the whole connecting path must contain a bond that
did not exist before (otherwise the event predates the placement), and
`Geometry.reflTransGen_old_or_exceptional` extracts that bond.  Nothing here
enumerates lattice directions, so the four-direction/six-direction difference
between two and three dimensions costs nothing. -/
theorem exists_boxCriticalCause3_of_place
    {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 3 PortState) (child : Geometry.Position 3)
    (tile : TileType 3 PortState)
    (hbefore : ¬BoxPortCritical3 scale column law before)
    (hafter : BoxPortCritical3 scale column law (before.place child tile)) :
    Nonempty (BoxCriticalCause3 scale column law before child tile) := by
  rcases hafter with ⟨northCell, southCell, hnorth, hsouth, hpath⟩
  rcases hnorth with ⟨hnorthBox, northNeighbor, hnorthBond, hnorthBlock⟩
  rcases hsouth with ⟨hsouthBox, southNeighbor, hsouthBond, hsouthBlock⟩
  rcases hnorthBond.place_old_or_incident with hnorthOld | hnorthIncident
  · rcases hsouthBond.place_old_or_incident with hsouthOld | hsouthIncident
    · -- Both port bonds are old, so the fresh cell must lie on the path.
      let oldEdge := Geometry.RestrictedEdge (Bonded law before)
        (InCriticalBox3 scale column)
      let newEdge := Geometry.RestrictedEdge
        (Bonded law (before.place child tile)) (InCriticalBox3 scale column)
      let exceptional : Geometry.Position 3 → Geometry.Position 3 → Prop :=
        fun first second =>
          InCriticalBox3 scale column first ∧
            InCriticalBox3 scale column second ∧
              Bonded law (before.place child tile) first second ∧
                (first = child ∨ second = child)
      have hedge : ∀ ⦃first second⦄, newEdge first second →
          oldEdge first second ∨ exceptional first second := by
        intro first second hnew
        rcases hnew.2.2.place_old_or_incident with hold | hincident
        · exact Or.inl ⟨hnew.1, hnew.2.1, hold⟩
        · exact Or.inr ⟨hnew.1, hnew.2.1, hnew.2.2, hincident⟩
      rcases Geometry.reflTransGen_old_or_exceptional hedge hpath with
          holdPath | ⟨first, second, hexceptional⟩
      · exact (hbefore ⟨northCell, southCell,
          ⟨hnorthBox, northNeighbor, hnorthOld, hnorthBlock⟩,
          ⟨hsouthBox, southNeighbor, hsouthOld, hsouthBlock⟩,
          holdPath⟩).elim
      · exact ⟨.internal {
          first := first
          second := second
          first_in_box := hexceptional.1
          second_in_box := hexceptional.2.1
          bond_after := hexceptional.2.2.1
          incident := hexceptional.2.2.2
        }⟩
    · exact ⟨.southPort {
        cell := southCell
        neighbor := southNeighbor
        cell_in_box := hsouthBox
        bond_after := hsouthBond
        neighbor_block := hsouthBlock
        incident := hsouthIncident
      }⟩
  · exact ⟨.northPort {
      cell := northCell
      neighbor := northNeighbor
      cell_in_box := hnorthBox
      bond_after := hnorthBond
      neighbor_block := hnorthBlock
      incident := hnorthIncident
    }⟩

namespace CriticalStepData3

variable {Label : Type*} [DecidableEq Label] {S : System 3 Label}
  {scale : ℕ+} {column : ℤ} {before : S.State}
  {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}

/-- The stored positive parent is a different lattice site from the fresh
tile, because bonded cells are face-adjacent. -/
theorem parent_ne_child
    (data : CriticalStepData3 S scale column before placement enabled) :
    data.parent ≠ placement.position :=
  data.parent_bond.adjacent.ne

/-- If the stored critical successor realizes condition (1), then its fresh
tile has one of the three exhaustive bond incidences. -/
theorem boxCriticalCause3
    (data : CriticalStepData3 S scale column before placement enabled)
    (hbox : BoxPortCritical3 scale column S.glue.interactionLaw data.after.1) :
    Nonempty (BoxCriticalCause3 scale column S.glue.interactionLaw before.1
      placement.position placement.tile) := by
  have hnotBox :
      ¬BoxPortCritical3 scale column S.glue.interactionLaw before.1 :=
    fun hcritical => data.not_before (Or.inl hcritical)
  rw [after, S.attachState_val] at hbox
  exact exists_boxCriticalCause3_of_place scale column S.glue.interactionLaw
    before.1 placement.position placement.tile hnotBox hbox

/-- Three-dimensional `EastWrapSoleBreak`: if condition (2) is the first
critical event, the fresh tile itself lies in the flagpole macro-column, at
one of the three clean-legal macro-heights.  So that column is the unique
forced break in the otherwise potentially live east wrap.

As in two dimensions the fact is chronological — the previous state had that
particular shell empty — and is not inferred from any distance to the target.
Unlike two dimensions the conclusion is a whole macro-column rather than a
single macroblock, because the event now fires shell by shell. -/
theorem eastWrapSoleBreak3
    (data : CriticalStepData3 S scale column before placement enabled)
    (hflagpole : FlagpoleColumnOccupied3 scale column data.after.1) :
    InFlagpoleColumn3 scale column placement.position := by
  obtain ⟨z, hzlower, hzupper, hocc⟩ := hflagpole
  have hnotFlagpole :
      ¬Blocks.OccupiedBlock scale before.1 ![column + 1, 0, z] :=
    fun hoccupied => data.not_before (Or.inr ⟨z, hzlower, hzupper, hoccupied⟩)
  rw [after, S.attachState_val] at hocc
  exact ⟨z, hzlower, hzupper,
    Blocks.OccupiedBlock.blockIndex_of_place_of_not_occupied hocc
      hnotFlagpole⟩

/-- The fresh tile of either first event lies in the complete finite replay
region: the eighteen-block collar or the three-block flagpole column.  This is
the event taxonomy consumed by the two-directional freshness argument. -/
theorem child_inCriticalReplayRegion3
    (data : CriticalStepData3 S scale column before placement enabled) :
    InCriticalReplayRegion3 scale column placement.position := by
  rcases data.critical_after with hbox | hflagpole
  · rcases data.boxCriticalCause3 hbox with ⟨cause⟩
    exact Or.inl cause.child_inCriticalCollar3
  · exact Or.inr (data.eastWrapSoleBreak3 hflagpole)

end CriticalStepData3

/-- Temperature one turns the enabled critical placement into a stored *old*
positive predecessor: at temperature one a single face already carries the
whole attachment strength, so one specific already-placed neighbour bonds the
fresh tile.

The lattice direction supplied by `enabledAt_one_iff` is used abstractly and
never case-split, so this proof is insensitive to the number of lattice
directions; it reads the same for three dimensions as for two. -/
theorem exists_criticalStepData3_of_enabled
    {Label : Type*} [DecidableEq Label] (S : System 3 Label)
    (htemperature : S.TemperatureOne) (scale : ℕ+) (column : ℤ)
    (before : S.State) (placement : S.Placement)
    (enabled : S.CanAttach before placement.position placement.tile)
    (hbefore : ¬CriticalEvent3 scale column S.glue.interactionLaw before.1)
    (hafter : CriticalEvent3 scale column S.glue.interactionLaw
      (S.attachState before placement.position placement.tile enabled).1) :
    Nonempty (CriticalStepData3 S scale column before placement enabled) := by
  change S.temperature = 1 at htemperature
  have henabledOne : EnabledAt 1 S.glue.interactionLaw before.1
      placement.position placement.tile := by
    simpa only [htemperature] using enabled.2
  rcases (enabledAt_one_iff S.glue.interactionLaw before.1
      placement.position placement.tile).mp henabledOne with
    ⟨_, direction, hpositive⟩
  rcases exists_neighbor_of_contribution_pos hpositive with
    ⟨parentTile, hparentTile⟩
  let parent := Geometry.Position.translate direction.step placement.position
  have hparentMem : parent ∈ before.1.support := by
    simp [parent, Configuration.support, hparentTile]
  have hface : PositiveBond S.glue.interactionLaw
      (before.1.place placement.position placement.tile)
      (Geometry.Face.based placement.position direction) := by
    unfold PositiveBond
    rw [faceStrength_place_at]
    exact hpositive
  have hbond : Bonded S.glue.interactionLaw
      (S.attachState before placement.position placement.tile enabled).1
      parent placement.position := by
    rw [S.attachState_val]
    apply Bonded.symm
    exact ⟨Geometry.Face.based placement.position direction, rfl, rfl, hface⟩
  exact ⟨{
    not_before := hbefore
    critical_after := hafter
    parent := parent
    parent_mem := hparentMem
    parent_bond := hbond
  }⟩

/-- Least-event extraction from an arbitrary finite placement run.

The returned equality `data.final = finish` is not bookkeeping decoration:
later arguments know facts about the supplied final state (for example its
decoded Figure-4 shape).  Recording that the packaged trailing run ends at
exactly that state prevents those facts from being lost when the first
critical transition is selected. -/
theorem firstCriticalRunData3_of_placementRun
    {Label : Type*} [DecidableEq Label] (S : System 3 Label)
    (htemperature : S.TemperatureOne) (scale : ℕ+) (column : ℤ)
    {placements : List S.Placement} {finish : S.State}
    (run : S.PlacementRun S.seedState placements finish)
    (hseed : ¬CriticalEvent3 scale column S.glue.interactionLaw S.seed)
    (hfinish : CriticalEvent3 scale column S.glue.interactionLaw finish.1) :
    ∃ data : FirstCriticalRunData3 S scale column, data.final = finish := by
  let P : S.State → Prop := fun state =>
    CriticalEvent3 scale column S.glue.interactionLaw state.1
  rcases run.exists_first_transition S P hseed hfinish with
    ⟨leading, placement, trailing, before, enabled, _hsplit,
      hleading, hbefore, hafter, htrailing⟩
  rcases exists_criticalStepData3_of_enabled S htemperature scale column
      before placement enabled hbefore hafter with ⟨step⟩
  exact ⟨{
    final := finish
    leading := leading
    trailing := trailing
    before := before
    placement := placement
    enabled := enabled
    step := step
    leading_run := hleading
    trailing_run := htrailing
  }, rfl⟩

/-- Coordinate form of the eighteen-block collar. -/
theorem inCriticalCollar3_iff_coords (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) :
    InCriticalCollar3 scale column p ↔
      (Blocks.blockIndex scale p 0 = column - 1 ∨
          Blocks.blockIndex scale p 0 = column) ∧
        (-1 ≤ Blocks.blockIndex scale p 1 ∧
            Blocks.blockIndex scale p 1 ≤ 1) ∧
          -1 ≤ Blocks.blockIndex scale p 2 ∧
            Blocks.blockIndex scale p 2 ≤ 1 := by
  constructor
  · rintro ⟨y, z, hylower, hyupper, hzlower, hzupper, hwest | heast⟩
    · refine ⟨Or.inl ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [hwest] <;> simp <;> omega
    · refine ⟨Or.inr ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [heast] <;> simp <;> omega
  · rintro ⟨hx, ⟨hylower, hyupper⟩, hzlower, hzupper⟩
    refine ⟨Blocks.blockIndex scale p 1, Blocks.blockIndex scale p 2,
      hylower, hyupper, hzlower, hzupper, ?_⟩
    rcases hx with hx | hx
    · left
      funext i
      fin_cases i <;> simp [hx]
    · right
      funext i
      fin_cases i <;> simp [hx]

/-- Coordinate form of the three-block flagpole column. -/
theorem inFlagpoleColumn3_iff_coords (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) :
    InFlagpoleColumn3 scale column p ↔
      Blocks.blockIndex scale p 0 = column + 1 ∧
        Blocks.blockIndex scale p 1 = 0 ∧
          -1 ≤ Blocks.blockIndex scale p 2 ∧
            Blocks.blockIndex scale p 2 ≤ 1 := by
  constructor
  · rintro ⟨z, hzlower, hzupper, hflagpole⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hflagpole] <;> simp <;> omega
  · rintro ⟨hx, hy, hzlower, hzupper⟩
    refine ⟨Blocks.blockIndex scale p 2, hzlower, hzupper, ?_⟩
    funext i
    fin_cases i <;> simp [hx, hy]

end ThreeD

end Negative

end Tile



end

-- source: Tile.Simulation.Productions
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

end System

end ATAM

namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

namespace EquivalentProductions

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

/-- Producible-image equality supplies target legality and producibility for
every decoded simulator-producible state. -/
theorem image_sound (h : EquivalentProductions R slice simulator target)
    {source : simulator.State} (hsource : simulator.Producible source) :
    target.RawProducible (R.represented slice source.1) := by
  have hmem : R.represented slice source.1 ∈
      representedProducible R slice simulator :=
    ⟨source, hsource, rfl⟩
  rw [h.producible_images] at hmem
  exact hmem

/-- Every target-producible state has a simulator-producible preimage. -/
theorem image_complete (h : EquivalentProductions R slice simulator target)
    {targetState : target.State} (htarget : target.Producible targetState) :
    ∃ source : simulator.State,
      simulator.Producible source ∧
        R.represented slice source.1 = targetState.1 := by
  have hmem : targetState.1 ∈ target.producibleAssemblies :=
    ⟨targetState, htarget, rfl⟩
  rw [← h.producible_images] at hmem
  exact hmem

/-- Full equivalent productions supplies the smaller production-only core. -/
theorem productionCore (h : EquivalentProductions R slice simulator target) :
    ProductionCore R slice simulator target where
  sound := fun _ hsource => h.image_sound hsource
  complete := fun _ htarget => h.image_complete htarget
  clean := h.clean

end EquivalentProductions

end Simulation

end Tile



end

-- source: Tile.Witness.T18.ShapeDynamics
section

namespace Tile

namespace Witness

namespace T18

open ATAM

theorem position_eq_of_coordinates {p : Geometry.Position 2}
    {x y : ℤ} (hx : p 0 = x) (hy : p 1 = y) : p = point x y := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨hx, hy⟩

/-- Extending the horizontal interval by one changes exactly its new endpoint.
-/
theorem topArmValue_succ (n : ℕ) :
    topArmValue (n + 1) =
      Configuration.place (topArmValue n) (point (n + 1) 3)
        .topArmRepeat := by
  funext p
  by_cases hp : p = point (n + 1) 3
  · subst p
    simp [topArmValue, Configuration.place]
    omega
  · have hinterval :
        (p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ ((n + 1 : ℕ) : ℤ)) ↔
          (p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ)) := by
      constructor
      · rintro ⟨hy, hlower, hupper⟩
        refine ⟨hy, hlower, ?_⟩
        have hne : p 0 ≠ ((n + 1 : ℕ) : ℤ) := by
          intro hx
          apply hp
          exact position_eq_of_coordinates hx hy
        omega
      · rintro ⟨hy, hlower, hupper⟩
        exact ⟨hy, hlower, by omega⟩
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [hcast] at hinterval
    simp [topArmValue, Configuration.place, hp, hinterval]

theorem bottomArmValue_succ (n : ℕ) :
    bottomArmValue (n + 1) =
      Configuration.place (bottomArmValue n) (point (n + 1) (-3))
        .bottomArmRepeat := by
  funext p
  by_cases hp : p = point (n + 1) (-3)
  · subst p
    simp [bottomArmValue, Configuration.place]
    omega
  · have hinterval :
        (p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ ((n + 1 : ℕ) : ℤ)) ↔
          (p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ)) := by
      constructor
      · rintro ⟨hy, hlower, hupper⟩
        refine ⟨hy, hlower, ?_⟩
        have hne : p 0 ≠ ((n + 1 : ℕ) : ℤ) := by
          intro hx
          apply hp
          exact position_eq_of_coordinates hx hy
        omega
      · rintro ⟨hy, hlower, hupper⟩
        exact ⟨hy, hlower, by omega⟩
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [hcast] at hinterval
    simp [bottomArmValue, Configuration.place, hp, hinterval]

theorem topValue_start_stem0 :
    topValue .stem0 =
      Configuration.place (topValue .start) (point 0 1) .topArm0 := by
  funext p
  by_cases hp : p = point 0 1 <;>
    simp [topValue, Configuration.place, hp]

theorem topValue_stem0_stem1 :
    topValue .stem1 =
      Configuration.place (topValue .stem0) (point 0 2) .topArm1 := by
  funext p
  by_cases hp : p = point 0 2 <;>
    simp [topValue, Configuration.place, hp]

theorem topValue_stem1_open :
    topValue (.open 0) =
      Configuration.place (topValue .stem1) (point 0 3) .topArmTurn := by
  funext p
  by_cases hp : p = point 0 3
  · subst p
    simp [topValue, topArmValue, Configuration.place]
  · have hinterval :
        ¬(p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (0 : ℤ)) := by omega
    simp [topValue, topArmValue, Configuration.place, hp, hinterval]

theorem topValue_open_repeat (n : ℕ) :
    topValue (.open (n + 1)) =
      Configuration.place (topValue (.open n)) (point (n + 1) 3)
        .topArmRepeat :=
  topArmValue_succ n

theorem topValue_open_turn (n : ℕ) :
    topValue (.turn n) =
      Configuration.place (topValue (.open n)) (point (n + 1) 3)
        .topFingerTurn := by
  funext p
  by_cases hp : p = point (n + 1) 3
  · subst p
    simp [topValue, Configuration.place]
  · simp [topValue, Configuration.place, hp]

theorem topValue_turn_mid (n : ℕ) :
    topValue (.mid n) =
      Configuration.place (topValue (.turn n)) (point (n + 1) 2)
        .topFingerMid := by
  funext p
  by_cases hp : p = point (n + 1) 2 <;>
    simp [topValue, Configuration.place, hp]

theorem topValue_mid_tip (n : ℕ) :
    topValue (.tip n) =
      Configuration.place (topValue (.mid n)) (point (n + 1) 1)
        .topFingerTip := by
  funext p
  by_cases hp : p = point (n + 1) 1 <;>
    simp [topValue, Configuration.place, hp]

theorem bottomValue_start_stem0 :
    bottomValue .stem0 =
      Configuration.place (bottomValue .start) (point 0 (-1))
        .bottomArm0 := by
  funext p
  by_cases hp : p = point 0 (-1) <;>
    simp [bottomValue, Configuration.place, hp]

theorem bottomValue_stem0_stem1 :
    bottomValue .stem1 =
      Configuration.place (bottomValue .stem0) (point 0 (-2))
        .bottomArm1 := by
  funext p
  by_cases hp : p = point 0 (-2) <;>
    simp [bottomValue, Configuration.place, hp]

theorem bottomValue_stem1_open :
    bottomValue (.open 0) =
      Configuration.place (bottomValue .stem1) (point 0 (-3))
        .bottomArmTurn := by
  funext p
  by_cases hp : p = point 0 (-3)
  · subst p
    simp [bottomValue, bottomArmValue, Configuration.place]
  · have hinterval :
        ¬(p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (0 : ℤ)) := by omega
    simp [bottomValue, bottomArmValue, Configuration.place, hp, hinterval]

theorem bottomValue_open_repeat (n : ℕ) :
    bottomValue (.open (n + 1)) =
      Configuration.place (bottomValue (.open n))
        (point (n + 1) (-3)) .bottomArmRepeat :=
  bottomArmValue_succ n

theorem bottomValue_open_turn (n : ℕ) :
    bottomValue (.turn n) =
      Configuration.place (bottomValue (.open n))
        (point (n + 1) (-3)) .bottomFingerTurn := by
  funext p
  by_cases hp : p = point (n + 1) (-3)
  · subst p
    simp [bottomValue, Configuration.place]
  · simp [bottomValue, Configuration.place, hp]

theorem bottomValue_turn_mid (n : ℕ) :
    bottomValue (.mid n) =
      Configuration.place (bottomValue (.turn n))
        (point (n + 1) (-2)) .bottomFingerMid := by
  funext p
  by_cases hp : p = point (n + 1) (-2) <;>
    simp [bottomValue, Configuration.place, hp]

theorem bottomValue_mid_tip (n : ℕ) :
    bottomValue (.tip n) =
      Configuration.place (bottomValue (.mid n))
        (point (n + 1) (-1)) .bottomFingerTip := by
  funext p
  by_cases hp : p = point (n + 1) (-1) <;>
    simp [bottomValue, Configuration.place, hp]

theorem tailValue_absent_key (n : ℕ) :
    tailValue (.key n) =
      Configuration.place (tailValue .absent) (point (n + 1) 0)
        .keystone := by
  funext p
  by_cases hp : p = point (n + 1) 0 <;>
    simp [tailValue, Configuration.place, hp]

theorem tailValue_key_pole (n : ℕ) :
    tailValue (.pole n) =
      Configuration.place (tailValue (.key n)) (point (n + 2) 0)
        .flagpole := by
  funext p
  by_cases hp : p = point (n + 2) 0 <;>
    simp [tailValue, Configuration.place, hp]

theorem tailValue_pole_flag (n : ℕ) :
    tailValue (.flag n) =
      Configuration.place (tailValue (.pole n)) (point (n + 3) 0) .flag := by
  funext p
  by_cases hp : p = point (n + 3) 0 <;>
    simp [tailValue, Configuration.place, hp]

/-- Upper-branch support lies strictly above the x-axis. -/
theorem topValue_eq_none_of_nonpositive (branch : Branch)
    (p : Geometry.Position 2) (hy : p 1 ≤ 0) : topValue branch p = none := by
  have h1 (x : ℤ) : p ≠ point x 1 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h2 (x : ℤ) : p ≠ point x 2 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h3 (x : ℤ) : p ≠ point x 3 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have hrow : p 1 ≠ 3 := by omega
  cases branch <;> simp [topValue, topArmValue, h1, h2, h3, hrow]

/-- Lower-branch support lies strictly below the x-axis. -/
theorem bottomValue_eq_none_of_nonnegative (branch : Branch)
    (p : Geometry.Position 2) (hy : 0 ≤ p 1) : bottomValue branch p = none := by
  have h1 (x : ℤ) : p ≠ point x (-1) := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h2 (x : ℤ) : p ≠ point x (-2) := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h3 (x : ℤ) : p ≠ point x (-3) := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have hrow : p 1 ≠ -3 := by omega
  cases branch <;> simp [bottomValue, bottomArmValue, h1, h2, h3, hrow]

/-- Tail support lies on the x-axis. -/
theorem tailValue_eq_none_of_second_ne_zero (tail : TailStage)
    (p : Geometry.Position 2) (hy : p 1 ≠ 0) : tailValue tail p = none := by
  have hpoint (x : ℤ) : p ≠ point x 0 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    exact hy hcoord
  cases tail <;> simp [tailValue, hpoint]

/-- A tail value is visible because both arm tracks are off the axis. -/
theorem roleAt_eq_some_of_tailValue {shape : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : tailValue shape.tail p = some role) :
    roleAt shape p = some role := by
  have haxis := tailValue_axis hvalue
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have := congrFun hp 0
    simp at this
    omega
  have htop := topValue_eq_none_of_nonpositive shape.top p (by omega)
  have hbottom := bottomValue_eq_none_of_nonnegative shape.bottom p (by omega)
  simp [roleAt, horigin, htop, hbottom, hvalue]

/-- Reading a role tagged as upper-track from `roleAt` recovers the upper
branch value; unrelated tracks are ruled out by their finite tags. -/
theorem topValue_eq_some_of_roleAt {shape : Shape}
    {p : Geometry.Position 2} {role : Role} (htrack : role.track = .top)
    (hrole : roleAt shape p = some role) :
    topValue shape.top p = some role := by
  by_cases horigin : p = Geometry.Position.origin
  · subst p
    have hseed : role = .seed := by simpa [roleAt] using hrole.symm
    subst role
    contradiction
  · cases htop : topValue shape.top p with
    | some found =>
        have hfound : found = role := by
          simpa [roleAt, horigin, htop] using hrole
        simpa [hfound] using htop
    | none =>
        cases hbottom : bottomValue shape.bottom p with
        | some found =>
            have hfound : found = role := by
              simpa [roleAt, horigin, htop, hbottom] using hrole
            have hfoundTrack := bottomValue_roleTrack hbottom
            rw [hfound, htrack] at hfoundTrack
            contradiction
        | none =>
            cases htail : tailValue shape.tail p with
            | none => simp [roleAt, horigin, htop, hbottom, htail] at hrole
            | some found =>
                have hfound : found = role := by
                  simpa [roleAt, horigin, htop, hbottom, htail] using hrole
                have hfoundTrack := tailValue_roleTrack htail
                rw [hfound, htrack] at hfoundTrack
                contradiction

theorem bottomValue_eq_some_of_roleAt {shape : Shape}
    {p : Geometry.Position 2} {role : Role} (htrack : role.track = .bottom)
    (hrole : roleAt shape p = some role) :
    bottomValue shape.bottom p = some role := by
  by_cases horigin : p = Geometry.Position.origin
  · subst p
    have hseed : role = .seed := by simpa [roleAt] using hrole.symm
    subst role
    contradiction
  · cases htop : topValue shape.top p with
    | some found =>
        have hfound : found = role := by
          simpa [roleAt, horigin, htop] using hrole
        have hfoundTrack := topValue_roleTrack htop
        rw [hfound, htrack] at hfoundTrack
        contradiction
    | none =>
        cases hbottom : bottomValue shape.bottom p with
        | some found =>
            have hfound : found = role := by
              simpa [roleAt, horigin, htop, hbottom] using hrole
            simpa [hfound] using hbottom
        | none =>
            cases htail : tailValue shape.tail p with
            | none => simp [roleAt, horigin, htop, hbottom, htail] at hrole
            | some found =>
                have hfound : found = role := by
                  simpa [roleAt, horigin, htop, hbottom, htail] using hrole
                have hfoundTrack := tailValue_roleTrack htail
                rw [hfound, htrack] at hfoundTrack
                contradiction

theorem tailValue_eq_some_of_roleAt {shape : Shape}
    {p : Geometry.Position 2} {role : Role} (htrack : role.track = .tail)
    (hrole : roleAt shape p = some role) :
    tailValue shape.tail p = some role := by
  by_cases horigin : p = Geometry.Position.origin
  · subst p
    have hseed : role = .seed := by simpa [roleAt] using hrole.symm
    subst role
    contradiction
  · cases htop : topValue shape.top p with
    | some found =>
        have hfound : found = role := by
          simpa [roleAt, horigin, htop] using hrole
        have hfoundTrack := topValue_roleTrack htop
        rw [hfound, htrack] at hfoundTrack
        contradiction
    | none =>
        cases hbottom : bottomValue shape.bottom p with
        | some found =>
            have hfound : found = role := by
              simpa [roleAt, horigin, htop, hbottom] using hrole
            have hfoundTrack := bottomValue_roleTrack hbottom
            rw [hfound, htrack] at hfoundTrack
            contradiction
        | none =>
            simpa [roleAt, horigin, htop, hbottom] using hrole

theorem topArmRepeat_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topArmRepeat) :
    ∃ n, (branch = .open n ∨ branch = .turn n ∨ branch = .mid n ∨
      branch = .tip n) ∧ p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ) := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topFingerMid_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topFingerMid) :
    ∃ n, (branch = .mid n ∨ branch = .tip n) ∧
      p = point (n + 1) 2 := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topValue_eq_topFingerTip_iff (branch : Branch)
    (p : Geometry.Position 2) :
    topValue branch p = some .topFingerTip ↔
      ∃ n, branch = .tip n ∧ p = point (n + 1) 1 := by
  constructor
  · intro hvalue
    cases branch <;> simp only [topValue, topArmValue] at hvalue
    all_goals repeat' first | split at hvalue
    all_goals simp_all
  · rintro ⟨n, rfl, rfl⟩
    simp [topValue]

theorem bottomArmRepeat_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomArmRepeat) :
    ∃ n, (branch = .open n ∨ branch = .turn n ∨ branch = .mid n ∨
      branch = .tip n) ∧ p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomFingerMid_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomFingerMid) :
    ∃ n, (branch = .mid n ∨ branch = .tip n) ∧
      p = point (n + 1) (-2) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomValue_eq_bottomFingerTip_iff (branch : Branch)
    (p : Geometry.Position 2) :
    bottomValue branch p = some .bottomFingerTip ↔
      ∃ n, branch = .tip n ∧ p = point (n + 1) (-1) := by
  constructor
  · intro hvalue
    cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
    all_goals repeat' first | split at hvalue
    all_goals simp_all
  · rintro ⟨n, rfl, rfl⟩
    simp [bottomValue]

theorem keystone_tailSupport {tail : TailStage}
    {p : Geometry.Position 2}
    (hvalue : tailValue tail p = some .keystone) :
    ∃ n, (tail = .key n ∨ tail = .pole n ∨ tail = .flag n) ∧
      p = point (n + 1) 0 := by
  cases tail <;> simp only [tailValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem flagpole_tailSupport {tail : TailStage}
    {p : Geometry.Position 2}
    (hvalue : tailValue tail p = some .flagpole) :
    ∃ n, (tail = .pole n ∨ tail = .flag n) ∧
      p = point (n + 2) 0 := by
  cases tail <;> simp only [tailValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

/-- The terminal flag role occurs only in the final tail phase, one cell east
of the flagpole.  Stating this inversion explicitly keeps later proofs from
recovering a coordinate fact by visually reading Figure 4. -/
theorem flag_tailSupport {tail : TailStage}
    {p : Geometry.Position 2}
    (hvalue : tailValue tail p = some .flag) :
    ∃ n, tail = .flag n ∧ p = point (n + 3) 0 := by
  cases tail <;> simp only [tailValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem roleAt_eq_none_above (top bottom : Branch)
    (tail : TailStage) (p : Geometry.Position 2) (hy : 0 < p 1)
    (htop : topValue top p = none) :
    roleAt ⟨top, bottom, tail⟩ p = none := by
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have hbottom := bottomValue_eq_none_of_nonnegative bottom p (by omega)
  have htail := tailValue_eq_none_of_second_ne_zero tail p (by omega)
  simp [roleAt, horigin, htop, hbottom, htail]

theorem roleAt_eq_none_below (top bottom : Branch)
    (tail : TailStage) (p : Geometry.Position 2) (hy : p 1 < 0)
    (hbottom : bottomValue bottom p = none) :
    roleAt ⟨top, bottom, tail⟩ p = none := by
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have htop := topValue_eq_none_of_nonpositive top p (by omega)
  have htail := tailValue_eq_none_of_second_ne_zero tail p (by omega)
  simp [roleAt, horigin, htop, hbottom, htail]

/-- The source cell advertised by every control transition is genuinely
vacant in the preceding role map.  This is the formal no-overlap fact hidden
by the separated tracks in Figure 4. -/
theorem Next.roleAt_before_target_eq_none {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) : roleAt before p = none := by
  cases hnext with
  | topStem0 bottom tail =>
      exact roleAt_eq_none_above .start bottom tail (point 0 1) (by simp)
        (by simp [topValue])
  | topStem1 bottom tail =>
      exact roleAt_eq_none_above .stem0 bottom tail (point 0 2) (by simp)
        (by simp [topValue])
  | topOpen bottom tail =>
      exact roleAt_eq_none_above .stem1 bottom tail (point 0 3) (by simp)
        (by simp [topValue])
  | topRepeat n bottom tail =>
      apply roleAt_eq_none_above (.open n) bottom tail (point (n + 1) 3)
        (by simp)
      simp [topValue, topArmValue]
      omega
  | topTurn n bottom tail =>
      apply roleAt_eq_none_above (.open n) bottom tail (point (n + 1) 3)
        (by simp)
      simp [topValue, topArmValue]
      omega
  | topMid n bottom tail =>
      apply roleAt_eq_none_above (.turn n) bottom tail (point (n + 1) 2)
        (by simp)
      simp [topValue, topArmValue]
      omega
  | topTip n bottom tail =>
      apply roleAt_eq_none_above (.mid n) bottom tail (point (n + 1) 1)
        (by simp)
      simp [topValue, topArmValue]
      omega
  | bottomStem0 top tail =>
      exact roleAt_eq_none_below top .start tail (point 0 (-1)) (by simp)
        (by simp [bottomValue])
  | bottomStem1 top tail =>
      exact roleAt_eq_none_below top .stem0 tail (point 0 (-2)) (by simp)
        (by simp [bottomValue])
  | bottomOpen top tail =>
      exact roleAt_eq_none_below top .stem1 tail (point 0 (-3)) (by simp)
        (by simp [bottomValue])
  | bottomRepeat n top tail =>
      apply roleAt_eq_none_below top (.open n) tail (point (n + 1) (-3))
        (by simp)
      simp [bottomValue, bottomArmValue]
      omega
  | bottomTurn n top tail =>
      apply roleAt_eq_none_below top (.open n) tail (point (n + 1) (-3))
        (by simp)
      simp [bottomValue, bottomArmValue]
      omega
  | bottomMid n top tail =>
      apply roleAt_eq_none_below top (.turn n) tail (point (n + 1) (-2))
        (by simp)
      simp [bottomValue, bottomArmValue]
      omega
  | bottomTip n top tail =>
      apply roleAt_eq_none_below top (.mid n) tail (point (n + 1) (-1))
        (by simp)
      simp [bottomValue, bottomArmValue]
      omega
  | key n =>
      have horigin : point (n + 1) 0 ≠ Geometry.Position.origin := by
        simp <;> omega
      have htop := topValue_eq_none_of_nonpositive (.tip n) (point (n + 1) 0) (by simp)
      have hbottom := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 1) 0) (by simp)
      simp [roleAt, horigin, htop, hbottom, tailValue]
  | pole n =>
      have horigin : point (n + 2) 0 ≠ Geometry.Position.origin := by
        simp <;> omega
      have htop := topValue_eq_none_of_nonpositive (.tip n) (point (n + 2) 0) (by simp)
      have hbottom := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 2) 0) (by simp)
      have htail : tailValue (.key n) (point (n + 2) 0) = none := by
        simp [tailValue] <;> omega
      simp [roleAt, horigin, htop, hbottom, htail]
  | flag n =>
      have horigin : point (n + 3) 0 ≠ Geometry.Position.origin := by
        simp <;> omega
      have htop := topValue_eq_none_of_nonpositive (.tip n) (point (n + 3) 0) (by simp)
      have hbottom := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 3) 0) (by simp)
      have htail : tailValue (.pole n) (point (n + 3) 0) = none := by
        simp [tailValue] <;> omega
      simp [roleAt, horigin, htop, hbottom, htail]

theorem Next.shapeAssembly_before_vacant {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) :
    Configuration.Vacant (shapeAssembly before) p := by
  unfold Configuration.Vacant shapeAssembly
  rw [hnext.roleAt_before_target_eq_none]
  rfl

theorem roleAt_top_place (top top' bottom : Branch)
    (tail : TailStage) (p : Geometry.Position 2) (role : Role)
    (hp : p ≠ Geometry.Position.origin)
    (htop : topValue top' = Configuration.place (topValue top) p role) :
    roleAt ⟨top', bottom, tail⟩ =
      Configuration.place (roleAt ⟨top, bottom, tail⟩) p role := by
  funext q
  by_cases hqp : q = p
  · subst q
    have hvalue := congrFun htop p
    simp [Configuration.place] at hvalue
    simp [roleAt, hp, hvalue, Configuration.place]
  · have hvalue := congrFun htop q
    rw [Configuration.place_of_ne _ _ hqp] at hvalue
    simp [roleAt, Configuration.place, hqp, hvalue]

theorem roleAt_bottom_place (top bottom bottom' : Branch)
    (tail : TailStage) (p : Geometry.Position 2) (role : Role)
    (hp : p ≠ Geometry.Position.origin)
    (htop : topValue top p = none)
    (hbottom : bottomValue bottom' =
      Configuration.place (bottomValue bottom) p role) :
    roleAt ⟨top, bottom', tail⟩ =
      Configuration.place (roleAt ⟨top, bottom, tail⟩) p role := by
  funext q
  by_cases hqp : q = p
  · subst q
    have hvalue := congrFun hbottom p
    simp [Configuration.place] at hvalue
    simp [roleAt, hp, htop, hvalue, Configuration.place]
  · have hvalue := congrFun hbottom q
    rw [Configuration.place_of_ne _ _ hqp] at hvalue
    simp [roleAt, Configuration.place, hqp, hvalue]

theorem roleAt_tail_place (top bottom : Branch)
    (tail tail' : TailStage) (p : Geometry.Position 2) (role : Role)
    (hp : p ≠ Geometry.Position.origin)
    (htop : topValue top p = none)
    (hbottom : bottomValue bottom p = none)
    (htail : tailValue tail' = Configuration.place (tailValue tail) p role) :
    roleAt ⟨top, bottom, tail'⟩ =
      Configuration.place (roleAt ⟨top, bottom, tail⟩) p role := by
  funext q
  by_cases hqp : q = p
  · subst q
    have hvalue := congrFun htail p
    simp [Configuration.place] at hvalue
    simp [roleAt, hp, htop, hbottom, hvalue, Configuration.place]
  · have hvalue := congrFun htail q
    rw [Configuration.place_of_ne _ _ hqp] at hvalue
    simp [roleAt, Configuration.place, hqp, hvalue]

/-- Every abstract transition changes the role map at exactly its labeled
cell. -/
theorem Next.roleAt_place {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) :
    roleAt after = Configuration.place (roleAt before) p role := by
  cases hnext with
  | topStem0 bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) topValue_start_stem0
  | topStem1 bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) topValue_stem0_stem1
  | topOpen bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) topValue_stem1_open
  | topRepeat n bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) (topValue_open_repeat n)
  | topTurn n bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) (topValue_open_turn n)
  | topMid n bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) (topValue_turn_mid n)
  | topTip n bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) (topValue_mid_tip n)
  | bottomStem0 top tail =>
      exact roleAt_bottom_place top .start .stem0 tail (point 0 (-1))
        .bottomArm0 (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        bottomValue_start_stem0
  | bottomStem1 top tail =>
      exact roleAt_bottom_place top .stem0 .stem1 tail (point 0 (-2))
        .bottomArm1 (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        bottomValue_stem0_stem1
  | bottomOpen top tail =>
      exact roleAt_bottom_place top .stem1 (.open 0) tail (point 0 (-3))
        .bottomArmTurn (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        bottomValue_stem1_open
  | bottomRepeat n top tail =>
      exact roleAt_bottom_place top (.open n) (.open (n + 1)) tail
        (point (n + 1) (-3)) .bottomArmRepeat (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        (bottomValue_open_repeat n)
  | bottomTurn n top tail =>
      exact roleAt_bottom_place top (.open n) (.turn n) tail
        (point (n + 1) (-3)) .bottomFingerTurn (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        (bottomValue_open_turn n)
  | bottomMid n top tail =>
      exact roleAt_bottom_place top (.turn n) (.mid n) tail
        (point (n + 1) (-2)) .bottomFingerMid (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        (bottomValue_turn_mid n)
  | bottomTip n top tail =>
      exact roleAt_bottom_place top (.mid n) (.tip n) tail
        (point (n + 1) (-1)) .bottomFingerTip (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        (bottomValue_mid_tip n)
  | key n =>
      exact roleAt_tail_place (.tip n) (.tip n) .absent (.key n)
        (point (n + 1) 0) .keystone (by simp; omega)
        (topValue_eq_none_of_nonpositive (.tip n) _ (by simp))
        (bottomValue_eq_none_of_nonnegative (.tip n) _ (by simp))
        (tailValue_absent_key n)
  | pole n =>
      exact roleAt_tail_place (.tip n) (.tip n) (.key n) (.pole n)
        (point (n + 2) 0) .flagpole (by simp; omega)
        (topValue_eq_none_of_nonpositive (.tip n) _ (by simp))
        (bottomValue_eq_none_of_nonnegative (.tip n) _ (by simp))
        (tailValue_key_pole n)
  | flag n =>
      exact roleAt_tail_place (.tip n) (.tip n) (.pole n) (.flag n)
        (point (n + 3) 0) .flag (by simp; omega)
        (topValue_eq_none_of_nonpositive (.tip n) _ (by simp))
        (bottomValue_eq_none_of_nonnegative (.tip n) _ (by simp))
        (tailValue_pole_flag n)

/-- Mapping roles to their literal tile records turns the preceding role-map
equation into the exact raw-assembly update equation. -/
theorem Next.shapeAssembly_place {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) :
    shapeAssembly after = (shapeAssembly before).place p (tile role) := by
  funext q
  have hroles := congrFun hnext.roleAt_place q
  by_cases hqp : q = p
  · subst q
    have hroleAfter : roleAt after p = some role := by
      rw [hnext.roleAt_place]
      exact Configuration.place_same _ _ _
    simp [shapeAssembly, hroleAfter, Configuration.place]
  · rw [Configuration.place_of_ne _ _ hqp] at hroles
    simp [shapeAssembly, Configuration.place, hqp, hroles]

/-- Reading a tile through an included Figure-4 subassembly preserves its
role name.  The conclusion is stronger than mere support inclusion because
the literal eighteen-row table is injective.  This lemma is the semantic
replacement for identifying a drawn tile by its color or glyph. -/
theorem roleAt_eq_of_shapeAssembly_subconfiguration
    {small large : Shape} {q : Geometry.Position 2} {role : Role}
    (hsub : Configuration.IsSubconfiguration
      (shapeAssembly small) (shapeAssembly large))
    (hq : q ∈ (shapeAssembly small).support)
    (hlarge : roleAt large q = some role) :
    roleAt small q = some role := by
  change (roleAt small q).map tile ≠ none at hq
  cases hsmall : roleAt small q with
  | none => simp [hsmall] at hq
  | some found =>
      have hsmallTile : shapeAssembly small q = some (tile found) := by
        simp [shapeAssembly, hsmall]
      have hlargeTile := hsub q (tile found) hsmallTile
      have hlargeExpected : shapeAssembly large q = some (tile role) := by
        simp [shapeAssembly, hlarge]
      rw [hlargeExpected] at hlargeTile
      have hfound : found = role :=
        tile_injective (Option.some.inj hlargeTile.symm)
      simpa [hfound] using hsmall

end T18

end Witness

end Tile



end

-- source: Tile.Movies.Trace
section

namespace Tile

namespace Movies

open ATAM

noncomputable section

variable {d : ℕ} {Label : Type*}

theorem directions_nodup (d : ℕ) : (directions d).Nodup := by
  exact Finset.nodup_toList _

theorem mem_eventsOf_source (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) {event : Event d Label}
    (hmem : event ∈ eventsOf window position tile) :
    event.source = position :=
  (mem_eventsOf_iff window position tile event).mp hmem |>.2.1

theorem mem_eventsOf_boundary (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) {event : Event d Label}
    (hmem : event ∈ eventsOf window position tile) :
    event.face ∈ window.boundary :=
  (mem_eventsOf_iff window position tile event).mp hmem |>.2.2

/-- A placement cannot emit the same oriented event twice.  This follows
from the duplicate-free direction enumeration, not from a finite search over
tile types. -/
theorem eventsOf_nodup (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    (eventsOf window position tile).Nodup := by
  unfold eventsOf
  apply (directions_nodup d).filterMap
  intro first second event hfirst hsecond
  simp only [Option.mem_def] at hfirst hsecond
  have hf := (eventAt_eq_some_iff window position tile first event).mp hfirst
  have hs := (eventAt_eq_some_iff window position tile second event).mp hsecond
  exact hf.2.2.1.symm.trans hs.2.2.1

/-- Within one placement batch, direction—and hence oriented face—is unique. -/
theorem eventsOf_direction_injective (window : Geometry.Window d)
    (position : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    {first second : Event d Label}
    (hfirst : first ∈ eventsOf window position tile)
    (hsecond : second ∈ eventsOf window position tile)
    (hdirection : first.direction = second.direction) : first = second := by
  have hf := (mem_eventsOf_iff window position tile first).mp hfirst
  have hs := (mem_eventsOf_iff window position tile second).mp hsecond
  apply Event.ext
  · exact hf.2.1.trans hs.2.1.symm
  · exact hdirection
  · have hports : some first.label = some second.label := by
      calc
        some first.label = tile first.direction := hf.1.symm
        _ = tile second.direction := congrArg tile hdirection
        _ = some second.label := hs.1
    exact Option.some.inj hports

end

end Movies

end Tile



end

-- source: Tile.Witness.T18.Production
section

namespace Tile

namespace Witness

namespace T18

open ATAM

theorem canAttach_of_strongRoute (current : system.State)
    {before : Shape} {p parent : Geometry.Position 2}
    {role parentRole : Role}
    (hcurrent : current.1 = shapeAssembly before)
    (hfree : Configuration.Vacant (shapeAssembly before) p)
    (hparent : shapeAssembly before parent = some (tile parentRole))
    (hroute : ThresholdRouteStep system.temperature
      system.glue.interactionLaw (parent, tile parentRole) (p, tile role)) :
    system.CanAttach current p (tile role) := by
  refine ATAM.System.CanAttach.of_thresholdRouteStep system current
    (parent := (parent, tile parentRole)) (child := (p, tile role)) ?_ ?_ ?_ ?_
  · rw [hcurrent]
    exact hparent
  · exact tile_mem_tileSet role
  · rw [hcurrent]
    exact hfree
  · exact hroute

theorem strongRoute (parent child : Geometry.Position 2)
    (parentRole childRole : Role) (direction : Geometry.Direction 2)
    (hposition : Geometry.Position.translate direction.step child = parent)
    (hstrength : 2 ≤ bondStrength gluePhysics.interactionLaw
      (tile childRole) (tile parentRole) direction) :
    ThresholdRouteStep system.temperature system.glue.interactionLaw
      (parent, tile parentRole) (child, tile childRole) := by
  exact ⟨direction, hposition, by simpa [system] using hstrength⟩

theorem horizontalTopParent_zero (bottom : Branch) (tail : TailStage) :
    shapeAssembly ⟨.open 0, bottom, tail⟩ (point 0 3) =
      some (tile .topArmTurn) := by
  simp [shapeAssembly, roleAt, topValue, topArmValue]

theorem horizontalTopParent_succ (n : ℕ) (bottom : Branch)
    (tail : TailStage) :
    shapeAssembly ⟨.open (n + 1), bottom, tail⟩ (point (n + 1) 3) =
      some (tile .topArmRepeat) := by
  have hne : (n : ℤ) + 1 ≠ 0 := by omega
  simp [shapeAssembly, roleAt, topValue, topArmValue, hne]

theorem horizontalBottomParent_zero (top : Branch) (tail : TailStage) :
    shapeAssembly ⟨top, .open 0, tail⟩ (point 0 (-3)) =
      some (tile .bottomArmTurn) := by
  have htop := topValue_eq_none_of_nonpositive top (point 0 (-3)) (by simp)
  simp [shapeAssembly, roleAt, htop, bottomValue, bottomArmValue]

theorem horizontalBottomParent_succ (n : ℕ) (top : Branch)
    (tail : TailStage) :
    shapeAssembly ⟨top, .open (n + 1), tail⟩ (point (n + 1) (-3)) =
      some (tile .bottomArmRepeat) := by
  have hne : (n : ℤ) + 1 ≠ 0 := by omega
  have htop := topValue_eq_none_of_nonpositive top (point (n + 1) (-3)) (by simp)
  simp [shapeAssembly, roleAt, htop, bottomValue, bottomArmValue, hne]

/-- Every advertised Figure-4 transition is enabled in any legal state whose
raw assembly is its source normal form. -/
theorem Next.canAttach {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (current : system.State)
    (hcurrent : current.1 = shapeAssembly before) :
    system.CanAttach current p (tile role) := by
  have hfree := hnext.shapeAssembly_before_vacant
  cases hnext with
  | topStem0 bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := Geometry.Position.origin) (parentRole := .seed)
      · simp [shapeAssembly, roleAt]
      · apply strongRoute Geometry.Position.origin (point 0 1)
          .seed .topArm0 south
        · simp
        · decide
  | topStem1 bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point 0 1) (parentRole := .topArm0)
      · simp [shapeAssembly, roleAt, topValue]
      · apply strongRoute (point 0 1) (point 0 2)
          .topArm0 .topArm1 south
        · simp
        · decide
  | topOpen bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point 0 2) (parentRole := .topArm1)
      · simp [shapeAssembly, roleAt, topValue]
      · apply strongRoute (point 0 2) (point 0 3)
          .topArm1 .topArmTurn south
        · simp
        · decide
  | topRepeat n bottom tail =>
      cases n with
      | zero =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point 0 3) (parentRole := .topArmTurn)
          · exact horizontalTopParent_zero bottom tail
          · apply strongRoute (point 0 3) (point 1 3)
              .topArmTurn .topArmRepeat west
            · simp
            · decide
      | succ n =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point (n + 1) 3) (parentRole := .topArmRepeat)
          · exact horizontalTopParent_succ n bottom tail
          · apply strongRoute (point (n + 1) 3) (point (n + 2) 3)
              .topArmRepeat .topArmRepeat west
            · simp
              omega
            · decide
  | topTurn n bottom tail =>
      cases n with
      | zero =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point 0 3) (parentRole := .topArmTurn)
          · exact horizontalTopParent_zero bottom tail
          · apply strongRoute (point 0 3) (point 1 3)
              .topArmTurn .topFingerTurn west
            · simp
            · decide
      | succ n =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point (n + 1) 3) (parentRole := .topArmRepeat)
          · exact horizontalTopParent_succ n bottom tail
          · apply strongRoute (point (n + 1) 3) (point (n + 2) 3)
              .topArmRepeat .topFingerTurn west
            · simp
              omega
            · decide
  | topMid n bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) 3) (parentRole := .topFingerTurn)
      · simp [shapeAssembly, roleAt, topValue]
      · apply strongRoute (point (n + 1) 3) (point (n + 1) 2)
          .topFingerTurn .topFingerMid north
        · simp
        · decide
  | topTip n bottom tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) 2) (parentRole := .topFingerMid)
      · simp [shapeAssembly, roleAt, topValue]
      · apply strongRoute (point (n + 1) 2) (point (n + 1) 1)
          .topFingerMid .topFingerTip north
        · simp
        · decide
  | bottomStem0 top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := Geometry.Position.origin) (parentRole := .seed)
      · simp [shapeAssembly, roleAt]
      · apply strongRoute Geometry.Position.origin (point 0 (-1))
          .seed .bottomArm0 north
        · simp
        · decide
  | bottomStem1 top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point 0 (-1)) (parentRole := .bottomArm0)
      · have htop := topValue_eq_none_of_nonpositive top (point 0 (-1)) (by simp)
        simp [shapeAssembly, roleAt, htop, bottomValue]
      · apply strongRoute (point 0 (-1)) (point 0 (-2))
          .bottomArm0 .bottomArm1 north
        · simp
        · decide
  | bottomOpen top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point 0 (-2)) (parentRole := .bottomArm1)
      · have htop := topValue_eq_none_of_nonpositive top (point 0 (-2)) (by simp)
        simp [shapeAssembly, roleAt, htop, bottomValue]
      · apply strongRoute (point 0 (-2)) (point 0 (-3))
          .bottomArm1 .bottomArmTurn north
        · simp
        · decide
  | bottomRepeat n top tail =>
      cases n with
      | zero =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point 0 (-3)) (parentRole := .bottomArmTurn)
          · exact horizontalBottomParent_zero top tail
          · apply strongRoute (point 0 (-3)) (point 1 (-3))
              .bottomArmTurn .bottomArmRepeat west
            · simp
            · decide
      | succ n =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point (n + 1) (-3)) (parentRole := .bottomArmRepeat)
          · exact horizontalBottomParent_succ n top tail
          · apply strongRoute (point (n + 1) (-3)) (point (n + 2) (-3))
              .bottomArmRepeat .bottomArmRepeat west
            · simp
              omega
            · decide
  | bottomTurn n top tail =>
      cases n with
      | zero =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point 0 (-3)) (parentRole := .bottomArmTurn)
          · exact horizontalBottomParent_zero top tail
          · apply strongRoute (point 0 (-3)) (point 1 (-3))
              .bottomArmTurn .bottomFingerTurn west
            · simp
            · decide
      | succ n =>
          apply canAttach_of_strongRoute current hcurrent hfree
            (parent := point (n + 1) (-3)) (parentRole := .bottomArmRepeat)
          · exact horizontalBottomParent_succ n top tail
          · apply strongRoute (point (n + 1) (-3)) (point (n + 2) (-3))
              .bottomArmRepeat .bottomFingerTurn west
            · simp
              omega
            · decide
  | bottomMid n top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) (-3)) (parentRole := .bottomFingerTurn)
      · have htop := topValue_eq_none_of_nonpositive top (point (n + 1) (-3)) (by simp)
        simp [shapeAssembly, roleAt, htop, bottomValue]
      · apply strongRoute (point (n + 1) (-3)) (point (n + 1) (-2))
          .bottomFingerTurn .bottomFingerMid south
        · simp
        · decide
  | bottomTip n top tail =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) (-2)) (parentRole := .bottomFingerMid)
      · have htop := topValue_eq_none_of_nonpositive top (point (n + 1) (-2)) (by simp)
        simp [shapeAssembly, roleAt, htop, bottomValue]
      · apply strongRoute (point (n + 1) (-2)) (point (n + 1) (-1))
          .bottomFingerMid .bottomFingerTip south
        · simp
        · decide
  | key n =>
      refine ⟨tile_mem_tileSet .keystone, ?_⟩
      refine ⟨by rw [hcurrent]; exact hfree, ?_⟩
      rw [hcurrent]
      change 2 ≤ ∑ direction, contribution gluePhysics.interactionLaw
        (shapeAssembly ⟨.tip n, .tip n, .absent⟩) (point (n + 1) 0)
        (tile .keystone) direction
      have htop : shapeAssembly ⟨.tip n, .tip n, .absent⟩
          (point (n + 1) 1) = some (tile .topFingerTip) := by
        simp [shapeAssembly, roleAt, topValue]
      have hbottom : shapeAssembly ⟨.tip n, .tip n, .absent⟩
          (point (n + 1) (-1)) = some (tile .bottomFingerTip) := by
        have htopNone := topValue_eq_none_of_nonpositive (.tip n)
          (point (n + 1) (-1)) (by simp)
        simp [shapeAssembly, roleAt, htopNone, bottomValue]
      have hnorth : contribution gluePhysics.interactionLaw
          (shapeAssembly ⟨.tip n, .tip n, .absent⟩) (point (n + 1) 0)
          (tile .keystone) north = 1 := by
        unfold contribution
        rw [translate_north]
        simp only [zero_add]
        rw [htop]
        decide
      have hsouth : contribution gluePhysics.interactionLaw
          (shapeAssembly ⟨.tip n, .tip n, .absent⟩) (point (n + 1) 0)
          (tile .keystone) south = 1 := by
        unfold contribution
        rw [translate_south]
        simp only [zero_sub]
        rw [hbottom]
        decide
      have hpair := Finset.add_le_sum
        (s := (Finset.univ : Finset (Geometry.Direction 2)))
        (f := fun direction => contribution gluePhysics.interactionLaw
          (shapeAssembly ⟨.tip n, .tip n, .absent⟩) (point (n + 1) 0)
          (tile .keystone) direction)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ north)
        (Finset.mem_univ south) (by decide : north ≠ south)
      rw [hnorth, hsouth] at hpair
      exact hpair
  | pole n =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 1) 0) (parentRole := .keystone)
      · have hpositive : (0 : ℤ) < (n : ℤ) + 1 := by omega
        have htopNone := topValue_eq_none_of_nonpositive (.tip n) (point (n + 1) 0) (by simp)
        have hbottomNone := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 1) 0) (by simp)
        simp [shapeAssembly, roleAt, htopNone, hbottomNone, tailValue, ne_of_gt hpositive]
      · apply strongRoute (point (n + 1) 0) (point (n + 2) 0)
          .keystone .flagpole west
        · simp
          omega
        · decide
  | flag n =>
      apply canAttach_of_strongRoute current hcurrent hfree
        (parent := point (n + 2) 0) (parentRole := .flagpole)
      · have hpositive : (0 : ℤ) < (n : ℤ) + 2 := by omega
        have htopNone := topValue_eq_none_of_nonpositive (.tip n) (point (n + 2) 0) (by simp)
        have hbottomNone := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 2) 0) (by simp)
        simp [shapeAssembly, roleAt, htopNone, hbottomNone, tailValue, ne_of_gt hpositive]
      · apply strongRoute (point (n + 2) 0) (point (n + 3) 0)
          .flagpole .flag west
        · simp
          omega
        · decide

theorem ShapeReachable.valid {shape : Shape}
    (hreachable : ShapeReachable shape) : shape.Valid := by
  change Relation.ReflTransGen ShapeStep initialShape shape at hreachable
  induction hreachable with
  | refl => exact initialShape_valid
  | tail hprefix hstep ih =>
      rcases hstep with ⟨p, role, hnext⟩
      exact hnext.valid ih

theorem topOpen_reachable (n : ℕ) (bottom : Branch)
    (tail : TailStage) :
    Relation.ReflTransGen ShapeStep ⟨.start, bottom, tail⟩
      ⟨.open n, bottom, tail⟩ := by
  have hstem0 : Relation.ReflTransGen ShapeStep ⟨.start, bottom, tail⟩
      ⟨.stem0, bottom, tail⟩ :=
    Relation.ReflTransGen.refl.tail
      ⟨point 0 1, .topArm0, Next.topStem0 bottom tail⟩
  have hstem1 := hstem0.tail
    (show ShapeStep ⟨.stem0, bottom, tail⟩ ⟨.stem1, bottom, tail⟩ from
      ⟨point 0 2, .topArm1, Next.topStem1 bottom tail⟩)
  have hopen0 := hstem1.tail
    (show ShapeStep ⟨.stem1, bottom, tail⟩ ⟨.open 0, bottom, tail⟩ from
      ⟨point 0 3, .topArmTurn, Next.topOpen bottom tail⟩)
  induction n with
  | zero => exact hopen0
  | succ n ih =>
      exact ih.tail ⟨point (n + 1) 3, .topArmRepeat,
        Next.topRepeat n bottom tail⟩

theorem topBranch_reachable (top bottom : Branch) (tail : TailStage) :
    Relation.ReflTransGen ShapeStep ⟨.start, bottom, tail⟩
      ⟨top, bottom, tail⟩ := by
  cases top with
  | start => exact Relation.ReflTransGen.refl
  | stem0 =>
      exact Relation.ReflTransGen.refl.tail
        ⟨point 0 1, .topArm0, Next.topStem0 bottom tail⟩
  | stem1 =>
      exact (Relation.ReflTransGen.refl.tail
        (show ShapeStep ⟨.start, bottom, tail⟩ ⟨.stem0, bottom, tail⟩ from
          ⟨point 0 1, .topArm0, Next.topStem0 bottom tail⟩)).tail
        ⟨point 0 2, .topArm1, Next.topStem1 bottom tail⟩
  | «open» n => exact topOpen_reachable n bottom tail
  | turn n =>
      exact (topOpen_reachable n bottom tail).tail
        ⟨point (n + 1) 3, .topFingerTurn, Next.topTurn n bottom tail⟩
  | mid n =>
      exact ((topOpen_reachable n bottom tail).tail
        (show ShapeStep ⟨.open n, bottom, tail⟩ ⟨.turn n, bottom, tail⟩ from
          ⟨point (n + 1) 3, .topFingerTurn,
            Next.topTurn n bottom tail⟩)).tail
        ⟨point (n + 1) 2, .topFingerMid, Next.topMid n bottom tail⟩
  | tip n =>
      exact (((topOpen_reachable n bottom tail).tail
        (show ShapeStep ⟨.open n, bottom, tail⟩ ⟨.turn n, bottom, tail⟩ from
          ⟨point (n + 1) 3, .topFingerTurn,
            Next.topTurn n bottom tail⟩)).tail
        (show ShapeStep ⟨.turn n, bottom, tail⟩ ⟨.mid n, bottom, tail⟩ from
          ⟨point (n + 1) 2, .topFingerMid,
            Next.topMid n bottom tail⟩)).tail
        ⟨point (n + 1) 1, .topFingerTip, Next.topTip n bottom tail⟩

theorem bottomOpen_reachable (n : ℕ) (top : Branch)
    (tail : TailStage) :
    Relation.ReflTransGen ShapeStep ⟨top, .start, tail⟩
      ⟨top, .open n, tail⟩ := by
  have hstem0 : Relation.ReflTransGen ShapeStep ⟨top, .start, tail⟩
      ⟨top, .stem0, tail⟩ :=
    Relation.ReflTransGen.refl.tail
      ⟨point 0 (-1), .bottomArm0, Next.bottomStem0 top tail⟩
  have hstem1 := hstem0.tail
    (show ShapeStep ⟨top, .stem0, tail⟩ ⟨top, .stem1, tail⟩ from
      ⟨point 0 (-2), .bottomArm1, Next.bottomStem1 top tail⟩)
  have hopen0 := hstem1.tail
    (show ShapeStep ⟨top, .stem1, tail⟩ ⟨top, .open 0, tail⟩ from
      ⟨point 0 (-3), .bottomArmTurn, Next.bottomOpen top tail⟩)
  induction n with
  | zero => exact hopen0
  | succ n ih =>
      exact ih.tail ⟨point (n + 1) (-3), .bottomArmRepeat,
        Next.bottomRepeat n top tail⟩

theorem bottomBranch_reachable (top bottom : Branch)
    (tail : TailStage) :
    Relation.ReflTransGen ShapeStep ⟨top, .start, tail⟩
      ⟨top, bottom, tail⟩ := by
  cases bottom with
  | start => exact Relation.ReflTransGen.refl
  | stem0 =>
      exact Relation.ReflTransGen.refl.tail
        ⟨point 0 (-1), .bottomArm0, Next.bottomStem0 top tail⟩
  | stem1 =>
      exact (Relation.ReflTransGen.refl.tail
        (show ShapeStep ⟨top, .start, tail⟩ ⟨top, .stem0, tail⟩ from
          ⟨point 0 (-1), .bottomArm0, Next.bottomStem0 top tail⟩)).tail
        ⟨point 0 (-2), .bottomArm1, Next.bottomStem1 top tail⟩
  | «open» n => exact bottomOpen_reachable n top tail
  | turn n =>
      exact (bottomOpen_reachable n top tail).tail
        ⟨point (n + 1) (-3), .bottomFingerTurn, Next.bottomTurn n top tail⟩
  | mid n =>
      exact ((bottomOpen_reachable n top tail).tail
        (show ShapeStep ⟨top, .open n, tail⟩ ⟨top, .turn n, tail⟩ from
          ⟨point (n + 1) (-3), .bottomFingerTurn,
            Next.bottomTurn n top tail⟩)).tail
        ⟨point (n + 1) (-2), .bottomFingerMid, Next.bottomMid n top tail⟩
  | tip n =>
      exact (((bottomOpen_reachable n top tail).tail
        (show ShapeStep ⟨top, .open n, tail⟩ ⟨top, .turn n, tail⟩ from
          ⟨point (n + 1) (-3), .bottomFingerTurn,
            Next.bottomTurn n top tail⟩)).tail
        (show ShapeStep ⟨top, .turn n, tail⟩ ⟨top, .mid n, tail⟩ from
          ⟨point (n + 1) (-2), .bottomFingerMid,
            Next.bottomMid n top tail⟩)).tail
        ⟨point (n + 1) (-1), .bottomFingerTip, Next.bottomTip n top tail⟩

/-- The declarative cross-branch invariant is exact: it contains no
unreachable partial normal forms. -/
theorem Shape.Valid.reachable {shape : Shape} (hvalid : shape.Valid) :
    ShapeReachable shape := by
  rcases shape with ⟨top, bottom, tail⟩
  cases tail with
  | absent =>
      exact (topBranch_reachable top .start .absent).trans
        (bottomBranch_reachable top bottom .absent)
  | key n =>
      rcases hvalid with ⟨rfl, rfl⟩
      exact ((topBranch_reachable (.tip n) .start .absent).trans
        (bottomBranch_reachable (.tip n) (.tip n) .absent)).tail
          ⟨point (n + 1) 0, .keystone, Next.key n⟩
  | pole n =>
      rcases hvalid with ⟨rfl, rfl⟩
      have hkey := ((topBranch_reachable (.tip n) .start .absent).trans
        (bottomBranch_reachable (.tip n) (.tip n) .absent)).tail
          (show ShapeStep ⟨.tip n, .tip n, .absent⟩
              ⟨.tip n, .tip n, .key n⟩ from
            ⟨point (n + 1) 0, .keystone, Next.key n⟩)
      exact hkey.tail ⟨point (n + 2) 0, .flagpole, Next.pole n⟩
  | flag n =>
      rcases hvalid with ⟨rfl, rfl⟩
      have hkey := ((topBranch_reachable (.tip n) .start .absent).trans
        (bottomBranch_reachable (.tip n) (.tip n) .absent)).tail
          (show ShapeStep ⟨.tip n, .tip n, .absent⟩
              ⟨.tip n, .tip n, .key n⟩ from
            ⟨point (n + 1) 0, .keystone, Next.key n⟩)
      have hpole := hkey.tail
        (show ShapeStep ⟨.tip n, .tip n, .key n⟩
            ⟨.tip n, .tip n, .pole n⟩ from
          ⟨point (n + 2) 0, .flagpole, Next.pole n⟩)
      exact hpole.tail ⟨point (n + 3) 0, .flag, Next.flag n⟩

/-- One abstract transition has a genuine aTAM successor with precisely the
advertised target normal form. -/
theorem Next.exists_oneStep {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (current : system.State)
    (hcurrent : current.1 = shapeAssembly before) :
    ∃ nextState : system.State,
      system.OneStep current nextState ∧
        nextState.1 = shapeAssembly after := by
  let hattach := hnext.canAttach current hcurrent
  let nextState := system.attachState current p (tile role) hattach
  refine ⟨nextState, system.canAttach_oneStep current p (tile role) hattach, ?_⟩
  rw [system.attachState_val, hcurrent, ← hnext.shapeAssembly_place]

/-- Every reachable coordinate normal form is a legal finite production of
the exact Figure-4 system. -/
theorem ShapeReachable.exists_finiteProduction {shape : Shape}
    (hreachable : ShapeReachable shape) :
    ∃ state : system.State,
      system.FiniteProduces system.seedState state ∧
        state.1 = shapeAssembly shape := by
  change Relation.ReflTransGen ShapeStep initialShape shape at hreachable
  induction hreachable with
  | refl =>
      exact ⟨system.seedState, Relation.ReflTransGen.refl,
        initialShape_assembly.symm⟩
  | @tail middle finish hprefix hstep ih =>
      rcases ih with ⟨middleState, hproduces, hmiddle⟩
      rcases hstep with ⟨p, role, hnext⟩
      rcases hnext.exists_oneStep middleState hmiddle with
        ⟨finishState, hfinishStep, hfinish⟩
      exact ⟨finishState, hproduces.tail hfinishStep, hfinish⟩

end T18

end Witness

end Tile



end

-- source: Tile.Movies.BondTrace
section

namespace Tile

namespace Movies

open ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- One placement contributes the same bonded batch to two windows that agree
on whether every positive incident face crosses their boundaries. -/
theorem bondBatchOf_congr_of_positiveBoundary
    (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label))
    (first second : Geometry.Window d) {S : System d Label}
    (placement : S.Placement)
    (hboundary : ∀ direction,
      PositiveBond glue.interactionLaw final
          (Geometry.Face.based placement.position direction) →
        ((Geometry.Face.based placement.position direction ∈ first.boundary) ↔
          Geometry.Face.based placement.position direction ∈
            second.boundary)) :
    bondBatchOf glue final first placement =
      bondBatchOf glue final second placement := by
  have hfiltered :
      bondedEvents glue final
          (batchOf first placement.position placement.tile) =
        bondedEvents glue final
          (batchOf second placement.position placement.tile) := by
    unfold bondedEvents batchOf eventsOf
    induction directions d with
    | nil => rfl
    | cons direction rest ih =>
        simp only [List.filterMap_cons]
        change
          List.filter (eventuallyBondedB glue final)
              (List.filterMap
                (eventAt first placement.position placement.tile) rest) =
            List.filter (eventuallyBondedB glue final)
              (List.filterMap
                (eventAt second placement.position placement.tile) rest) at ih
        cases hport : placement.tile direction with
        | none =>
            have hfirstEvent :
                eventAt first placement.position placement.tile direction =
                  none := by
              simp [eventAt, hport]
            have hsecondEvent :
                eventAt second placement.position placement.tile direction =
                  none := by
              simp [eventAt, hport]
            rw [hfirstEvent, hsecondEvent]
            exact ih
        | some label =>
            let event : Event d Label :=
              ⟨placement.position, direction, label⟩
            by_cases hpositive : PositiveBond glue.interactionLaw final
                (Geometry.Face.based placement.position direction)
            · have hcross := hboundary direction hpositive
              change
                (first placement.position ≠ first
                    (Geometry.Position.translate direction.step
                      placement.position)) ↔
                  (second placement.position ≠ second
                    (Geometry.Position.translate direction.step
                      placement.position)) at hcross
              by_cases hfirst : first placement.position = first
                  (Geometry.Position.translate direction.step
                    placement.position)
              · have hsecond : second placement.position = second
                    (Geometry.Position.translate direction.step
                      placement.position) := by
                  by_contra hsecond
                  exact (hcross.mpr hsecond) hfirst
                have hfirstEvent :
                    eventAt first placement.position placement.tile direction =
                      none := by
                  simp [eventAt, hport, hfirst]
                have hsecondEvent :
                    eventAt second placement.position placement.tile direction =
                      none := by
                  simp [eventAt, hport, hsecond]
                rw [hfirstEvent, hsecondEvent]
                exact ih
              · have hsecond : second placement.position ≠ second
                    (Geometry.Position.translate direction.step
                      placement.position) := hcross.mp hfirst
                have hfirstEvent :
                    eventAt first placement.position placement.tile direction =
                      some event := by
                  simp [eventAt, hport, hfirst, event]
                have hsecondEvent :
                    eventAt second placement.position placement.tile direction =
                      some event := by
                  simp [eventAt, hport, hsecond, event]
                rw [hfirstEvent, hsecondEvent]
                simp only
                cases hevent : eventuallyBondedB glue final event <;>
                  simp only [List.filter_cons, hevent, Bool.false_eq_true,
                    if_false, if_true, ih]
            · have hnotEventually :
                  ¬EventuallyBonded glue final event := by
                rw [eventuallyBonded_iff]
                exact fun h => hpositive h.1
              have heventFalse : eventuallyBondedB glue final event = false :=
                Bool.eq_false_of_not_eq_true hnotEventually
              by_cases hfirst : first placement.position = first
                  (Geometry.Position.translate direction.step
                    placement.position)
              · have hfirstEvent :
                    eventAt first placement.position placement.tile direction =
                      none := by
                  simp [eventAt, hport, hfirst]
                by_cases hsecond : second placement.position = second
                    (Geometry.Position.translate direction.step
                      placement.position)
                · have hsecondEvent :
                      eventAt second placement.position placement.tile direction =
                        none := by
                    simp [eventAt, hport, hsecond]
                  rw [hfirstEvent, hsecondEvent]
                  exact ih
                · have hsecondEvent :
                      eventAt second placement.position placement.tile direction =
                        some event := by
                    simp [eventAt, hport, hsecond, event]
                  rw [hfirstEvent, hsecondEvent]
                  simp only [List.filter_cons, heventFalse, Bool.false_eq_true,
                    if_false]
                  exact ih
              · have hfirstEvent :
                    eventAt first placement.position placement.tile direction =
                      some event := by
                  simp [eventAt, hport, hfirst, event]
                by_cases hsecond : second placement.position = second
                    (Geometry.Position.translate direction.step
                      placement.position)
                · have hsecondEvent :
                      eventAt second placement.position placement.tile direction =
                        none := by
                    simp [eventAt, hport, hsecond]
                  rw [hfirstEvent, hsecondEvent]
                  simp only [List.filter_cons, heventFalse, Bool.false_eq_true,
                    if_false]
                  exact ih
                · have hsecondEvent :
                      eventAt second placement.position placement.tile direction =
                        some event := by
                    simp [eventAt, hport, hsecond, event]
                  rw [hfirstEvent, hsecondEvent]
                  simp only [List.filter_cons, heventFalse, Bool.false_eq_true,
                    if_false]
                  exact ih
  unfold bondBatchOf bondedBatch
  rw [hfiltered]
  by_cases hempty :
      (bondedEvents glue final
        (batchOf second placement.position placement.tile)).isEmpty
  · simp [hempty]
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq]
    apply Batch.ext
    · rfl
    · rfl

/-- Placement-wise positive-boundary agreement gives equality of the complete
chronological bond movies. -/
theorem bondMovieOf_congr_of_positiveBoundary
    (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label))
    (first second : Geometry.Window d) {S : System d Label}
    (placements : List S.Placement)
    (hboundary : ∀ face, PositiveBond glue.interactionLaw final face →
      (face ∈ first.boundary ↔ face ∈ second.boundary)) :
    bondMovieOf glue final first placements =
      bondMovieOf glue final second placements := by
  unfold bondMovieOf
  induction placements with
  | nil => rfl
  | cons placement rest ih =>
      simp only [List.filterMap_cons]
      rw [bondBatchOf_congr_of_positiveBoundary glue final first second
        placement (fun direction hpositive => hboundary _ hpositive)]
      rw [ih]

/-- Filtering never invents an event. -/
theorem bondedEvents_sublist (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) (batch : Batch d Label) :
    List.Sublist (bondedEvents glue final batch) batch.events := by
  exact List.filter_sublist

/-- The events retained by a bonded batch occur as a sublist of the exact
direction-ordered events emitted by its source placement. -/
theorem events_sublist_of_bondBatchOf_eq_some
    (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d)
    {S : System d Label} {placement : S.Placement} {batch : Batch d Label}
    (hbatch : bondBatchOf glue final window placement = some batch) :
    batch.events.Sublist
      (eventsOf window placement.position placement.tile) := by
  unfold bondBatchOf at hbatch
  let source := batchOf window placement.position placement.tile
  let events := bondedEvents glue final source
  change (if events.isEmpty then none else
      some { source with events := events }) = some batch at hbatch
  by_cases hempty : events.isEmpty
  · simp [hempty] at hbatch
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at hbatch
    subst batch
    simpa [source, batchOf, events] using
      bondedEvents_sublist glue final source

omit [DecidableEq Label] in
theorem facesOfMovie_eq_map_face (movie : List (Batch d Label)) :
    facesOfMovie movie = (eventsOfMovie movie).map Event.face := by
  induction movie with
  | nil => rfl
  | cons batch rest ih =>
      unfold facesOfMovie eventsOfMovie at ih ⊢
      simp only [List.flatMap_cons, Batch.faces, List.map_append]
      rw [ih]

omit [DecidableEq Label] in
/-- A movie whose batches are canonically determined by single events can be
reconstructed exactly from its flattened event list. -/
theorem movie_eq_map_ofEvent
    {movie : List (Batch d Label)}
    (hsingleton : ∀ batch ∈ movie, ∃ event, batch = Batch.ofEvent event) :
    movie = (eventsOfMovie movie).map Batch.ofEvent := by
  induction movie with
  | nil => rfl
  | cons batch rest ih =>
      rcases hsingleton batch (by simp) with ⟨event, rfl⟩
      have htail : ∀ tailBatch ∈ rest,
          ∃ tailEvent, tailBatch = Batch.ofEvent tailEvent := by
        intro tailBatch htailBatch
        exact hsingleton tailBatch (by simp [htailBatch])
      simp only [eventsOfMovie, List.flatMap_cons, Batch.ofEvent,
        List.singleton_append, List.map_cons]
      exact congrArg (List.cons (Batch.ofEvent event)) (ih htail)

/-- Filtering a generated placement batch preserves duplicate-freedom of its
canonical direction list. -/
theorem bondBatch_events_nodup
    (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d)
    {S : System d Label} {placement : S.Placement} {batch : Batch d Label}
    (hbatch : bondBatchOf glue final window placement = some batch) :
    batch.events.Nodup :=
  (eventsOf_nodup window placement.position placement.tile).sublist
    (events_sublist_of_bondBatchOf_eq_some glue final window hbatch)

/-- A genuine bonded placement batch has no repeated owner face. -/
theorem bondBatch_faces_nodup
    (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d)
    {S : System d Label} {placement : S.Placement} {batch : Batch d Label}
    (hbatch : bondBatchOf glue final window placement = some batch) :
    batch.faces.Nodup := by
  have hevents := bondBatch_events_nodup glue final window hbatch
  apply hevents.map_on
  intro first hfirst second hsecond hface
  have hf := event_of_bondBatchOf_eq_some glue final window hbatch hfirst
  have hs := event_of_bondBatchOf_eq_some glue final window hbatch hsecond
  apply eventsOf_direction_injective window placement.position placement.tile
      hf.1 hs.1
  simpa [Event.face] using congrArg Geometry.Face.direction hface

/-- Every retained bonded batch contains at least one event; empty filtered
batches are omitted by construction. -/
theorem bondBatch_events_nonempty
    (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d)
    {S : System d Label} {placement : S.Placement} {batch : Batch d Label}
    (hbatch : bondBatchOf glue final window placement = some batch) :
    batch.events ≠ [] := by
  unfold bondBatchOf at hbatch
  let source := batchOf window placement.position placement.tile
  let events := bondedEvents glue final source
  change (if events.isEmpty then none else
      some { source with events := events }) = some batch at hbatch
  by_cases hempty : events.isEmpty
  · simp [hempty] at hbatch
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at hbatch
    subst batch
    have hemptyFalse : events.isEmpty = false :=
      Bool.eq_false_of_not_eq_true hempty
    change events ≠ []
    exact List.isEmpty_eq_false_iff.mp hemptyFalse

/-- In a genuine retained batch, its explicit owner position agrees with the
source coordinate of every event. -/
theorem bondBatch_position_eq_event_source
    (glue : GluePhysics Label)
    (final : RawAssembly d (GluePort Label)) (window : Geometry.Window d)
    {S : System d Label} {placement : S.Placement} {batch : Batch d Label}
    (hbatch : bondBatchOf glue final window placement = some batch)
    {event : Event d Label} (hevent : event ∈ batch.events) :
    batch.position = event.source := by
  calc
    batch.position = placement.position :=
      bondBatchOf_eq_some_owner glue final window hbatch
    _ = event.source :=
      (mem_eventsOf_source window placement.position placement.tile
        (event_of_bondBatchOf_eq_some glue final window hbatch hevent).1).symm

/-- Across a genuine run, no oriented owner face can appear twice in the
bond-forming movie.  Within one placement this is direction uniqueness;
between placements it is the no-overwrite property of the run. -/
theorem facesOfMovie_bondMovieOf_nodup
    (glue : GluePhysics Label) (window : Geometry.Window d)
    {S : System d Label} {start final : S.State}
    {placements : List S.Placement}
    (run : S.PlacementRun start placements final) :
    (facesOfMovie (bondMovieOf glue final.1 window placements)).Nodup := by
  induction run with
  | nil => simp [bondMovieOf, facesOfMovie]
  | @cons before finish placement rest enabled tail ih =>
      cases hbatch : bondBatchOf glue finish.1 window placement with
      | none =>
          simpa [bondMovieOf, facesOfMovie, hbatch] using ih
      | some batch =>
          have hhead := bondBatch_faces_nodup glue finish.1 window hbatch
          have hfirstValue :
              (S.attachState before placement.position placement.tile
                enabled).1 placement.position = some placement.tile := by
            rw [S.attachState_val]
            exact Configuration.place_same _ _ _
          have hdisjoint : batch.faces.Disjoint
              (facesOfMovie (bondMovieOf glue finish.1 window rest)) := by
            rw [List.disjoint_left]
            intro face hheadFace htailFace
            rcases List.mem_map.mp hheadFace with
              ⟨headEvent, hheadEvent, rfl⟩
            rcases List.mem_flatMap.mp htailFace with
              ⟨tailBatch, htailBatch, htailFaceInBatch⟩
            rcases List.mem_map.mp htailFaceInBatch with
              ⟨tailEvent, htailEvent, hfaceEq⟩
            rcases (mem_bondMovieOf_iff glue finish.1 window rest
              tailBatch).mp htailBatch with
              ⟨later, hlater, hlaterBatch⟩
            have hheadGenerated := event_of_bondBatchOf_eq_some glue
              finish.1 window hbatch hheadEvent
            have htailGenerated := event_of_bondBatchOf_eq_some glue
              finish.1 window hlaterBatch htailEvent
            have hpositionEq : later.position = placement.position := by
              calc
                later.position = tailEvent.source :=
                  (mem_eventsOf_source window later.position later.tile
                    htailGenerated.1).symm
                _ = tailEvent.face.cell := rfl
                _ = headEvent.face.cell :=
                  congrArg Geometry.Face.cell hfaceEq
                _ = headEvent.source := rfl
                _ = placement.position :=
                  mem_eventsOf_source window placement.position
                    placement.tile hheadGenerated.1
            exact (tail.position_ne_of_start_value S hfirstValue hlater)
              hpositionEq
          simpa [bondMovieOf, facesOfMovie, hbatch] using
            hhead.append ih hdisjoint

end Movies

end Tile



end

-- source: Tile.Witness.T18.Envelope
section

namespace Tile

namespace Witness

namespace T18

/-- A branch control state determines its chosen repeat count uniquely. -/
theorem Branch.HasBackbone.unique {branch : Branch} {first second : ℕ}
    (hfirst : branch.HasBackbone first)
    (hsecond : branch.HasBackbone second) : first = second := by
  cases branch <;>
    simp [Branch.HasBackbone] at hfirst hsecond <;>
    omega

/-- A valid shape carrying unequal fixed backbones cannot contain any member
of the cooperative tail. -/
theorem Shape.tail_eq_absent_of_unequal_backbones
    {shape : Shape} {top bottom : ℕ} (hvalid : shape.Valid)
    (htop : shape.top.HasBackbone top)
    (hbottom : shape.bottom.HasBackbone bottom) (hne : top ≠ bottom) :
    shape.tail = .absent := by
  rcases shape with ⟨topBranch, bottomBranch, tail⟩
  cases tail with
  | absent => rfl
  | key n | pole n | flag n =>
      simp only [Shape.Valid] at hvalid
      rcases hvalid with ⟨rfl, rfl⟩
      exact (hne (htop.unique hbottom)).elim

/-- Validity supplies the no-tail field once the two stored backbone lengths
are unequal. -/
theorem Shape.noTailBackbones_of_valid
    {shape : Shape} {top bottom : ℕ} (hvalid : shape.Valid)
    (htop : shape.top.HasBackbone top)
    (hbottom : shape.bottom.HasBackbone bottom) (hne : top ≠ bottom) :
    shape.NoTailBackbones top bottom :=
  ⟨htop, hbottom,
    shape.tail_eq_absent_of_unequal_backbones hvalid htop hbottom hne⟩

theorem topValue_mem_unequalArmEnvelope {branch : Branch}
    {top bottom : ℕ} {p : Geometry.Position 2} {role : Role}
    (hbackbone : branch.HasBackbone top)
    (hvalue : topValue branch p = some role) :
    unequalArmEnvelope top bottom p := by
  cases branch with
  | start | stem0 | stem1 => simp [Branch.HasBackbone] at hbackbone
  | «open» actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      unfold topArmValue at hvalue
      split_ifs at hvalue with hone htwo hthree hrepeat
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · exact Or.inr (Or.inl ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩)
  | turn actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      split_ifs at hvalue with hfinger
      · subst p
        simp [unequalArmEnvelope]
      · unfold topArmValue at hvalue
        split_ifs at hvalue with hone htwo hthree hrepeat
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · exact Or.inr (Or.inl ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩)
  | mid actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      split_ifs at hvalue with hmid hturn
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · unfold topArmValue at hvalue
        split_ifs at hvalue with hone htwo hthree hrepeat
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · exact Or.inr (Or.inl ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩)
  | tip actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [topValue] at hvalue
      split_ifs at hvalue with htip hmid hturn
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · unfold topArmValue at hvalue
        split_ifs at hvalue with hone htwo hthree hrepeat
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · exact Or.inr (Or.inl ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩)

theorem bottomValue_mem_unequalArmEnvelope {branch : Branch}
    {top bottom : ℕ} {p : Geometry.Position 2} {role : Role}
    (hbackbone : branch.HasBackbone bottom)
    (hvalue : bottomValue branch p = some role) :
    unequalArmEnvelope top bottom p := by
  cases branch with
  | start | stem0 | stem1 => simp [Branch.HasBackbone] at hbackbone
  | «open» actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      unfold bottomArmValue at hvalue
      split_ifs at hvalue with hone htwo hthree hrepeat
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · exact Or.inr (Or.inr (Or.inl
          ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩))
  | turn actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      split_ifs at hvalue with hfinger
      · subst p
        simp [unequalArmEnvelope]
      · unfold bottomArmValue at hvalue
        split_ifs at hvalue with hone htwo hthree hrepeat
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · exact Or.inr (Or.inr (Or.inl
            ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩))
  | mid actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      split_ifs at hvalue with hmid hturn
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · unfold bottomArmValue at hvalue
        split_ifs at hvalue with hone htwo hthree hrepeat
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · exact Or.inr (Or.inr (Or.inl
            ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩))
  | tip actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      simp only [bottomValue] at hvalue
      split_ifs at hvalue with htip hmid hturn
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · subst p
        simp [unequalArmEnvelope]
      · unfold bottomArmValue at hvalue
        split_ifs at hvalue with hone htwo hthree hrepeat
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · subst p
          simp [unequalArmEnvelope]
        · exact Or.inr (Or.inr (Or.inl
            ⟨hrepeat.2.1, hrepeat.2.2, hrepeat.1⟩))

/-- Every target tile in a no-tail unequal-backbone prefix belongs to the
explicit six-piece envelope. -/
theorem Shape.NoTailBackbones.support_subset_unequalArmEnvelope
    {shape : Shape} {top bottom : ℕ}
    (hshape : shape.NoTailBackbones top bottom)
    {p : Geometry.Position 2} (hoccupied : p ∈ (shapeAssembly shape).support) :
    unequalArmEnvelope top bottom p := by
  change (roleAt shape p).map tile ≠ none at hoccupied
  cases hrole : roleAt shape p with
  | none => simp [hrole] at hoccupied
  | some role =>
      by_cases horigin : p = Geometry.Position.origin
      · subst p
        exact Or.inl ⟨rfl, by simp, by simp⟩
      · simp only [roleAt, horigin, ↓reduceIte] at hrole
        cases htop : topValue shape.top p with
        | some topRole =>
            exact topValue_mem_unequalArmEnvelope hshape.1 htop
        | none =>
            simp only [htop] at hrole
            cases hbottom : bottomValue shape.bottom p with
            | some bottomRole =>
                exact bottomValue_mem_unequalArmEnvelope hshape.2.1 hbottom
            | none =>
                simp only [hbottom, hshape.2.2, tailValue] at hrole
                cases hrole

/-- Every tile in the completed equal-arm target belongs to the explicit
flagged envelope.  The proof reads the total coordinate functions for the
two arms and the tail; the envelope is therefore a theorem about the target
semantics, not an assumption licensed by the drawing. -/
theorem equalFlagged_support_subset_flaggedEnvelope (repeats : ℕ)
    {p : Geometry.Position 2}
    (hoccupied : p ∈
      (shapeAssembly ⟨.tip repeats, .tip repeats, .flag repeats⟩).support) :
    flaggedEnvelope repeats p := by
  change (roleAt ⟨.tip repeats, .tip repeats, .flag repeats⟩ p).map tile ≠
    none at hoccupied
  cases hrole : roleAt ⟨.tip repeats, .tip repeats, .flag repeats⟩ p with
  | none => simp [hrole] at hoccupied
  | some role =>
      by_cases horigin : p = Geometry.Position.origin
      · left
        left
        rw [horigin]
        apply funext
        exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
      · simp only [roleAt, horigin, ↓reduceIte] at hrole
        cases htop : topValue (.tip repeats) p with
        | some topRole =>
            left
            exact topValue_mem_criticalEnvelope
              (by simp [Branch.HasBackbone]) htop
        | none =>
            simp only [htop] at hrole
            cases hbottom : bottomValue (.tip repeats) p with
            | some bottomRole =>
                left
                exact bottomValue_mem_criticalEnvelope
                  (by simp [Branch.HasBackbone]) hbottom
            | none =>
                simp only [hbottom, tailValue] at hrole
                split_ifs at hrole with hflag hpole hkey
                · exact Or.inr (Or.inr hflag)
                · exact Or.inr (Or.inl hpole)
                · left
                  subst p
                  simp [criticalEnvelope]

theorem unequalArmEnvelope_far_from_upperWest
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top) :
    ∀ q, unequalArmEnvelope top bottom q →
      ¬Blocks.WithinOneFace (point (bottom : ℤ) 1) q := by
  intro q hq hnear
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [unequalArmEnvelope, point_zero, point_one] at hq <;>
    rcases hq with hstem | htop | hbottom | htopFinger | hbottomFinger
  all_goals
    rcases ‹_ ∧ _ ∧ _› with ⟨_, _, _⟩ <;> omega

theorem unequalArmEnvelope_far_from_missingUpper
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top) :
    ∀ q, unequalArmEnvelope top bottom q →
      ¬Blocks.WithinOneFace (missingUpper bottom) q := by
  intro q hq hnear
  change Blocks.WithinOneFace (point ((bottom : ℤ) + 1) 1) q at hnear
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [unequalArmEnvelope, point_zero, point_one] at hq <;>
    rcases hq with hstem | htop | hbottom | htopFinger | hbottomFinger
  all_goals
    rcases ‹_ ∧ _ ∧ _› with ⟨_, _, _⟩ <;> omega

theorem unequalArmEnvelope_far_from_lowerWest
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top) :
    ∀ q, unequalArmEnvelope top bottom q →
      ¬Blocks.WithinOneFace (point (top : ℤ) (-1)) q := by
  intro q hq hnear
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [unequalArmEnvelope, point_zero, point_one] at hq <;>
    rcases hq with hstem | htop | hbottom | htopFinger | hbottomFinger
  all_goals
    rcases ‹_ ∧ _ ∧ _› with ⟨_, _, _⟩ <;> omega

theorem unequalArmEnvelope_far_from_missingLower
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top) :
    ∀ q, unequalArmEnvelope top bottom q →
      ¬Blocks.WithinOneFace (missingLower top) q := by
  intro q hq hnear
  change Blocks.WithinOneFace (point ((top : ℤ) + 1) (-1)) q at hnear
  rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl <;>
    simp only [unequalArmEnvelope, point_zero, point_one] at hq <;>
    rcases hq with hstem | htop | hbottom | htopFinger | hbottomFinger
  all_goals
    rcases ‹_ ∧ _ ∧ _› with ⟨_, _, _⟩ <;> omega

/-- Every member of the two-column upper exit family is farther than one
target-grid face from the complete unequal-arm envelope.  The west-column
case is why the shortened arm needs a two-column launcher margin. -/
theorem unequalArmEnvelope_far_from_upperExitFamily
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hp : upperExitFamily bottom p) :
    ∀ q, unequalArmEnvelope top bottom q → ¬Blocks.WithinOneFace p q := by
  rcases hp with rfl | rfl
  · exact unequalArmEnvelope_far_from_upperWest hmargin hgap
  · exact unequalArmEnvelope_far_from_missingUpper hmargin hgap

/-- Every member of the two-column lower exit family is farther than one
target-grid face from the complete unequal-arm envelope. -/
theorem unequalArmEnvelope_far_from_lowerExitFamily
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hp : lowerExitFamily top p) :
    ∀ q, unequalArmEnvelope top bottom q → ¬Blocks.WithinOneFace p q := by
  rcases hp with rfl | rfl
  · exact unequalArmEnvelope_far_from_lowerWest hmargin hgap
  · exact unequalArmEnvelope_far_from_missingLower hmargin hgap

/-- A first flagpole-block placement, whether retained at the long column or
normalized to the short column, is farther than one target-grid face from the
complete unequal-arm envelope. -/
theorem unequalArmEnvelope_far_from_tailExitFamily
    {top bottom : ℕ} (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hp : tailExitFamily top bottom p) :
    ∀ q, unequalArmEnvelope top bottom q → ¬Blocks.WithinOneFace p q := by
  rcases hp with rfl | rfl
  all_goals
    intro q hq hnear
    rcases withinOneFace_point_cases hnear with
        rfl | rfl | rfl | rfl | rfl <;>
      simp only [unequalArmEnvelope, point_zero, point_one] at hq <;>
      rcases hq with hstem | htop | hbottom | htopFinger | hbottomFinger
  all_goals
    rcases ‹_ ∧ _ ∧ _› with ⟨_, _, _⟩ <;> omega

theorem upperExitFamily_ne_origin {bottom : ℕ} (hmargin : 2 ≤ bottom)
    {p : Geometry.Position 2} (hp : upperExitFamily bottom p) :
    p ≠ Geometry.Position.origin := by
  rcases hp with rfl | rfl <;>
    intro heq <;>
    have hx := congrFun heq 0 <;>
    simp [missingUpper, Geometry.Position.origin] at hx <;>
    omega

theorem lowerExitFamily_ne_origin {top bottom : ℕ}
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hp : lowerExitFamily top p) :
    p ≠ Geometry.Position.origin := by
  rcases hp with rfl | rfl <;>
    intro heq <;>
    have hx := congrFun heq 0 <;>
    simp [missingLower, Geometry.Position.origin] at hx <;>
    omega

theorem tailExitFamily_ne_origin {top bottom : ℕ}
    (hmargin : 2 ≤ bottom) {p : Geometry.Position 2}
    (hp : tailExitFamily top bottom p) :
    p ≠ Geometry.Position.origin := by
  rcases hp with rfl | rfl <;>
    intro heq <;>
    have hx := congrFun heq 0 <;>
    simp [Geometry.Position.origin] at hx <;>
    omega

/-- Figure-7 no-neighbor theorem for any no-tail target prefix with the fixed
unequal arm backbones. -/
theorem Shape.NoTailBackbones.no_target_neighbor_exitFamily
    {shape : Shape} {top bottom : ℕ}
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2}
    (hp : upperExitFamily bottom p ∨ lowerExitFamily top p) :
    ∀ q, q ∈ (shapeAssembly shape).support →
      ¬Blocks.WithinOneFace p q := by
  intro q hq
  have henvelope := hshape.support_subset_unequalArmEnvelope hq
  rcases hp with hupper | hlower
  · exact unequalArmEnvelope_far_from_upperExitFamily hmargin hgap hupper q
      henvelope
  · exact unequalArmEnvelope_far_from_lowerExitFamily hmargin hgap hlower q
      henvelope

/-- Direct flagpole-event companion to the two port-exit theorem. -/
theorem Shape.NoTailBackbones.no_target_neighbor_tailExitFamily
    {shape : Shape} {top bottom : ℕ}
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hp : tailExitFamily top bottom p) :
    ∀ q, q ∈ (shapeAssembly shape).support →
      ¬Blocks.WithinOneFace p q := by
  intro q hq
  exact unequalArmEnvelope_far_from_tailExitFamily hmargin hgap hp q
    (hshape.support_subset_unequalArmEnvelope hq)

end T18

end Witness

end Tile



end

-- source: Tile.Movies.Splice
section

namespace Tile

namespace Movies

open ATAM

variable {d : ℕ} {Label : Type*}

section Scheduler

variable [DecidableEq Label]

/-- Seed-bond clearance supplies a vacuous endpoint transfer.  This wrapper
preserves the former distant-window API while the general scheduler consumes
the positive transfer interface above. -/
theorem seedEndpointTransfer_of_clear
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d) (sourceFinal targetCurrent : S.State)
    (hclear : SeedBondClear S sourceFinal window) :
    SeedEndpointTransfer S window translation sourceFinal targetCurrent := by
  intro q sourceTile targetTile direction _hsourceFinal hboundary hpositive
    hseed _htargetSeed _hport
  have hnone : S.seed q = none :=
    hclear (Geometry.Face.based q direction) hboundary hpositive
  rw [hnone] at hseed
  contradiction

/-- Seed-bond clearance also supplies a vacuous seed-endpoint match. -/
theorem seedEndpointMatch_of_clear
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d) (sourceFinal : S.State)
    (hclear : SeedBondClear S sourceFinal window) :
    SeedEndpointMatch S window translation sourceFinal := by
  intro q sourceTile direction _hsourceFinal hboundary hpositive hseed
  have hnone : S.seed q = none :=
    hclear (Geometry.Face.based q direction) hboundary hpositive
  rw [hnone] at hseed
  contradiction

/-- Compatibility interface for distant windows whose positive boundary
bonds have no seed-owned endpoint.  The two explicit seed-subconfiguration
hypotheses record the source-prefix invariant needed by the single general
scheduler; clearance makes the richer time-zero matching obligations
vacuous. -/
theorem finiteSplice_from
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal rightFinal leftCurrent rightCurrent hybrid : S.State}
    {leftPlacements rightPlacements leftRemaining rightRemaining :
      List S.Placement}
    (leftOriginal : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightOriginal : S.PlacementRun S.seedState rightPlacements rightFinal)
    (leftSuffix : S.PlacementRun leftCurrent leftRemaining leftFinal)
    (rightSuffix : S.PlacementRun rightCurrent rightRemaining rightFinal)
    (hglobal : bondMovieOf S.glue leftFinal.1 window leftPlacements =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightPlacements)
    (hremaining : bondMovieOf S.glue leftFinal.1 window leftRemaining =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightRemaining)
    (hseedClearLeft : SeedBondClear S leftFinal window)
    (hseedClearRight : SeedBondClear S rightFinal
      (window.translate translation))
    (hseedLeftCurrent :
      Configuration.IsSubconfiguration S.seed leftCurrent.1)
    (hseedRightCurrent :
      Configuration.IsSubconfiguration S.seed rightCurrent.1)
    (hhybrid : hybrid.1 = hybridRaw window translation
      leftCurrent.1 rightCurrent.1) :
    ∃ finish : S.State,
      S.FiniteProduces hybrid finish ∧
        finish.1 = hybridRaw window translation leftFinal.1 rightFinal.1 := by
  exact finiteSplice_from_with_seedInterface S window translation
    leftOriginal rightOriginal leftSuffix rightSuffix hglobal hremaining
    (seedEndpointMatch_of_clear S window translation leftFinal
      hseedClearLeft)
    (seedEndpointMatch_of_clear S (window.translate translation)
      (-translation) rightFinal hseedClearRight)
    (fun {_} _ => seedEndpointTransfer_of_clear S window translation
      leftFinal _ hseedClearLeft)
    (fun {_} _ => seedEndpointTransfer_of_clear S
      (window.translate translation) (-translation) rightFinal _
        hseedClearRight)
    hseedLeftCurrent hseedRightCurrent hhybrid

/-- Finite one-sided bond-forming Window Movie Lemma in the first run's
coordinate frame.  The result retains the first run's false shore and the
normalized second run's true shore. -/
theorem finiteBondWindowSplice
    (S : System d Label) (window : Geometry.Window d)
    (translation : Geometry.Position d)
    {leftFinal rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun S.seedState leftPlacements leftFinal)
    (rightRun : S.PlacementRun S.seedState rightPlacements rightFinal)
    (hseedLeft : S.seed.support ⊆ window.shore false)
    (hseedRight : S.seed.support ⊆
      (window.translate translation).shore false)
    (hseedBondLeft : SeedBondClear S leftFinal window)
    (hseedBondRight : SeedBondClear S rightFinal
      (window.translate translation))
    (hmovie : bondMovieOf S.glue leftFinal.1 window leftPlacements =
      normalizedBondMovie S.glue rightFinal.1 window translation
        rightPlacements) :
    ∃ finish : S.State,
      S.FiniteProduces S.seedState finish ∧
        finish.1 = hybridRaw window translation leftFinal.1 rightFinal.1 := by
  have hinitial : S.seedState.1 = hybridRaw window translation
      S.seedState.1 S.seedState.1 := by
    change S.seed = hybridRaw window translation S.seed S.seed
    exact (hybridRaw_seed window translation S.seed
      hseedLeft hseedRight).symm
  exact finiteSplice_from S window translation leftRun rightRun leftRun
    rightRun hmovie hmovie hseedBondLeft hseedBondRight
      (Configuration.isSubconfiguration_refl S.seed)
      (Configuration.isSubconfiguration_refl S.seed) hinitial

end Scheduler

end Movies

end Tile



end

-- source: Tile.Negative.ProductionCore
section

namespace Tile

namespace Negative

open ATAM

open Witness.T18

@[simp]
theorem equalFlaggedShape_valid (repeats : ℕ) :
    (equalFlaggedShape repeats).Valid := by
  simp [equalFlaggedShape, Shape.Valid]

/-- The advertised equal-arm flagged normal form is a genuine finite target
production. -/
theorem exists_equalFlaggedState (repeats : ℕ) :
    ∃ state : Witness.T18.system.State,
      Witness.T18.system.FiniteProduces Witness.T18.system.seedState state ∧
        state.1 = shapeAssembly (equalFlaggedShape repeats) := by
  exact (equalFlaggedShape_valid repeats).reachable.exists_finiteProduction

/-- The flagpole coordinate is represented in the equal-arm flagged target. -/
theorem flagpole_mem_equalFlaggedShape (repeats : ℕ) :
    point ((repeats : ℤ) + 2) 0 ∈
      (shapeAssembly (equalFlaggedShape repeats)).support := by
  have htail : tailValue (equalFlaggedShape repeats).tail
      (point ((repeats : ℤ) + 2) 0) = some .flagpole := by
    simp [equalFlaggedShape, tailValue]
  have hrole : roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 2) 0) = some .flagpole :=
    roleAt_eq_some_of_tailValue htail
  simp [shapeAssembly, hrole]

/-- A decoded upper fingertip at the advertised column fixes the whole
upper branch's repeat count.  This is a predecessor fact encoded by the
target normal form, not a temporal assumption extracted from Figure 4. -/
theorem Branch.hasBackbone_of_topFingerTip_at
    {branch : Branch} {repeats : ℕ}
    (hvalue : topValue branch (point ((repeats : ℤ) + 1) 1) =
      some .topFingerTip) :
    branch.HasBackbone repeats := by
  rcases (topValue_eq_topFingerTip_iff branch _).mp hvalue with
    ⟨actual, hbranch, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  rw [hbranch]
  simp [Branch.HasBackbone]

/-- The upper finger's middle cell likewise certifies that its arm has
already chosen the advertised repeat count. -/
theorem Branch.hasBackbone_of_topFingerMid_at
    {branch : Branch} {repeats : ℕ}
    (hvalue : topValue branch (point ((repeats : ℤ) + 1) 2) =
      some .topFingerMid) :
    branch.HasBackbone repeats := by
  rcases topFingerMid_support hvalue with ⟨actual, hstage, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  rcases hstage with rfl | rfl <;> simp [Branch.HasBackbone]

/-- Lower-track counterpart of `hasBackbone_of_topFingerTip_at`. -/
theorem Branch.hasBackbone_of_bottomFingerTip_at
    {branch : Branch} {repeats : ℕ}
    (hvalue : bottomValue branch (point ((repeats : ℤ) + 1) (-1)) =
      some .bottomFingerTip) :
    branch.HasBackbone repeats := by
  rcases (bottomValue_eq_bottomFingerTip_iff branch _).mp hvalue with
    ⟨actual, hbranch, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  rw [hbranch]
  simp [Branch.HasBackbone]

/-- The lower finger's middle cell fixes the lower backbone length. -/
theorem Branch.hasBackbone_of_bottomFingerMid_at
    {branch : Branch} {repeats : ℕ}
    (hvalue : bottomValue branch (point ((repeats : ℤ) + 1) (-2)) =
      some .bottomFingerMid) :
    branch.HasBackbone repeats := by
  rcases bottomFingerMid_support hvalue with ⟨actual, hstage, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  rcases hstage with rfl | rfl <;> simp [Branch.HasBackbone]

/-- Every chosen positive-length upper backbone contains its final repeat
tile at the advertised arm coordinate. -/
theorem Branch.topArmRepeat_at_of_hasBackbone
    {branch : Branch} {repeats : ℕ} (hpositive : 1 ≤ repeats)
    (hbackbone : branch.HasBackbone repeats) :
    topValue branch (point (repeats : ℤ) 3) = some .topArmRepeat := by
  cases branch with
  | start | stem0 | stem1 => simp [Branch.HasBackbone] at hbackbone
  | «open» actual | turn actual | mid actual | tip actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      have hpositive' : 1 ≤ (repeats : ℤ) := by omega
      have hnonzero : repeats ≠ 0 := by omega
      simp [topValue, topArmValue, hpositive', hnonzero]

/-- Lower-track counterpart of `topArmRepeat_at_of_hasBackbone`. -/
theorem Branch.bottomArmRepeat_at_of_hasBackbone
    {branch : Branch} {repeats : ℕ} (hpositive : 1 ≤ repeats)
    (hbackbone : branch.HasBackbone repeats) :
    bottomValue branch (point (repeats : ℤ) (-3)) =
      some .bottomArmRepeat := by
  cases branch with
  | start | stem0 | stem1 => simp [Branch.HasBackbone] at hbackbone
  | «open» actual | turn actual | mid actual | tip actual =>
      simp only [Branch.HasBackbone] at hbackbone
      subst actual
      have hpositive' : 1 ≤ (repeats : ℤ) := by omega
      have hnonzero : repeats ≠ 0 := by omega
      simp [bottomValue, bottomArmValue, hpositive', hnonzero]

/-- Every nonempty cooperative-tail phase is available only after both
fingers, hence both arm backbones, have completed at the same repeat count. -/
theorem Shape.hasBackbones_of_tailStage
    {shape : Shape} {repeats : ℕ} (hvalid : shape.Valid)
    (hstage : shape.tail = .key repeats ∨ shape.tail = .pole repeats ∨
      shape.tail = .flag repeats) :
    shape.top.HasBackbone repeats ∧ shape.bottom.HasBackbone repeats := by
  rcases shape with ⟨top, bottom, tail⟩
  rcases hstage with rfl | rfl | rfl
  all_goals
    simp only [Shape.Valid] at hvalid
    rcases hvalid with ⟨rfl, rfl⟩
    simp [Branch.HasBackbone]

/-- A keystone at its exact coordinate certifies both equal arm backbones. -/
theorem Shape.hasBackbones_of_keystone_at
    {shape : Shape} {repeats : ℕ} (hvalid : shape.Valid)
    (hrole : roleAt shape (point ((repeats : ℤ) + 1) 0) =
      some .keystone) :
    shape.top.HasBackbone repeats ∧ shape.bottom.HasBackbone repeats := by
  have htail := tailValue_eq_some_of_roleAt (shape := shape)
    (role := Role.keystone) rfl hrole
  rcases keystone_tailSupport htail with ⟨actual, hstage, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  exact Tile.Negative.Shape.hasBackbones_of_tailStage hvalid hstage

/-- A flagpole at its exact coordinate has the same predecessor consequence. -/
theorem Shape.hasBackbones_of_flagpole_at
    {shape : Shape} {repeats : ℕ} (hvalid : shape.Valid)
    (hrole : roleAt shape (point ((repeats : ℤ) + 2) 0) =
      some .flagpole) :
    shape.top.HasBackbone repeats ∧ shape.bottom.HasBackbone repeats := by
  have htail := tailValue_eq_some_of_roleAt (shape := shape)
    (role := Role.flagpole) rfl hrole
  rcases flagpole_tailSupport htail with ⟨actual, hstage, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  exact Tile.Negative.Shape.hasBackbones_of_tailStage hvalid (Or.inr hstage)

/-- The terminal flag still carries the full equal-arm predecessor core. -/
theorem Shape.hasBackbones_of_flag_at
    {shape : Shape} {repeats : ℕ} (hvalid : shape.Valid)
    (hrole : roleAt shape (point ((repeats : ℤ) + 3) 0) = some .flag) :
    shape.top.HasBackbone repeats ∧ shape.bottom.HasBackbone repeats := by
  have htail := tailValue_eq_some_of_roleAt (shape := shape)
    (role := Role.flag) rfl hrole
  rcases flag_tailSupport htail with ⟨actual, hstage, hpoint⟩
  have hactual : actual = repeats := by
    have hx := congrFun hpoint 0
    simp at hx
    omega
  subst actual
  exact Tile.Negative.Shape.hasBackbones_of_tailStage hvalid
    (Or.inr (Or.inr hstage))

@[simp]
theorem equalFlaggedShape_topFingerTip (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) 1) = some .topFingerTip := by
  apply roleAt_eq_some_of_topValue
  simp [equalFlaggedShape, topValue]

@[simp]
theorem equalFlaggedShape_topFingerMid (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) 2) = some .topFingerMid := by
  apply roleAt_eq_some_of_topValue
  simp [equalFlaggedShape, topValue]

@[simp]
theorem equalFlaggedShape_topFingerTurn (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) 3) = some .topFingerTurn := by
  apply roleAt_eq_some_of_topValue
  simp [equalFlaggedShape, topValue]

@[simp]
theorem equalFlaggedShape_bottomFingerTip (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) (-1)) = some .bottomFingerTip := by
  apply roleAt_eq_some_of_bottomValue
  simp [equalFlaggedShape, bottomValue]

@[simp]
theorem equalFlaggedShape_bottomFingerMid (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) (-2)) = some .bottomFingerMid := by
  apply roleAt_eq_some_of_bottomValue
  simp [equalFlaggedShape, bottomValue]

@[simp]
theorem equalFlaggedShape_bottomFingerTurn (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) (-3)) = some .bottomFingerTurn := by
  apply roleAt_eq_some_of_bottomValue
  simp [equalFlaggedShape, bottomValue]

@[simp]
theorem equalFlaggedShape_keystone (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 1) 0) = some .keystone := by
  apply roleAt_eq_some_of_tailValue
  simp [equalFlaggedShape, tailValue]

@[simp]
theorem equalFlaggedShape_flagpole (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 2) 0) = some .flagpole := by
  apply roleAt_eq_some_of_tailValue
  simp [equalFlaggedShape, tailValue]

@[simp]
theorem equalFlaggedShape_flag (repeats : ℕ) :
    roleAt (equalFlaggedShape repeats)
      (point ((repeats : ℤ) + 3) 0) = some .flag := by
  apply roleAt_eq_some_of_tailValue
  simp [equalFlaggedShape, tailValue]

/-- In a prefix of the selected final target, seeing the last advertised
upper repeat tile fixes the upper branch at exactly that length.  A longer
branch would place another repeat where the final target has its turn tile,
contradicting immutable subconfiguration inclusion. -/
theorem Shape.topBackbone_of_armRepeat_at
    {shape : Shape} {repeats : ℕ}
    (hsub : Configuration.IsSubconfiguration (shapeAssembly shape)
      (shapeAssembly (equalFlaggedShape repeats)))
    (hrole : roleAt shape (point (repeats : ℤ) 3) =
      some .topArmRepeat) :
    shape.top.HasBackbone repeats := by
  have htop := topValue_eq_some_of_roleAt (shape := shape)
    (role := Role.topArmRepeat) rfl hrole
  rcases topArmRepeat_support htop with
    ⟨actual, hstage, _hrow, _hpositive, hle⟩
  have hnotLong : ¬repeats < actual := by
    intro hlong
    have hnextPositive : 1 ≤ (repeats : ℤ) + 1 := by omega
    have hnextLe : (repeats : ℤ) + 1 ≤ (actual : ℤ) := by omega
    have hnextNe : (repeats : ℤ) + 1 ≠ 0 := by omega
    have hnextArm : topArmValue actual
        (point ((repeats : ℤ) + 1) 3) = some .topArmRepeat := by
      simp [topArmValue, hnextPositive, hnextLe, hnextNe]
    have hnotTurn : point ((repeats : ℤ) + 1) 3 ≠
        point ((actual : ℤ) + 1) 3 := by
      intro heq
      have hx := congrFun heq 0
      simp at hx
      omega
    have hnextTop : topValue shape.top
        (point ((repeats : ℤ) + 1) 3) = some .topArmRepeat := by
      rcases hstage with hstage | hstage | hstage | hstage
      all_goals rw [hstage]
      all_goals simp [topValue, hnextArm, hnotTurn]
    have hnextRole := roleAt_eq_some_of_topValue (shape := shape) hnextTop
    have hnextMem : point ((repeats : ℤ) + 1) 3 ∈
        (shapeAssembly shape).support := by
      change (roleAt shape (point ((repeats : ℤ) + 1) 3)).map tile ≠ none
      simp [hnextRole]
    have hforced := roleAt_eq_of_shapeAssembly_subconfiguration hsub hnextMem
      (equalFlaggedShape_topFingerTurn repeats)
    rw [hnextRole] at hforced
    contradiction
  have hactual : actual = repeats := by
    have hx : (repeats : ℤ) ≤ (actual : ℤ) := by simpa using hle
    omega
  subst actual
  rcases hstage with hstage | hstage | hstage | hstage <;>
    rw [hstage] <;> simp [Branch.HasBackbone]

/-- Lower-track counterpart of `topBackbone_of_armRepeat_at`. -/
theorem Shape.bottomBackbone_of_armRepeat_at
    {shape : Shape} {repeats : ℕ}
    (hsub : Configuration.IsSubconfiguration (shapeAssembly shape)
      (shapeAssembly (equalFlaggedShape repeats)))
    (hrole : roleAt shape (point (repeats : ℤ) (-3)) =
      some .bottomArmRepeat) :
    shape.bottom.HasBackbone repeats := by
  have hbottom := bottomValue_eq_some_of_roleAt (shape := shape)
    (role := Role.bottomArmRepeat) rfl hrole
  rcases bottomArmRepeat_support hbottom with
    ⟨actual, hstage, _hrow, _hpositive, hle⟩
  have hnotLong : ¬repeats < actual := by
    intro hlong
    have hnextPositive : 1 ≤ (repeats : ℤ) + 1 := by omega
    have hnextLe : (repeats : ℤ) + 1 ≤ (actual : ℤ) := by omega
    have hnextNe : (repeats : ℤ) + 1 ≠ 0 := by omega
    have hnextArm : bottomArmValue actual
        (point ((repeats : ℤ) + 1) (-3)) = some .bottomArmRepeat := by
      simp [bottomArmValue, hnextPositive, hnextLe, hnextNe]
    have hnotTurn : point ((repeats : ℤ) + 1) (-3) ≠
        point ((actual : ℤ) + 1) (-3) := by
      intro heq
      have hx := congrFun heq 0
      simp at hx
      omega
    have hnextBottom : bottomValue shape.bottom
        (point ((repeats : ℤ) + 1) (-3)) = some .bottomArmRepeat := by
      rcases hstage with hstage | hstage | hstage | hstage
      all_goals rw [hstage]
      all_goals simp [bottomValue, hnextArm, hnotTurn]
    have hnextRole := roleAt_eq_some_of_bottomValue
      (shape := shape) hnextBottom
    have hnextMem : point ((repeats : ℤ) + 1) (-3) ∈
        (shapeAssembly shape).support := by
      change (roleAt shape (point ((repeats : ℤ) + 1) (-3))).map tile ≠ none
      simp [hnextRole]
    have hforced := roleAt_eq_of_shapeAssembly_subconfiguration hsub hnextMem
      (equalFlaggedShape_bottomFingerTurn repeats)
    rw [hnextRole] at hforced
    contradiction
  have hactual : actual = repeats := by
    have hx : (repeats : ℤ) ≤ (actual : ℤ) := by simpa using hle
    omega
  subst actual
  rcases hstage with hstage | hstage | hstage | hstage <;>
    rw [hstage] <;> simp [Branch.HasBackbone]

/-- In the final equal-arm assembly, a represented cell within one face of
either upper critical port block is exactly the upper tip, upper middle, or
keystone.  The lower bound excludes the launcher column from this far-east
local calculation. -/
theorem near_upperExitFamily_of_mem_equalFlaggedShape
    {repeats : ℕ} (hmargin : 2 ≤ repeats)
    {p q : Geometry.Position 2} (hp : upperExitFamily repeats p)
    (hnear : Blocks.WithinOneFace p q)
    (hq : q ∈ (shapeAssembly (equalFlaggedShape repeats)).support) :
    q = point ((repeats : ℤ) + 1) 1 ∨
      q = point ((repeats : ℤ) + 1) 2 ∨
        q = point ((repeats : ℤ) + 1) 0 := by
  have henv : flaggedEnvelope repeats q := by
    apply equalFlagged_support_subset_flaggedEnvelope repeats
    simpa [equalFlaggedShape] using hq
  rcases hp with rfl | rfl
  all_goals
    rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [flaggedEnvelope, criticalEnvelope, point_zero, point_one,
      point_eq_point] at henv ⊢
    rcases henv with hcritical | hpole | hflag
    · rcases hcritical with hseed | hstem | harm | hfinger
      all_goals norm_num at ⊢ <;> omega
    · norm_num at ⊢ <;> omega
    · norm_num at ⊢ <;> omega

/-- Lower-port counterpart of
`near_upperExitFamily_of_mem_equalFlaggedShape`. -/
theorem near_lowerExitFamily_of_mem_equalFlaggedShape
    {repeats : ℕ} (hmargin : 2 ≤ repeats)
    {p q : Geometry.Position 2} (hp : lowerExitFamily repeats p)
    (hnear : Blocks.WithinOneFace p q)
    (hq : q ∈ (shapeAssembly (equalFlaggedShape repeats)).support) :
    q = point ((repeats : ℤ) + 1) (-1) ∨
      q = point ((repeats : ℤ) + 1) (-2) ∨
        q = point ((repeats : ℤ) + 1) 0 := by
  have henv : flaggedEnvelope repeats q := by
    apply equalFlagged_support_subset_flaggedEnvelope repeats
    simpa [equalFlaggedShape] using hq
  rcases hp with rfl | rfl
  all_goals
    rcases withinOneFace_point_cases hnear with
      rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [flaggedEnvelope, criticalEnvelope, point_zero, point_one,
      point_eq_point] at henv ⊢
    rcases henv with hcritical | hpole | hflag
    · rcases hcritical with hseed | hstem | harm | hfinger
      all_goals norm_num at ⊢ <;> omega
    · norm_num at ⊢ <;> omega
    · norm_num at ⊢ <;> omega

/-- The clean neighborhood of the prospective flagpole macroblock contains
only the keystone, flagpole, and flag in the selected final target. -/
theorem near_flagpoleBlock_of_mem_equalFlaggedShape
    {repeats : ℕ} {q : Geometry.Position 2}
    (hnear : Blocks.WithinOneFace
      (point ((repeats : ℤ) + 2) 0) q)
    (hq : q ∈ (shapeAssembly (equalFlaggedShape repeats)).support) :
    q = point ((repeats : ℤ) + 1) 0 ∨
      q = point ((repeats : ℤ) + 2) 0 ∨
        q = point ((repeats : ℤ) + 3) 0 := by
  have henv : flaggedEnvelope repeats q := by
    apply equalFlagged_support_subset_flaggedEnvelope repeats
    simpa [equalFlaggedShape] using hq
  rcases withinOneFace_point_cases hnear with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [flaggedEnvelope, criticalEnvelope, point_zero, point_one,
      point_eq_point] at henv ⊢
    rcases henv with hcritical | hpole | hflag
    · rcases hcritical with hseed | hstem | harm | hfinger
      all_goals norm_num at ⊢ <;> omega
    · norm_num at ⊢ <;> omega
    · norm_num at ⊢ <;> omega

/-- Any represented clean witness for an occupied upper critical port forces
the complete upper arm backbone in the represented prefix. -/
theorem Shape.topBackbone_of_upperPortWitness
    {shape : Shape} {repeats : ℕ} (hmargin : 2 ≤ repeats)
    (hvalid : shape.Valid)
    (hsub : Configuration.IsSubconfiguration (shapeAssembly shape)
      (shapeAssembly (equalFlaggedShape repeats)))
    {p q : Geometry.Position 2} (hp : upperExitFamily repeats p)
    (hq : q ∈ (shapeAssembly shape).support)
    (hnear : Blocks.WithinOneFace p q) :
    shape.top.HasBackbone repeats := by
  have hqFinal := hsub.support_mono hq
  rcases near_upperExitFamily_of_mem_equalFlaggedShape hmargin hp hnear
      hqFinal with htip | hmid | hkey
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_topFingerTip repeats)
    exact Branch.hasBackbone_of_topFingerTip_at
      (topValue_eq_some_of_roleAt rfl hrole)
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_topFingerMid repeats)
    exact Branch.hasBackbone_of_topFingerMid_at
      (topValue_eq_some_of_roleAt rfl hrole)
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_keystone repeats)
    exact (Tile.Negative.Shape.hasBackbones_of_keystone_at
      hvalid hrole).1

/-- Any represented clean witness for an occupied lower critical port forces
the complete lower arm backbone. -/
theorem Shape.bottomBackbone_of_lowerPortWitness
    {shape : Shape} {repeats : ℕ} (hmargin : 2 ≤ repeats)
    (hvalid : shape.Valid)
    (hsub : Configuration.IsSubconfiguration (shapeAssembly shape)
      (shapeAssembly (equalFlaggedShape repeats)))
    {p q : Geometry.Position 2} (hp : lowerExitFamily repeats p)
    (hq : q ∈ (shapeAssembly shape).support)
    (hnear : Blocks.WithinOneFace p q) :
    shape.bottom.HasBackbone repeats := by
  have hqFinal := hsub.support_mono hq
  rcases near_lowerExitFamily_of_mem_equalFlaggedShape hmargin hp hnear
      hqFinal with htip | hmid | hkey
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_bottomFingerTip repeats)
    exact Branch.hasBackbone_of_bottomFingerTip_at
      (bottomValue_eq_some_of_roleAt rfl hrole)
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_bottomFingerMid repeats)
    exact Branch.hasBackbone_of_bottomFingerMid_at
      (bottomValue_eq_some_of_roleAt rfl hrole)
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_keystone repeats)
    exact (Tile.Negative.Shape.hasBackbones_of_keystone_at
      hvalid hrole).2

/-- A represented clean witness for the occupied flagpole macroblock forces
both arm backbones, whichever of the three tail cells supplies the witness. -/
theorem Shape.backbones_of_flagpoleBlockWitness
    {shape : Shape} {repeats : ℕ} (hvalid : shape.Valid)
    (hsub : Configuration.IsSubconfiguration (shapeAssembly shape)
      (shapeAssembly (equalFlaggedShape repeats)))
    {q : Geometry.Position 2} (hq : q ∈ (shapeAssembly shape).support)
    (hnear : Blocks.WithinOneFace
      (point ((repeats : ℤ) + 2) 0) q) :
    shape.top.HasBackbone repeats ∧ shape.bottom.HasBackbone repeats := by
  have hqFinal := hsub.support_mono hq
  rcases near_flagpoleBlock_of_mem_equalFlaggedShape hnear hqFinal with
    hkey | hpole | hflag
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_keystone repeats)
    exact Tile.Negative.Shape.hasBackbones_of_keystone_at hvalid hrole
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_flagpole repeats)
    exact Tile.Negative.Shape.hasBackbones_of_flagpole_at hvalid hrole
  · subst q
    have hrole := roleAt_eq_of_shapeAssembly_subconfiguration hsub hq
      (equalFlaggedShape_flag repeats)
    exact Tile.Negative.Shape.hasBackbones_of_flag_at hvalid hrole

/-- At a long equal-arm column, every lower port block is non-origin.  The
existing unequal-arm lemma carries an irrelevant gap premise, so the equal
case is recorded separately. -/
theorem lowerExitFamily_ne_origin_equal {repeats : ℕ}
    (hmargin : 2 ≤ repeats) {p : Geometry.Position 2}
    (hp : lowerExitFamily repeats p) :
    p ≠ Geometry.Position.origin := by
  rcases hp with rfl | rfl <;>
    intro heq <;>
    have hx := congrFun heq 0 <;>
    simp [missingLower, Geometry.Position.origin] at hx <;> omega

/-- If both equal arm backbones are present but the represented flagpole cell
is absent, validity leaves exactly the two pre-flagpole tail stages.  This is
the formal predecessor classification behind the first three panels of
Figure 4. -/
theorem Shape.preFlagpole_of_backbones_of_flagpole_vacant
    {shape : Shape} {repeats : ℕ} (hvalid : shape.Valid)
    (hbackbones : shape.top.HasBackbone repeats ∧
      shape.bottom.HasBackbone repeats)
    (hvacant : point ((repeats : ℤ) + 2) 0 ∉
      (shapeAssembly shape).support) :
    shape.PreFlagpole repeats := by
  refine ⟨hbackbones.1, hbackbones.2, ?_⟩
  cases htail : shape.tail with
  | absent => exact Or.inl rfl
  | key actual =>
      simp only [Shape.Valid, htail] at hvalid
      have hactualBackbone : shape.top.HasBackbone actual := by
        rw [hvalid.1]
        simp [Branch.HasBackbone]
      have hactual : actual = repeats :=
        hactualBackbone.unique hbackbones.1
      subst actual
      exact Or.inr rfl
  | pole actual =>
      simp only [Shape.Valid, htail] at hvalid
      have hactualBackbone : shape.top.HasBackbone actual := by
        rw [hvalid.1]
        simp [Branch.HasBackbone]
      have hactual : actual = repeats :=
        hactualBackbone.unique hbackbones.1
      subst actual
      have htailValue : tailValue shape.tail
          (point ((repeats : ℤ) + 2) 0) = some .flagpole := by
        simp [htail, tailValue]
      have hrole := roleAt_eq_some_of_tailValue htailValue
      apply (hvacant ?_).elim
      change (roleAt shape (point ((repeats : ℤ) + 2) 0)).map tile ≠ none
      simp [hrole]
  | flag actual =>
      simp only [Shape.Valid, htail] at hvalid
      have hactualBackbone : shape.top.HasBackbone actual := by
        rw [hvalid.1]
        simp [Branch.HasBackbone]
      have hactual : actual = repeats :=
        hactualBackbone.unique hbackbones.1
      subst actual
      have htailValue : tailValue shape.tail
          (point ((repeats : ℤ) + 2) 0) = some .flagpole := by
        simp [htail, tailValue]
      have hrole := roleAt_eq_some_of_tailValue htailValue
      apply (hvacant ?_).elim
      change (roleAt shape (point ((repeats : ℤ) + 2) 0)).map tile ≠ none
      simp [hrole]

end Negative

end Tile



end

-- source: Tile.Negative.ThreeD.FlatInterface
section

namespace Tile

namespace Negative

namespace ThreeD

open Geometry

/-- The abstract slot type has the dimension-three capacity `10 m²`.  This is
where the five-block transverse cross and the two transverse offsets are
reconciled with the generic `flatArmSlotCapacity`. -/
theorem card_armSlot3 (scale : ℕ+) :
    Fintype.card (ArmSlot3 scale) =
      flatArmSlotCapacity 3 (scale : ℕ) := by
  have hsign : Fintype.card Geometry.AxisSign = 2 := by decide
  change Fintype.card
      (Geometry.AxisSign × Fin 5 × Fin scale × Fin scale) =
    flatArmSlotCapacity 3 (scale : ℕ)
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [hsign, flatArmSlotCapacity_three]
  ring

/-- The five cross blocks are pairwise distinct, so a slot index is recoverable
from the macroblock it names.  This replaces the 2D interval arithmetic
`i ↦ i - 4`, which has no three-dimensional analogue. -/
theorem crossBlock_injective :
    Function.Injective (fun i : Fin 5 => (crossRow i, crossHeight i)) := by
  decide

/-- The slot coordinates are a genuine indexing of oriented owner faces, not
merely a surjective cardinality bound.  The owner sign is read off the face
direction, the cross block is read off the pair of macro coordinates (this is
where `crossBlock_injective` replaces the 2D row arithmetic), and the two
transverse offsets are then read off the physical `y` and `z` coordinates. -/
theorem faceOfArmSlot3_injective (scale : ℕ+) (cut : ℤ) :
    Function.Injective (faceOfArmSlot3 scale cut) := by
  intro first second hface
  have hsign : first.1 = second.1 := by
    have hdirection := congrArg
      (fun face : Geometry.Face 3 => face.direction.sign) hface
    simpa [faceOfArmSlot3] using hdirection
  have hrow : armSlotRow3 first = armSlotRow3 second := by
    have hblock := congrArg
      (fun face : Geometry.Face 3 =>
        (Blocks.blockIndex scale face.cell) 1) hface
    rwa [faceOfArmSlot3_blockRow, faceOfArmSlot3_blockRow] at hblock
  have hheight : armSlotHeight3 first = armSlotHeight3 second := by
    have hblock := congrArg
      (fun face : Geometry.Face 3 =>
        (Blocks.blockIndex scale face.cell) 2) hface
    rwa [faceOfArmSlot3_blockHeight, faceOfArmSlot3_blockHeight] at hblock
  have hcross : first.2.1 = second.2.1 :=
    crossBlock_injective (Prod.ext hrow hheight)
  have hoffsetY : first.2.2.1 = second.2.2.1 := by
    apply Fin.ext
    have hy := congrArg (fun face : Geometry.Face 3 => face.cell 1) hface
    rw [faceOfArmSlot3_cell_y, faceOfArmSlot3_cell_y] at hy
    simp only [armSlotY3] at hy
    rw [hrow] at hy
    omega
  have hoffsetZ : first.2.2.2 = second.2.2.2 := by
    apply Fin.ext
    have hz := congrArg (fun face : Geometry.Face 3 => face.cell 2) hface
    rw [faceOfArmSlot3_cell_z, faceOfArmSlot3_cell_z] at hz
    simp only [armSlotZ3] at hz
    rw [hheight] at hz
    omega
  exact Prod.ext hsign (Prod.ext hcross (Prod.ext hoffsetY hoffsetZ))

/-- The exact three-dimensional carrier has the advertised `10 m²` slots. -/
theorem card_flatArmFaces3 (scale : ℕ+) (cut : ℤ) :
    (flatArmFaces3 scale cut).card = flatArmSlotCapacity 3 (scale : ℕ) := by
  rw [flatArmFaces3, Finset.card_image_of_injective _
    (faceOfArmSlot3_injective scale cut)]
  exact card_armSlot3 scale

/-- Derived macro-row bound: the carrier still lives in the three bottom rows
of the two-dimensional picture. -/
theorem InArmCross.row_bounds {row height : ℤ} (hcross : InArmCross row height) :
    -4 ≤ row ∧ row ≤ -2 := by
  rcases hcross with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    exact ⟨by norm_num, by norm_num⟩

/-- Crossing a flat-arm carrier face cannot change the macroblock row. -/
theorem flatArmFace3_neighbor_blockRow_eq (scale : ℕ+) (cut : ℤ)
    {face : Geometry.Face 3} (hface : face ∈ flatArmFaces3 scale cut) :
    Blocks.blockIndex scale face.neighbor 1 =
      Blocks.blockIndex scale face.cell 1 := by
  have haxis := (mem_flatArmFaces3_iff_coordinates scale cut face).mp hface |>.1
  have hcoordinate : face.neighbor 1 = face.cell 1 := by
    simp [Geometry.Face.neighbor, Geometry.Position.translate,
      Geometry.Direction.step, haxis]
  change Int.ediv (face.neighbor 1) (Blocks.scaleInt scale) =
    Int.ediv (face.cell 1) (Blocks.scaleInt scale)
  rw [hcoordinate]

/-- Two slots based at the same physical cell necessarily have the same owner
orientation.  The two orientations live on opposite sides of the cut, so this
is a statement about the `x` coordinate only and is unchanged from the planar
argument. -/
theorem armSlot3_sign_eq_of_cell_eq (scale : ℕ+) (cut : ℤ)
    {first second : ArmSlot3 scale}
    (hcell : (faceOfArmSlot3 scale cut first).cell =
      (faceOfArmSlot3 scale cut second).cell) :
    first.1 = second.1 := by
  have hx := congrFun hcell 0
  cases hfirst : first.1
  all_goals cases hsecond : second.1
  all_goals simp [faceOfArmSlot3, armSlotX, hfirst, hsecond] at hx ⊢
  all_goals omega

theorem faceOfArmSlot3_armSlotOfFace3 (scale : ℕ+) (cut : ℤ)
    {face : Geometry.Face 3} (hface : face ∈ flatArmFaces3 scale cut) :
    faceOfArmSlot3 scale cut (armSlotOfFace3 scale cut face) = face := by
  simp only [armSlotOfFace3, dif_pos hface]
  exact Classical.choose_spec
    ((mem_flatArmFaces3_iff scale cut face).mp hface)

theorem normalizedArmSlot3_injective_on (scale : ℕ+) (cut : ℤ)
    {first second : Geometry.Face 3}
    (hfirst : first ∈ flatArmFaces3 scale cut)
    (hsecond : second ∈ flatArmFaces3 scale cut)
    (heq : normalizedArmSlot3 scale cut first =
      normalizedArmSlot3 scale cut second) :
    first = second := by
  have hslot : armSlotOfFace3 scale cut first =
      armSlotOfFace3 scale cut second :=
    (Fintype.equivFin (ArmSlot3 scale)).injective heq
  calc
    first = faceOfArmSlot3 scale cut (armSlotOfFace3 scale cut first) :=
      (faceOfArmSlot3_armSlotOfFace3 scale cut hfirst).symm
    _ = faceOfArmSlot3 scale cut (armSlotOfFace3 scale cut second) :=
      congrArg (faceOfArmSlot3 scale cut) hslot
    _ = second := faceOfArmSlot3_armSlotOfFace3 scale cut hsecond

/-- On carrier events, the normalized slot and glue recover the complete
oriented event. -/
theorem flatEventCode3_injective_on
    {Label : Type*} (scale : ℕ+) (cut : ℤ)
    {first second : Movies.Event 3 Label}
    (hfirst : first.face ∈ flatArmFaces3 scale cut)
    (hsecond : second.face ∈ flatArmFaces3 scale cut)
    (heq : flatEventCode3 scale cut first = flatEventCode3 scale cut second) :
    first = second := by
  have hface := normalizedArmSlot3_injective_on scale cut hfirst hsecond
    (congrArg Prod.fst heq)
  apply Movies.Event.ext
  · simpa [Movies.Event.face] using congrArg Geometry.Face.cell hface
  · simpa [Movies.Event.face] using congrArg Geometry.Face.direction hface
  · exact congrArg Prod.snd heq

/-- A physical placement can meet one flat cut plane in at most one owner
face.  Consequently every nonempty bonded batch confined to the carrier is a
singleton, which removes the batch-delimiter factor from the movie count.  The
argument uses only that carrier faces are orthogonal to the arm and that the
owner sign is determined by the cell, so it is insensitive to the extra
transverse coordinate. -/
theorem bondBatch3_events_singleton_of_flat
    {Label : Type*} [DecidableEq Label]
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (final : ATAM.RawAssembly 3 (ATAM.GluePort Label))
    (window : Geometry.Window 3)
    {S : ATAM.System 3 Label} {placement : S.Placement}
    {batch : Movies.Batch 3 Label}
    (hbatch : Movies.bondBatchOf glue final window placement = some batch)
    (hflat : ∀ event ∈ batch.events,
      event.face ∈ flatArmFaces3 scale cut) :
    ∃ event, batch.events = [event] := by
  have hnonempty := Movies.bondBatch_events_nonempty glue final window hbatch
  cases hevents : batch.events with
  | nil => exact (hnonempty hevents).elim
  | cons first rest =>
      have hrest : rest = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro second hsecond
        have hfirstMem : first ∈ batch.events := by simp [hevents]
        have hsecondMem : second ∈ batch.events := by simp [hevents, hsecond]
        have hfirstGenerated := Movies.event_of_bondBatchOf_eq_some glue
          final window hbatch hfirstMem
        have hsecondGenerated := Movies.event_of_bondBatchOf_eq_some glue
          final window hbatch hsecondMem
        rcases (mem_flatArmFaces3_iff scale cut first.face).mp
            (hflat first hfirstMem) with ⟨firstSlot, hfirstSlot⟩
        rcases (mem_flatArmFaces3_iff scale cut second.face).mp
            (hflat second hsecondMem) with ⟨secondSlot, hsecondSlot⟩
        have hcell : (faceOfArmSlot3 scale cut firstSlot).cell =
            (faceOfArmSlot3 scale cut secondSlot).cell := by
          calc
            (faceOfArmSlot3 scale cut firstSlot).cell = first.face.cell :=
              congrArg Geometry.Face.cell hfirstSlot
            _ = first.source := rfl
            _ = placement.position := Movies.mem_eventsOf_source window
              placement.position placement.tile hfirstGenerated.1
            _ = second.source := (Movies.mem_eventsOf_source window
              placement.position placement.tile hsecondGenerated.1).symm
            _ = second.face.cell := rfl
            _ = (faceOfArmSlot3 scale cut secondSlot).cell :=
              (congrArg Geometry.Face.cell hsecondSlot).symm
        have hsign : firstSlot.1 = secondSlot.1 :=
          armSlot3_sign_eq_of_cell_eq scale cut hcell
        have hdirection : first.direction = second.direction := by
          calc
            first.direction =
                (faceOfArmSlot3 scale cut firstSlot).direction := by
              simpa [Movies.Event.face] using
                (congrArg Geometry.Face.direction hfirstSlot).symm
            _ = ⟨0, firstSlot.1⟩ := rfl
            _ = ⟨0, secondSlot.1⟩ := congrArg (fun sign =>
              (⟨0, sign⟩ : Geometry.Direction 3)) hsign
            _ = (faceOfArmSlot3 scale cut secondSlot).direction := rfl
            _ = second.direction := by
              simpa [Movies.Event.face] using
                congrArg Geometry.Face.direction hsecondSlot
        have heq : first = second :=
          Movies.eventsOf_direction_injective window placement.position
            placement.tile hfirstGenerated.1 hsecondGenerated.1 hdirection
        subst second
        have hnodup := Movies.bondBatch_events_nodup glue final window hbatch
        rw [hevents] at hnodup
        exact (List.nodup_cons.mp hnodup).1 hsecond
      exact ⟨first, by simp [hrest]⟩

/-- Moving the macroblock cut by `delta` translates every carrier face by the
corresponding scale-aligned physical vector along the arm. -/
theorem faceOfArmSlot3_add_cut (scale : ℕ+) (cut delta : ℤ)
    (slot : ArmSlot3 scale) :
    faceOfArmSlot3 scale (cut + delta) slot =
      (faceOfArmSlot3 scale cut slot).translate
        (Blocks.scaleVector scale ![delta, 0, 0]) := by
  rcases slot with ⟨sign, cross, offsetY, offsetZ⟩
  apply Geometry.Face.ext
  · ext i
    fin_cases i
    · cases sign <;>
        simp [faceOfArmSlot3, armSlotX, Blocks.scaleVector,
          Geometry.Position.translate]
      all_goals ring
    · simp [faceOfArmSlot3, Blocks.scaleVector, armSlotY3,
        Geometry.Position.translate]
    · simp [faceOfArmSlot3, Blocks.scaleVector, armSlotZ3,
        Geometry.Position.translate]
  · rfl

/-- Pointwise carrier covariance, in the direction used to normalize two
sampled cuts into one coordinate frame. -/
theorem mem_flatArmFaces3_add_cut_iff (scale : ℕ+) (cut delta : ℤ)
    (face : Geometry.Face 3) :
    face.translate (Blocks.scaleVector scale ![delta, 0, 0]) ∈
        flatArmFaces3 scale (cut + delta) ↔
      face ∈ flatArmFaces3 scale cut := by
  constructor
  · intro htranslated
    rcases (mem_flatArmFaces3_iff scale (cut + delta) _).mp htranslated with
      ⟨slot, hslot⟩
    have heq : faceOfArmSlot3 scale cut slot = face := by
      apply Geometry.Face.translate_injective
        (v := Blocks.scaleVector scale ![delta, 0, 0])
      rw [← faceOfArmSlot3_add_cut]
      exact hslot
    exact (mem_flatArmFaces3_iff scale cut face).mpr ⟨slot, heq⟩
  · intro hface
    rcases (mem_flatArmFaces3_iff scale cut face).mp hface with ⟨slot, rfl⟩
    exact (mem_flatArmFaces3_iff scale (cut + delta) _).mpr
      ⟨slot, faceOfArmSlot3_add_cut scale cut delta slot⟩

/-- Slot normalization commutes with a scale-aligned shift of the cut. -/
theorem normalizedArmSlot3_add_cut (scale : ℕ+) (cut delta : ℤ)
    {face : Geometry.Face 3} (hface : face ∈ flatArmFaces3 scale cut) :
    normalizedArmSlot3 scale (cut + delta)
        (face.translate (Blocks.scaleVector scale ![delta, 0, 0])) =
      normalizedArmSlot3 scale cut face := by
  unfold normalizedArmSlot3
  apply congrArg (Fintype.equivFin (ArmSlot3 scale))
  apply faceOfArmSlot3_injective scale (cut + delta)
  rw [faceOfArmSlot3_armSlotOfFace3 scale (cut + delta)
      ((mem_flatArmFaces3_add_cut_iff scale cut delta face).mpr hface),
    faceOfArmSlot3_add_cut,
    faceOfArmSlot3_armSlotOfFace3 scale cut hface]

/-- Event normalization is covariant with the same scale-aligned shift. -/
theorem flatEventCode3_add_cut {Label : Type*}
    (scale : ℕ+) (cut delta : ℤ) {event : Movies.Event 3 Label}
    (hface : event.face ∈ flatArmFaces3 scale cut) :
    flatEventCode3 scale (cut + delta)
        (event.translate (Blocks.scaleVector scale ![delta, 0, 0])) =
      flatEventCode3 scale cut event := by
  apply Prod.ext
  · exact normalizedArmSlot3_add_cut scale cut delta hface
  · rfl

end ThreeD

end Negative

end Tile



end

-- source: Tile.Negative.DoubleWindow
section

namespace Tile

namespace Negative

open Witness.T18

namespace Figure4PrefixGeometry

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 2 PortState} {shape : Shape}

end Figure4PrefixGeometry

/-- Two windows have the same bond movie if all of their positive boundary
bonds lie in one carrier and their endpoint colors agree on every carrier
face.  Geometry outside the carrier is therefore observationally irrelevant;
this is the formal replacement for erasing empty dummy boxes in a diagram. -/
theorem bondMovieOf_eq_of_boundaryBondsConfined_of_agreeOn
    {d : ℕ} {Label : Type*} [DecidableEq Label]
    (glue : ATAM.GluePhysics Label)
    (final : ATAM.RawAssembly d (ATAM.GluePort Label))
    (first second : Geometry.Window d) (carrier : Set (Geometry.Face d))
    {S : ATAM.System d Label} (placements : List S.Placement)
    (hfirst : BoundaryBondsConfined glue.interactionLaw final first carrier)
    (hsecond : BoundaryBondsConfined glue.interactionLaw final second carrier)
    (hagrees : ∀ face, face ∈ carrier →
      first face.cell = second face.cell ∧
        first face.neighbor = second face.neighbor) :
    Movies.bondMovieOf glue final first placements =
      Movies.bondMovieOf glue final second placements := by
  apply Movies.bondMovieOf_congr_of_positiveBoundary
  intro face hpositive
  constructor
  · intro hboundary
    have hcarrier := hfirst face hboundary hpositive
    rcases hagrees face hcarrier with ⟨hcell, hneighbor⟩
    change first face.cell ≠ first face.neighbor at hboundary
    change second face.cell ≠ second face.neighbor
    simpa only [hcell, hneighbor] using hboundary
  · intro hboundary
    have hcarrier := hsecond face hboundary hpositive
    rcases hagrees face hcarrier with ⟨hcell, hneighbor⟩
    change second face.cell ≠ second face.neighbor at hboundary
    change first face.cell ≠ first face.neighbor
    simpa only [hcell, hneighbor] using hboundary

namespace Figure4PrefixGeometry

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 2 PortState} {shape : Shape}

end Figure4PrefixGeometry

namespace UniformDoubleWindow

end UniformDoubleWindow

end Negative

end Tile



end

-- source: Tile.Negative.FiniteAlphabet
section

namespace Tile

namespace Negative

open ATAM

/-- `repeated_code` without `[Fintype Code]`: any `alphabet.card + 1` samples
that all land in `alphabet` contain two with equal codes. -/
theorem repeated_code_finset {Code : Type*}
    (alphabet : Finset Code)
    (signature : Fin (alphabet.card + 1) → Code)
    (hmaps : ∀ index, signature index ∈ alphabet) :
    ∃ first second,
      first ≠ second ∧ signature first = signature second := by
  have hcard : alphabet.card <
      (Finset.univ : Finset (Fin (alphabet.card + 1))).card := by simp
  obtain ⟨first, -, second, -, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (fun index _ => hmaps index)
  exact ⟨first, second, hne, heq⟩

/-- `repeated_every_third` without `[Fintype Code]`.  The conclusion is exactly
that of the `Fintype` version, with the index type
`Fin (Fintype.card Code + 1)` replaced by `Fin (alphabet.card + 1)`: the
repeated pair is oriented, its cuts are separated by at least three
macroblocks, and the displacement stays in the sampled residue class. -/
theorem repeated_every_third_finset {Code : Type*}
    (alphabet : Finset Code)
    (signature : Fin (alphabet.card + 1) → Code)
    (hmaps : ∀ index, signature index ∈ alphabet) (base : ℤ) :
    ∃ first second : Fin (alphabet.card + 1),
      first < second ∧ signature first = signature second ∧
        3 ≤ (base + 3 * (second : ℕ)) - (base + 3 * (first : ℕ)) ∧
          (base + 3 * (second : ℕ)) - (base + 3 * (first : ℕ)) =
            3 * ((second : ℕ) - (first : ℕ)) := by
  rcases repeated_code_finset alphabet signature hmaps with
    ⟨first, second, hne, heq⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨first, second, hlt, heq, ?_, ?_⟩ <;> omega
  · refine ⟨second, first, hgt, heq.symm, ?_, ?_⟩ <;> omega

section Palette

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem mem_systemGlues {S : System d Label}
    {tile : TileType d (GluePort Label)} (htile : tile ∈ S.tileSet)
    {direction : Geometry.Direction d} {label : Label}
    (hport : tile direction = some label) :
    label ∈ systemGlues S := by
  refine Finset.mem_biUnion.mpr ⟨tile, htile, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨direction, Finset.mem_univ _, ?_⟩
  simp [hport]

/-- An eventually bonded event reads its glue off a tile actually placed in
`final`; if `final` uses only the inventory, that glue is a system glue. -/
theorem label_mem_systemGlues_of_eventuallyBonded
    {S : System d Label} (glue : GluePhysics Label)
    {final : RawAssembly d (GluePort Label)}
    (huses : UsesOnly S.tileSet final)
    {event : Movies.Event d Label}
    (hbonded : Movies.EventuallyBonded glue final event) :
    event.label ∈ systemGlues S := by
  obtain ⟨-, hmatch⟩ :=
    (Movies.eventuallyBonded_iff glue final event).mp hbonded
  cases hsource : final event.source with
  | none => rw [hsource] at hmatch; exact hmatch.elim
  | some tile =>
      rw [hsource] at hmatch
      exact mem_systemGlues (huses _ _ hsource) hmatch

/-- **The bridge lemma.**  Every glue label occurring anywhere in the bond
movie of a placement list against a final assembly that uses only `S.tileSet`
lies in the finite palette `systemGlues S`.

No run is needed: the `EventuallyBonded` filter already ties each surviving
event to a tile present in `final`, and `UsesOnly` puts that tile in the
inventory.  At a call site with `final : S.State` the hypothesis is discharged
by `final.2.1`. -/
theorem label_mem_systemGlues_of_mem_eventsOfMovie
    {S : System d Label} (glue : GluePhysics Label)
    {final : RawAssembly d (GluePort Label)}
    (huses : UsesOnly S.tileSet final)
    (window : Geometry.Window d) (placements : List S.Placement)
    {event : Movies.Event d Label}
    (hevent : event ∈
      Movies.eventsOfMovie (Movies.bondMovieOf glue final window placements)) :
    event.label ∈ systemGlues S := by
  rcases List.mem_flatMap.mp hevent with ⟨batch, hbatch, heventBatch⟩
  rcases (Movies.mem_bondMovieOf_iff glue final window placements batch).mp
    hbatch with ⟨placement, -, hbatchEq⟩
  exact label_mem_systemGlues_of_eventuallyBonded glue huses
    (Movies.event_of_bondBatchOf_eq_some glue final window hbatchEq
      heventBatch).2

end Palette

section Alphabet

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
theorem mem_flatCodeFinset {slots : ℕ} {palette : Finset Label}
    {code : PaddedFlatMovieCode slots Label} :
    code ∈ flatCodeFinset slots palette ↔
      ∀ index slot label, code index = some (slot, label) →
        label ∈ palette := by
  simp only [flatCodeFinset, Fintype.mem_piFinset, Finset.mem_insertNone,
    Option.mem_def, Finset.mem_product, Finset.mem_univ, true_and]
  exact ⟨fun h index slot label hcode => h index (slot, label) hcode,
    fun h index entry hentry => h index entry.1 entry.2 hentry⟩

end Alphabet

end Negative

end Tile



end

-- source: Tile.Negative.ThreeD.FlatMovie
section

namespace Tile

namespace Negative

namespace ThreeD

variable {Label : Type*} [DecidableEq Label]

namespace MovieConfined3

omit [DecidableEq Label] in
/-- Confinement stated for the flattened chronological event list, which is
the form the signature layer consumes. -/
theorem event_of_mem_eventsOfMovie {scale : ℕ+} {cut : ℤ}
    {movie : List (Movies.Batch 3 Label)}
    (hconfined : MovieConfined3 scale cut movie)
    {event : Movies.Event 3 Label}
    (hevent : event ∈ Movies.eventsOfMovie movie) :
    event.face ∈ flatArmFaces3 scale cut := by
  rcases List.mem_flatMap.mp hevent with ⟨batch, hbatch, heventBatch⟩
  exact hconfined batch hbatch event heventBatch

end MovieConfined3

/-- A confined genuine bond movie has at most one event per carrier slot, so
its chronological event list has length at most `10 m²`.  Duplicate-freedom
comes from the run (one oriented owner face is created at most once), and
confinement puts every face in a carrier of exactly `Fintype.card (ArmSlot3 m)`
elements.  This is the bound that makes the padded signature finite in three
dimensions; the planar `6 m` bound is *not* available and is never used. -/
theorem eventsOfMovie_length_le_card_armSlot3
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (window : Geometry.Window 3) {S : ATAM.System 3 Label}
    {start final : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements final)
    (hconfined : MovieConfined3 scale cut
      (Movies.bondMovieOf glue final.1 window placements)) :
    (Movies.eventsOfMovie
      (Movies.bondMovieOf glue final.1 window placements)).length ≤
        Fintype.card (ArmSlot3 scale) := by
  let movie := Movies.bondMovieOf glue final.1 window placements
  have hnodup : (Movies.facesOfMovie movie).Nodup :=
    Movies.facesOfMovie_bondMovieOf_nodup glue window run
  have hsubset : (Movies.facesOfMovie movie).toFinset ⊆
      flatArmFaces3 scale cut := by
    intro face hface
    have hfaceList : face ∈ Movies.facesOfMovie movie :=
      List.mem_toFinset.mp hface
    rw [Movies.facesOfMovie_eq_map_face] at hfaceList
    rcases List.mem_map.mp hfaceList with ⟨event, hevent, rfl⟩
    exact hconfined.event_of_mem_eventsOfMovie hevent
  calc
    (Movies.eventsOfMovie movie).length =
        (Movies.facesOfMovie movie).length := by
      rw [Movies.facesOfMovie_eq_map_face]
      simp
    _ = (Movies.facesOfMovie movie).toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (flatArmFaces3 scale cut).card := Finset.card_le_card hsubset
    _ = Fintype.card (ArmSlot3 scale) := by
      rw [card_flatArmFaces3, card_armSlot3]

/-- Under flat confinement, every surviving genuine bonded batch is the
canonical singleton batch of its unique event. -/
theorem bondMovie3_batch_eq_ofEvent_of_confined
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (final : ATAM.RawAssembly 3 (ATAM.GluePort Label))
    (window : Geometry.Window 3) {S : ATAM.System 3 Label}
    (placements : List S.Placement)
    (hconfined : MovieConfined3 scale cut
      (Movies.bondMovieOf glue final window placements))
    {batch : Movies.Batch 3 Label}
    (hbatch : batch ∈ Movies.bondMovieOf glue final window placements) :
    ∃ event, batch = Movies.Batch.ofEvent event := by
  rcases (Movies.mem_bondMovieOf_iff glue final window placements batch).mp
      hbatch with ⟨placement, hplacement, hplacementBatch⟩
  have hflat : ∀ event ∈ batch.events,
      event.face ∈ flatArmFaces3 scale cut := by
    intro event hevent
    exact hconfined batch hbatch event hevent
  rcases bondBatch3_events_singleton_of_flat scale cut glue final window
      hplacementBatch hflat with ⟨event, hevents⟩
  have hevent : event ∈ batch.events := by simp [hevents]
  refine ⟨event, ?_⟩
  apply Movies.Batch.ext
  · exact Movies.bondBatch_position_eq_event_source glue final window
      hplacementBatch hevent
  · exact hevents

/-- Reconstruct a confined genuine bond movie from its chronological flat
event list.  Together with the length bound this says the movie is faithfully
described by a list of at most `10 m²` single events. -/
theorem bondMovie3_eq_map_ofEvent_of_confined
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (final : ATAM.RawAssembly 3 (ATAM.GluePort Label))
    (window : Geometry.Window 3) {S : ATAM.System 3 Label}
    (placements : List S.Placement)
    (hconfined : MovieConfined3 scale cut
      (Movies.bondMovieOf glue final window placements)) :
    Movies.bondMovieOf glue final window placements =
      (Movies.eventsOfMovie
        (Movies.bondMovieOf glue final window placements)).map
          Movies.Batch.ofEvent := by
  apply Movies.movie_eq_map_ofEvent
  intro batch hbatch
  exact bondMovie3_batch_eq_ofEvent_of_confined scale cut glue final window
    placements hconfined hbatch

omit [DecidableEq Label] in
/-- Pointwise code equality recovers equal event lists when both lists lie in
the same carrier.  The code forgets the cut, so this is where carrier
membership is spent: `flatEventCode3_injective_on` turns a normalized slot back
into a physical oriented face. -/
theorem eventList_eq_of_flatEventCode3_eq
    (scale : ℕ+) (cut : ℤ)
    {first second : List (Movies.Event 3 Label)}
    (hfirst : ∀ event ∈ first,
      event.face ∈ flatArmFaces3 scale cut)
    (hsecond : ∀ event ∈ second,
      event.face ∈ flatArmFaces3 scale cut)
    (heq : first.map (flatEventCode3 scale cut) =
      second.map (flatEventCode3 scale cut)) :
    first = second := by
  induction first generalizing second with
  | nil =>
      cases second with
      | nil => rfl
      | cons event rest => simp at heq
  | cons firstEvent firstRest ih =>
      cases second with
      | nil => simp at heq
      | cons secondEvent secondRest =>
          simp only [List.map_cons, List.cons.injEq] at heq
          have hevent : firstEvent = secondEvent :=
            flatEventCode3_injective_on scale cut
              (hfirst firstEvent (by simp))
              (hsecond secondEvent (by simp)) heq.1
          subst secondEvent
          congr
          apply ih
          · intro event heventRest
            exact hfirst event (by simp [heventRest])
          · intro event heventRest
            exact hsecond event (by simp [heventRest])
          · exact heq.2

omit [DecidableEq Label] in
/-- Translating an event at the later cut back by the scale-aligned shift puts
its face in the earlier carrier.  The shift is purely along the arm axis, so
the transverse cross — and hence legality of the macro-height `z ∈ {-1,0,1}` —
is preserved. -/
theorem translated_event3_mem_flatArmFaces3
    (scale : ℕ+) (cut delta : ℤ)
    {event : Movies.Event 3 Label}
    (hface : event.face ∈ flatArmFaces3 scale (cut + delta)) :
    (event.translate
      (-Blocks.scaleVector scale ![delta, 0, 0])).face ∈
        flatArmFaces3 scale cut := by
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  apply (mem_flatArmFaces3_add_cut_iff scale cut delta
    (event.translate (-shift)).face).mp
  simpa [shift] using hface

omit [DecidableEq Label] in
/-- The normalized event code of a later-cut event is the code of that event
translated back into the earlier coordinate frame. -/
theorem flatEventCode3_eq_translated_back
    (scale : ℕ+) (cut delta : ℤ)
    {event : Movies.Event 3 Label}
    (hface : event.face ∈ flatArmFaces3 scale (cut + delta)) :
    flatEventCode3 scale (cut + delta) event =
      flatEventCode3 scale cut
        (event.translate
          (-Blocks.scaleVector scale ![delta, 0, 0])) := by
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  have hback : (event.translate (-shift)).face ∈
      flatArmFaces3 scale cut := by
    simpa [shift] using
      translated_event3_mem_flatArmFaces3 scale cut delta hface
  simpa [shift] using
    flatEventCode3_add_cut scale cut delta (event := event.translate (-shift))
      hback

/-- Equality of finite flat signatures is not merely a collision in an
overapproximation: for genuine confined runs it yields the exact translated
bond-movie equality consumed by the finite splicing theorem.  The proof spends
the length bound (padding is injective only up to capacity `10 m²`), the
carrier membership on both sides, and the singleton-batch reconstruction; the
translation is along the arm axis only, so the two sampled cuts are compared in
a genuinely common frame. -/
theorem flatMovieSignature3_eq_implies_translated_bondMovie_eq
    (scale : ℕ+) (cut delta : ℤ) (glue : ATAM.GluePhysics Label)
    {S : ATAM.System 3 Label}
    {leftStart leftFinal rightStart rightFinal : S.State}
    {leftPlacements rightPlacements : List S.Placement}
    (leftRun : S.PlacementRun leftStart leftPlacements leftFinal)
    (rightRun : S.PlacementRun rightStart rightPlacements rightFinal)
    (leftWindow rightWindow : Geometry.Window 3)
    (hleft : MovieConfined3 scale cut
      (Movies.bondMovieOf glue leftFinal.1 leftWindow leftPlacements))
    (hright : MovieConfined3 scale (cut + delta)
      (Movies.bondMovieOf glue rightFinal.1 rightWindow rightPlacements))
    (hsignature : flatMovieSignature3 scale cut
        (Movies.bondMovieOf glue leftFinal.1 leftWindow leftPlacements) =
      flatMovieSignature3 scale (cut + delta)
        (Movies.bondMovieOf glue rightFinal.1 rightWindow rightPlacements)) :
    Movies.bondMovieOf glue leftFinal.1 leftWindow leftPlacements =
      Movies.translate (-Blocks.scaleVector scale ![delta, 0, 0])
        (Movies.bondMovieOf glue rightFinal.1 rightWindow rightPlacements) := by
  let leftMovie :=
    Movies.bondMovieOf glue leftFinal.1 leftWindow leftPlacements
  let rightMovie :=
    Movies.bondMovieOf glue rightFinal.1 rightWindow rightPlacements
  let leftEvents := Movies.eventsOfMovie leftMovie
  let rightEvents := Movies.eventsOfMovie rightMovie
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  have hleftLength :
      (leftEvents.map (flatEventCode3 scale cut)).length ≤
        Fintype.card (ArmSlot3 scale) := by
    simpa [leftEvents, leftMovie] using
      eventsOfMovie_length_le_card_armSlot3 scale cut glue leftWindow
        leftRun hleft
  have hrightLength :
      (rightEvents.map (flatEventCode3 scale (cut + delta))).length ≤
        Fintype.card (ArmSlot3 scale) := by
    simpa [rightEvents, rightMovie] using
      eventsOfMovie_length_le_card_armSlot3 scale (cut + delta) glue
        rightWindow rightRun hright
  have hentries :
      leftEvents.map (flatEventCode3 scale cut) =
        rightEvents.map (flatEventCode3 scale (cut + delta)) := by
    apply padMovieEntries_injective_of_length_le hleftLength hrightLength
    simpa [flatMovieSignature3, leftEvents, rightEvents,
      leftMovie, rightMovie] using hsignature
  have hleftCarrier : ∀ event ∈ leftEvents,
      event.face ∈ flatArmFaces3 scale cut := by
    intro event hevent
    exact hleft.event_of_mem_eventsOfMovie hevent
  have hrightCarrier : ∀ event ∈ rightEvents,
      event.face ∈ flatArmFaces3 scale (cut + delta) := by
    intro event hevent
    exact hright.event_of_mem_eventsOfMovie hevent
  have hbackCarrier :
      ∀ event ∈ rightEvents.map (Movies.Event.translate (-shift)),
        event.face ∈ flatArmFaces3 scale cut := by
    intro event hevent
    rcases List.mem_map.mp hevent with ⟨source, hsource, rfl⟩
    simpa [shift] using translated_event3_mem_flatArmFaces3 scale cut delta
      (hrightCarrier source hsource)
  have hrightCodes :
      rightEvents.map (flatEventCode3 scale (cut + delta)) =
        (rightEvents.map (Movies.Event.translate (-shift))).map
          (flatEventCode3 scale cut) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro event hevent
    simpa [Function.comp_apply, shift] using
      flatEventCode3_eq_translated_back scale cut delta
        (hrightCarrier event hevent)
  have hevents : leftEvents =
      rightEvents.map (Movies.Event.translate (-shift)) := by
    apply eventList_eq_of_flatEventCode3_eq scale cut
      hleftCarrier hbackCarrier
    exact hentries.trans hrightCodes
  have hleftMovie : leftMovie = leftEvents.map Movies.Batch.ofEvent := by
    simpa [leftMovie, leftEvents] using
      bondMovie3_eq_map_ofEvent_of_confined scale cut glue leftFinal.1
        leftWindow leftPlacements hleft
  have hrightMovie : rightMovie = rightEvents.map Movies.Batch.ofEvent := by
    simpa [rightMovie, rightEvents] using
      bondMovie3_eq_map_ofEvent_of_confined scale (cut + delta) glue
        rightFinal.1 rightWindow rightPlacements hright
  change leftMovie = Movies.translate (-shift) rightMovie
  rw [hleftMovie, hrightMovie]
  unfold Movies.translate
  calc
    leftEvents.map Movies.Batch.ofEvent =
        (rightEvents.map (Movies.Event.translate (-shift))).map
          Movies.Batch.ofEvent :=
      congrArg (List.map Movies.Batch.ofEvent) hevents
    _ = (rightEvents.map Movies.Batch.ofEvent).map
        (Movies.Batch.translate (-shift)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro event _hevent
      simp [Function.comp_apply]

end ThreeD

end Negative

end Tile



end

-- source: Tile.Negative.ThreeD.FiniteAlphabet
section

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

section Alphabet

variable {Label : Type*} [DecidableEq Label]

/-- The signature of a genuine three-dimensional bond movie against a final
assembly that uses only the system's inventory lands in the palette alphabet.

This is the `hmaps` hypothesis of `repeated_every_third_finset`, discharged
rather than assumed.  The proof is the dimension-generic bridge lemma applied
to each recorded event: a padded code entry comes from an event of the movie,
and that event's label is read off a placed tile. -/
theorem flatMovieSignature3_mem_flatCodeFinset
    (scale : ℕ+) (cut : ℤ) {S : System 3 Label} (glue : GluePhysics Label)
    {final : RawAssembly 3 (GluePort Label)}
    (huses : UsesOnly S.tileSet final)
    (window : Geometry.Window 3) (placements : List S.Placement) :
    flatMovieSignature3 scale cut
        (Movies.bondMovieOf glue final window placements) ∈
      flatCodeFinset (Fintype.card (ArmSlot3 scale)) (systemGlues S) := by
  refine mem_flatCodeFinset.mpr ?_
  intro index slot label hcode
  have hmem := List.mem_of_getElem? hcode
  rcases List.mem_map.mp hmem with ⟨event, hevent, hcodeEq⟩
  have hlabel : event.label = label := congrArg Prod.snd hcodeEq
  rw [← hlabel]
  exact label_mem_systemGlues_of_mem_eventsOfMovie glue huses window placements
    hevent

/-- The three-dimensional selection step, with no finiteness assumption on
`Label`: among `signatureBoundOf3 scale S + 1` cuts sampled every third
macroblock, two carry the same flat bond-movie signature, and their
displacement is at least three macroblocks and stays in the sampled residue
class.

The `UsesOnly` hypothesis is free at any legal state (`final.2.1`), so this
needs nothing the finite-label version did not need. -/
theorem exists_repeated_flatMovieSignature3
    (scale : ℕ+) (base : ℤ) {S : System 3 Label} (glue : GluePhysics Label)
    {final : RawAssembly 3 (GluePort Label)}
    (huses : UsesOnly S.tileSet final)
    (placements : List S.Placement)
    (windows : Fin (signatureBoundOf3 scale S + 1) → Geometry.Window 3) :
    ∃ first second : Fin (signatureBoundOf3 scale S + 1),
      first < second ∧
        3 ≤ sampledCut base second - sampledCut base first ∧
          sampledCut base second - sampledCut base first =
            3 * ((second : ℕ) - (first : ℕ)) ∧
            flatMovieSignature3 scale (sampledCut base first)
                (Movies.bondMovieOf glue final (windows first) placements) =
              flatMovieSignature3 scale (sampledCut base second)
                (Movies.bondMovieOf glue final (windows second)
                  placements) := by
  obtain ⟨first, second, hlt, hequal, hgap, hdelta⟩ :=
    repeated_every_third_finset
      (flatCodeFinset (Fintype.card (ArmSlot3 scale)) (systemGlues S))
      (fun index => flatMovieSignature3 scale (sampledCut base index)
        (Movies.bondMovieOf glue final (windows index) placements))
      (fun index => flatMovieSignature3_mem_flatCodeFinset scale _ glue huses
        (windows index) placements)
      base
  exact ⟨first, second, hlt, by simpa [sampledCut] using hgap,
    by simpa [sampledCut] using hdelta, hequal⟩

end Alphabet

end ThreeD

end Negative

end Tile



end

-- source: Tile.Negative.ThreeD.DoubleWindowBase
section

namespace Tile

namespace Negative

namespace ThreeD

open Witness.T18

/-- A finite three-dimensional configuration admits an arbitrarily far-east
scale-aligned cutting plane with one-cell neighbour margin.

This proves, rather than draws, the convention that a fixed finite seed can be
placed strictly west of every sampled window.  The proof only inspects the
`x` axis of the macroblock address, so the extra dimension costs nothing. -/
theorem exists_supportWestWithNeighborMargin3_ge
    {simulatorTile : Type*}
    {simulator : Configuration (Geometry.Position 3) simulatorTile}
    (hsupport : simulator.support.Finite) (scale : ℕ+) (minimum : ℤ) :
    ∃ base : ℤ, minimum ≤ base ∧
      SupportWestWithNeighborMargin3 simulator.support
        (Blocks.scaleInt scale * base) := by
  rcases Blocks.exists_blockIndex_axis_upperBound hsupport scale (0 : Fin 3)
      with ⟨bound, hbound⟩
  let base := max minimum (bound + 2)
  refine ⟨base, le_max_left _ _, ?_⟩
  intro cell hcell
  have hindex := hbound cell hcell
  have hcoordinate :=
    (Blocks.coordinate_bounds_of_blockIndex_eq scale cell (0 : Fin 3)
      (Blocks.blockIndex scale cell 0) rfl).2
  have hbase : bound + 1 < base := by
    have := le_max_right minimum (bound + 2)
    omega
  have hblock : Blocks.blockIndex scale cell 0 + 1 < base := by omega
  have hscaled := Int.mul_lt_mul_of_pos_left hblock
    (Blocks.scaleInt_pos scale)
  omega

section Eliminators

variable {scale : ℕ+} {SimulatorTile : Type*}
  {simulator : Configuration (Geometry.Position 3) SimulatorTile}

end Eliminators

/-- Macro-column range of the complete three-dimensional replay region: it
occupies the keystone macro-column, its western neighbour, and the flagpole macro
-column, and nothing else.

Together with `InCriticalReplayRegion3.blockRow_bounds` this is all the planar
information the two pumping lemmas below need — the macro-height never enters,
which is why the pumped copies of all three shells die in one application. -/
theorem blockColumn_bounds_of_inCriticalReplayRegion3
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale column p) :
    column - 1 ≤ Blocks.blockIndex scale p 0 ∧
      Blocks.blockIndex scale p 0 ≤ column + 1 := by
  rcases hp with hcollar | hflagpole
  · rw [inCriticalCollar3_iff_coords] at hcollar
    omega
  · rw [inFlagpoleColumn3_iff_coords] at hflagpole
    omega

namespace Figure4PrefixGeometry3

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 3 PortState} {shape : Shape}

/-- E8: translating any first-event cell forward by the pumping displacement
lands in the proved far-east empty region.  The event region includes both
port rows, the flagpole block, and — new in three dimensions — every `z = ±1`
shadow of all of them; the single far-east application covers them all because
it never reads the height. -/
theorem forwardReplayRegion_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale ((repeats : ℤ) + 1) p) :
    ¬Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale (Geometry.Position.translate
        (Blocks.scaleVector scale ![delta, 0, 0]) p)) := by
  have hgap := context.gap
  have hcolumn := blockColumn_bounds_of_inCriticalReplayRegion3 hp
  rw [Blocks.blockIndex_translate_scale]
  apply context.farEast_empty
  simp only [Geometry.Position.translate, Pi.add_apply, Matrix.cons_val_zero]
  omega

/-- E9: translating any first-event cell backward by the pumping displacement
lands in the proved central empty moat.  As in E8 the argument is entirely
planar: the macro-column bound and the macro-row bound of the replay region are
enough, and all three shells are deleted by one application. -/
theorem backwardReplayRegion_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale ((repeats : ℤ) + 1) p) :
    ¬Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale (Movies.normalizePosition
        (Blocks.scaleVector scale ![delta, 0, 0]) p)) := by
  have hcutWest := context.cut_west
  have hcutEast := context.cut_east
  have hgap := context.gap
  have hcolumn := blockColumn_bounds_of_inCriticalReplayRegion3 hp
  have hrow := hp.blockRow_bounds
  unfold Movies.normalizePosition
  rw [Blocks.blockIndex_translate_neg_scale]
  apply context.interiorMoat_empty <;>
    simp only [Geometry.Position.translate, Pi.add_apply, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    omega

/-- Cell-level form of E8, as consumed by the one-tile replay freshness
obligation. -/
theorem forwardReplayRegion_vacant
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale ((repeats : ℤ) + 1) p) :
    Configuration.Vacant assembly (Geometry.Position.translate
      (Blocks.scaleVector scale ![delta, 0, 0]) p) :=
  Blocks.vacant_of_not_occupiedBlock (context.forwardReplayRegion_empty hp)

/-- Cell-level form of E9. -/
theorem backwardReplayRegion_vacant
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale ((repeats : ℤ) + 1) p) :
    Configuration.Vacant assembly (Movies.normalizePosition
      (Blocks.scaleVector scale ![delta, 0, 0]) p) :=
  Blocks.vacant_of_not_occupiedBlock (context.backwardReplayRegion_empty hp)

end Figure4PrefixGeometry3

end ThreeD

end Negative

end Tile



end

-- source: Tile.Negative.ThreeD.ProductionCore
section

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

open Witness.T18

/-- The horizontal projection of an explicit three-dimensional macroblock
address.  The macro-height is discarded, which is exactly why a shadow block
at `z = ±1` and the decoded block at `z = 0` produce the *same* planar
address — the reason the critical region had to be widened in `z`. -/
@[simp]
theorem project_vec (a b c : ℤ) :
    Blocks.SliceEmbedding.plane2In3.project ![a, b, c] = point a b := by
  funext i
  fin_cases i <;> simp

/-- **Positive form of the three-dimensional clean-fuzz rule.**  Every
occupied non-origin macroblock of a clean simulator has a represented target
cell within one *planar* face of its horizontal projection.

This is the exact converse of the eliminator
`ThreeD.not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace`, and it
is proved from the same trichotomy: at `z = 0` the block is the embedded image
of its projection and `plane2In3_reflectsFaceNeighborhood` transports the
witness back to the plane; at `z = ±1` the shadow rule says the projection is
*itself* represented, so the projection serves as its own witness at distance
zero.  Heights `|z| ≥ 2` never occur.

The `z = ±1` branch is where the planar reading of the paper fails: the
witness supplied there is the target cell under the shadow, which for a
represented keystone is the keystone itself. -/
theorem exists_nearRepresented_project_of_occupiedBlock
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3} (hnonorigin : b ≠ Geometry.Position.origin)
    (hoccupied : Blocks.OccupiedBlock scale simulator b) :
    ∃ q, q ∈ target.support ∧
      Blocks.WithinOneFace (Blocks.SliceEmbedding.plane2In3.project b) q := by
  rcases occupiedBlock_trichotomy_of_mapsCleanly hclean hoccupied with
    horigin | ⟨_, hnear⟩ | ⟨_, hmem⟩
  · exact (hnonorigin horigin).elim
  · exact hnear
  · exact ⟨Blocks.SliceEmbedding.plane2In3.project b, hmem,
      Blocks.WithinOneFace.refl _⟩

/-- Either endpoint of a positive binding edge occupies its canonical
macroblock.  We state the right-endpoint form used for the external port
neighbour; no geometric occupancy is inferred merely from adjacency, the
witness is the neighbour's own tile.

This is the dimension-three instance of
`Tile.Negative.occupiedBlock_of_bonded_right`; the two-dimensional statement
is hard-wired to `RawAssembly 2` and cannot be reused as-is. -/
theorem occupiedBlock3_of_bonded_right
    {Label : Type*} [DecidableEq Label] {scale : ℕ+}
    {law : Model.InteractionLaw (GluePort Label)}
    {assembly : RawAssembly 3 (GluePort Label)}
    {first second : Geometry.Position 3}
    (hbond : Bonded law assembly first second) :
    Blocks.OccupiedBlock scale assembly (Blocks.blockIndex scale second) := by
  rcases hbond with ⟨face, _hfirst, hsecond, hpositive⟩
  rcases exists_neighbor_tile_of_positiveBond hpositive with
    ⟨neighborTile, hneighbor⟩
  apply (Blocks.occupiedBlock_iff_exists_physical assembly
    (Blocks.blockIndex scale second)).mpr
  refine ⟨second,
    (Blocks.mem_cells_iff scale (Blocks.blockIndex scale second) second).mpr
      rfl, ?_⟩
  change assembly second ≠ none
  rw [← hsecond, hneighbor]
  simp

/-- A north port of the repaired region exposes an occupied external
macroblock whose horizontal projection lies in the upper Figure-7 exit family.

The port displacement `![0, 1, 0]` changes the macro-row and preserves the macro
-height, so the external block sits at the *same* shadow level as the
port cell; the projection therefore forgets exactly the coordinate that the
planar target does not have. -/
theorem northPort3_externalBlock
    {Label : Type*} [DecidableEq Label] {scale : ℕ+} {repeats : ℕ}
    {law : Model.InteractionLaw (GluePort Label)}
    {assembly : RawAssembly 3 (GluePort Label)} {cell : Geometry.Position 3}
    (hport : IsNorthPort3 scale ((repeats : ℤ) + 1) law assembly cell) :
    ∃ block : Geometry.Position 3,
      upperExitFamily repeats
          (Blocks.SliceEmbedding.plane2In3.project block) ∧
        Blocks.OccupiedBlock scale assembly block := by
  obtain ⟨hcellBox, neighbor, hbond, hneighborBlock⟩ := hport
  refine ⟨Blocks.blockIndex scale neighbor, ?_,
    occupiedBlock3_of_bonded_right (scale := scale) hbond⟩
  obtain ⟨z, _, _, hwest | heast⟩ := hcellBox
  · -- Western critical column `column - 1 = repeats`: the drawn upper port.
    left
    rw [hneighborBlock, hwest]
    funext i
    fin_cases i <;>
      simp [Geometry.Position.translate, Geometry.AxisSign.coefficient]
  · -- Eastern critical column `column = repeats + 1`: `missingUpper`.
    right
    unfold missingUpper
    rw [hneighborBlock, heast]
    funext i
    fin_cases i <;>
      simp [Geometry.Position.translate, Geometry.AxisSign.coefficient]

/-- South-port counterpart of `northPort3_externalBlock`. -/
theorem southPort3_externalBlock
    {Label : Type*} [DecidableEq Label] {scale : ℕ+} {repeats : ℕ}
    {law : Model.InteractionLaw (GluePort Label)}
    {assembly : RawAssembly 3 (GluePort Label)} {cell : Geometry.Position 3}
    (hport : IsSouthPort3 scale ((repeats : ℤ) + 1) law assembly cell) :
    ∃ block : Geometry.Position 3,
      lowerExitFamily repeats
          (Blocks.SliceEmbedding.plane2In3.project block) ∧
        Blocks.OccupiedBlock scale assembly block := by
  obtain ⟨hcellBox, neighbor, hbond, hneighborBlock⟩ := hport
  refine ⟨Blocks.blockIndex scale neighbor, ?_,
    occupiedBlock3_of_bonded_right (scale := scale) hbond⟩
  obtain ⟨z, _, _, hwest | heast⟩ := hcellBox
  · left
    rw [hneighborBlock, hwest]
    funext i
    fin_cases i <;>
      simp [Geometry.Position.translate, Geometry.AxisSign.coefficient]
  · right
    unfold missingLower
    rw [hneighborBlock, heast]
    funext i
    fin_cases i <;>
      simp [Geometry.Position.translate, Geometry.AxisSign.coefficient]

/-- A macroblock whose horizontal projection is not the planar origin block is
not the three-dimensional origin block either, at any macro-height.

This is how the origin exception of `MapsCleanlyTo` is discharged throughout
the file: the planar non-origin facts of the Figure-7 exit families
(`upperExitFamily_ne_origin` and friends) are reused verbatim and lifted here,
rather than being restated in three dimensions. -/
theorem ne_origin_of_project_ne_origin {b : Geometry.Position 3}
    (hproject : Blocks.SliceEmbedding.plane2In3.project b ≠
      Geometry.Position.origin) :
    b ≠ Geometry.Position.origin := by
  intro heq
  exact hproject (by rw [heq]; exact project_origin)

/-- A macro-column bound on the seed excludes both kinds of critical event
strictly beyond that bound.  The box case uses an actual positive north-port
bond to obtain an occupied external block; adjacency alone would not justify
occupancy.  The flagpole case now has to dismiss all three shells of the
flagpole macro-column, which the `x`-coordinate bound does uniformly. -/
theorem not_seedCriticalEvent3_of_blockBound
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+) {bound : ℤ} {repeats : ℕ}
    (hbound : ∀ cell ∈ S.seed.support,
      Blocks.blockIndex scale cell 0 ≤ bound)
    (hfar : bound < (repeats : ℤ)) :
    ¬CriticalEvent3 scale ((repeats : ℤ) + 1)
      S.glue.interactionLaw S.seed := by
  intro hcritical
  rcases hcritical with hbox | hflagpole
  · obtain ⟨northCell, _southCell, hnorth, _hsouth, _hpath⟩ := hbox
    obtain ⟨block, hfamily, hoccupied⟩ :=
      northPort3_externalBlock (repeats := repeats) hnorth
    have hblockFar : bound < block 0 := by
      rcases hfamily with hwest | heast
      · have h0 := congrFun hwest 0
        simp at h0
        omega
      · have h0 := congrFun heast 0
        simp [missingUpper] at h0
        omega
    exact (Blocks.not_occupiedBlock_of_axis_gt_upperBound
      (axis := (0 : Fin 3)) hbound hblockFar) hoccupied
  · obtain ⟨z, _, _, hoccupied⟩ := hflagpole
    have hblockFar : bound < (![(repeats : ℤ) + 1 + 1, 0, z]) 0 := by
      simp
      omega
    exact (Blocks.not_occupiedBlock_of_axis_gt_upperBound
      (axis := (0 : Fin 3)) hbound hblockFar) hoccupied

/-- For every requested margin there is an arm length whose prospective
critical event is absent from the fixed seed.  This is the quantified form of
“choose the Figure-4 construction sufficiently far east”, and it is the only
place where finiteness of the three-dimensional seed is used. -/
theorem exists_seedCriticalClear3_ge
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+) (minimum : ℕ) :
    ∃ repeats : ℕ, minimum ≤ repeats ∧
      ¬CriticalEvent3 scale ((repeats : ℤ) + 1)
        S.glue.interactionLaw S.seed := by
  obtain ⟨bound, hbound⟩ :=
    Blocks.exists_blockIndex_axis_upperBound S.seed_finite scale (0 : Fin 3)
  let repeats := max minimum (Int.natAbs bound + 1)
  have hminimum : minimum ≤ repeats := Nat.le_max_left _ _
  have habs : bound ≤ (Int.natAbs bound : ℤ) := Int.le_natAbs
  have hnat : Int.natAbs bound + 1 ≤ repeats := Nat.le_max_right _ _
  have hnatCast : ((Int.natAbs bound + 1 : ℕ) : ℤ) ≤ (repeats : ℤ) := by
    exact_mod_cast hnat
  have hfar : bound < (repeats : ℤ) := by omega
  exact ⟨repeats, hminimum,
    not_seedCriticalEvent3_of_blockBound S scale hbound hfar⟩

/-- Production soundness plus finite physical support exposes the exact
Figure-4 control state represented by a three-dimensional simulator prefix.

Only the slice changes relative to the two-dimensional statement: finiteness of
the decoded image is still proved from occupied canonical blocks (now the
embedded `z = 0` blocks), never inferred from a finite drawing, and the target
side is the unchanged planar witness. -/
theorem exists_reachableShape3_of_productionCore
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+}
    {R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue))}
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (hempty : R.EmptyUndefined) {source : S.State}
    (hsource : S.Producible source) (hfinite : source.1.support.Finite) :
    ∃ shape : Shape, ShapeReachable shape ∧
      R.represented Blocks.SliceEmbedding.plane2In3 source.1 =
        shapeAssembly shape := by
  obtain ⟨targetState, htargetProducible, htargetRaw⟩ := core.sound source hsource
  have hrepresentedFinite :=
    R.finite_represented_support_of_finite_support
      Blocks.SliceEmbedding.plane2In3 source.1 hempty hfinite
  have htargetFinite : targetState.1.support.Finite := by
    rw [htargetRaw]
    exact hrepresentedFinite
  have htargetFiniteProduces :=
    htargetProducible.toFiniteProduces_of_finite_result
      Witness.T18.system htargetFinite
  obtain ⟨shape, hreachable, hshapeRaw⟩ :=
    Witness.T18.FiniteProduces.exists_reachableShape htargetFiniteProduces
  exact ⟨shape, hreachable, htargetRaw.symm.trans hshapeRaw⟩

/-- The first critical placement lies in the replay region, whose macro-rows
are `-1, 0, 1`, so it cannot modify the canonical upper-arm macroblock at macro
-row `3`.  This is the exact block-level rollback fact hidden by the
spatial separation in Figure 5.

The excluded block is the *embedded* target block `![repeats, 3, 0]`: it is
the only block the decoder samples over that target address, so this is
precisely the hypothesis that the decode of the upper arm cannot change. -/
theorem CriticalStepData3.child_block_ne_topArm
    {Label : Type*} [DecidableEq Label] {S : System 3 Label}
    {scale : ℕ+} {repeats : ℕ} {before : S.State}
    {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
      before placement enabled) :
    Blocks.blockIndex scale placement.position ≠
      Blocks.SliceEmbedding.plane2In3.embed (point (repeats : ℤ) 3) := by
  intro htop
  have hbounds :=
    InCriticalReplayRegion3.blockRow_bounds data.child_inCriticalReplayRegion3
  rw [htop] at hbounds
  simp at hbounds

/-- Symmetric lower-arm rollback block, at macro-row `-3`. -/
theorem CriticalStepData3.child_block_ne_bottomArm
    {Label : Type*} [DecidableEq Label] {S : System 3 Label}
    {scale : ℕ+} {repeats : ℕ} {before : S.State}
    {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
      before placement enabled) :
    Blocks.blockIndex scale placement.position ≠
      Blocks.SliceEmbedding.plane2In3.embed (point (repeats : ℤ) (-3)) := by
  intro hbottom
  have hbounds :=
    InCriticalReplayRegion3.blockRow_bounds data.child_inCriticalReplayRegion3
  rw [hbottom] at hbounds
  simp at hbounds

/-- A critical placement outside the canonical simulator block of a target
address leaves that address's decoded value literally unchanged.  This is block
locality plus the Euclidean address partition; it does not assume a global
one-target-tile simulation step.

In three dimensions the sampled block is `plane2In3.embed q`, so the
hypothesis is a statement about the *embedded* block only: off-slice growth at
`z = ±1` is irrelevant here precisely because the decoder never samples it. -/
theorem CriticalStepData3.represented_eq_before_of_child_block_ne
    {Label : Type*} [DecidableEq Label] {S : System 3 Label}
    {scale : ℕ+} {column : ℤ} {before : S.State}
    {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData3 S scale column before placement enabled)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (q : Geometry.Position 2)
    (hblock : Blocks.blockIndex scale placement.position ≠
      Blocks.SliceEmbedding.plane2In3.embed q) :
    R.represented Blocks.SliceEmbedding.plane2In3 data.after.1 q =
      R.represented Blocks.SliceEmbedding.plane2In3 before.1 q := by
  change R.decode (Blocks.extract scale data.after.1
      (Blocks.SliceEmbedding.plane2In3.embed q)) =
    R.decode (Blocks.extract scale before.1
      (Blocks.SliceEmbedding.plane2In3.embed q))
  rw [CriticalStepData3.after, S.attachState_val]
  rw [Blocks.extract_place_of_blockIndex_ne scale before.1
    placement.position placement.tile
    (Blocks.SliceEmbedding.plane2In3.embed q) hblock]

/-- Production semantics and clean mapping force both completed target arms in
the decoded successor of the first physical critical event.  The box branch
uses its two actual external port bonds; the flagpole branch uses its actual
occupied flagpole macroblock at whichever shell it fired in. -/
theorem CoveredFirstCriticalRun3.after_hasBackbones
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+} {repeats : ℕ}
    {R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue))}
    (data : CoveredFirstCriticalRun3 S scale repeats R)
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (hmargin : 2 ≤ repeats) :
    ∃ shape : Shape, ShapeReachable shape ∧
      R.represented Blocks.SliceEmbedding.plane2In3
          data.critical.step.after.1 = shapeAssembly shape ∧
        shape.top.HasBackbone repeats ∧
          shape.bottom.HasBackbone repeats := by
  have hafterRun : S.PlacementRun S.seedState
      (data.critical.leading ++ [data.critical.placement])
      data.critical.step.after :=
    data.critical.leading_run.snoc S data.critical.enabled rfl
  have hafterFinite : S.FiniteProduces S.seedState
      data.critical.step.after := hafterRun.toFiniteProduces S
  have hafterProducible : S.Producible data.critical.step.after :=
    hafterFinite.toProduces S
  have hafterSupportFinite : data.critical.step.after.1.support.Finite :=
    hafterFinite.finite_support_of_seed S
  obtain ⟨shape, hreachable, hshapeRaw⟩ :=
    exists_reachableShape3_of_productionCore core data.emptyUndefined
      hafterProducible hafterSupportFinite
  -- The decoded successor is a subconfiguration of the decoded final image.
  have hdecodedSub := R.represented_mono
    Blocks.SliceEmbedding.plane2In3
    (data.critical.trailing_run.isSubconfiguration S)
  rw [hshapeRaw, data.represented_final] at hdecodedSub
  have hclean := core.clean data.critical.step.after hafterProducible
  change Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
    data.critical.step.after.1
      (R.represented Blocks.SliceEmbedding.plane2In3
        data.critical.step.after.1) at hclean
  have hbackbones : shape.top.HasBackbone repeats ∧
      shape.bottom.HasBackbone repeats := by
    rcases data.critical.step.critical_after with hbox | hflagpole
    · -- Condition (1): a positive-bond component of the six-block region is
      -- attached across both the north and the south macroblock face.
      obtain ⟨northCell, southCell, hnorth, hsouth, _hpath⟩ := hbox
      obtain ⟨northBlock, hnorthFamily, hnorthOccupied⟩ :=
        northPort3_externalBlock hnorth
      obtain ⟨southBlock, hsouthFamily, hsouthOccupied⟩ :=
        southPort3_externalBlock hsouth
      -- Both external blocks are far east, hence never the origin block, at
      -- any of the three macro-heights they may have fired at.
      have hnorthNonorigin : northBlock ≠ Geometry.Position.origin :=
        ne_origin_of_project_ne_origin
          (upperExitFamily_ne_origin hmargin hnorthFamily)
      have hsouthNonorigin : southBlock ≠ Geometry.Position.origin :=
        ne_origin_of_project_ne_origin
          (Tile.Negative.lowerExitFamily_ne_origin_equal hmargin hsouthFamily)
      obtain ⟨northWitness, hnorthSupport, hnorthFace⟩ :=
        exists_nearRepresented_project_of_occupiedBlock hclean
          hnorthNonorigin hnorthOccupied
      obtain ⟨southWitness, hsouthSupport, hsouthFace⟩ :=
        exists_nearRepresented_project_of_occupiedBlock hclean
          hsouthNonorigin hsouthOccupied
      rw [hshapeRaw] at hnorthSupport hsouthSupport
      exact ⟨
        Tile.Negative.Shape.topBackbone_of_upperPortWitness
          hmargin hreachable.valid hdecodedSub hnorthFamily
          hnorthSupport hnorthFace,
        Tile.Negative.Shape.bottomBackbone_of_lowerPortWitness
          hmargin hreachable.valid hdecodedSub hsouthFamily
          hsouthSupport hsouthFace⟩
    · -- Condition (2): the flagpole macro-column is occupied at some shell
      -- `z ∈ {-1, 0, 1}`.  The shell index is discarded by projection, which
      -- is exactly the point of the three-shell repair: all three shells lead
      -- to the same planar flagpole witness.
      obtain ⟨z, _hzlower, _hzupper, hocc⟩ := hflagpole
      have hx : (repeats : ℤ) + 1 + 1 = (repeats : ℤ) + 2 := by omega
      rw [hx] at hocc
      have hprojectNonorigin :
          Blocks.SliceEmbedding.plane2In3.project
              ![(repeats : ℤ) + 2, 0, z] ≠ Geometry.Position.origin := by
        rw [project_vec]
        intro heq
        have h0 := congrFun heq 0
        simp [Geometry.Position.origin] at h0
        omega
      obtain ⟨witness, hwitnessSupport, hwitnessFace⟩ :=
        exists_nearRepresented_project_of_occupiedBlock hclean
          (ne_origin_of_project_ne_origin hprojectNonorigin) hocc
      rw [project_vec] at hwitnessFace
      rw [hshapeRaw] at hwitnessSupport
      exact Tile.Negative.Shape.backbones_of_flagpoleBlockWitness
        hreachable.valid hdecodedSub hwitnessSupport hwitnessFace
  exact ⟨shape, hreachable, hshapeRaw, hbackbones⟩

/-- The arm core rolls back across the first critical source placement, and
first-event minimality rules out the flagpole and flag tail stages.  Thus the
decoded predecessor is exactly a `PreFlagpole` normal form, the target-side
hypothesis consumed by the window and elimination layers.

Two three-dimensional points deserve naming.  First, the rollback uses only
the macro-*row* separation, so it is untouched by the `z`-widening of the
region.  Second, the vacancy of the decoded flagpole cell is obtained from the
minimality of the *repaired* event: `not_before` says all three shells of the
flagpole macro-column were empty, and the decoded `z = 0` shell — the only one
the decoder samples — is one of them.  Deriving vacancy from a planar-only
event would have been the page-20 gap. -/
theorem CoveredFirstCriticalRun3.before_isPreFlagpole
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+} {repeats : ℕ}
    {R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue))}
    (data : CoveredFirstCriticalRun3 S scale repeats R)
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (hmargin : 2 ≤ repeats) :
    ∃ shape : Shape, ShapeReachable shape ∧
      R.represented Blocks.SliceEmbedding.plane2In3
          data.critical.before.1 = shapeAssembly shape ∧
        shape.PreFlagpole repeats := by
  obtain ⟨afterShape, hafterReachable, hafterRaw, hafterBackbones⟩ :=
    CoveredFirstCriticalRun3.after_hasBackbones data core hmargin
  have hbeforeFinite : S.FiniteProduces S.seedState data.critical.before :=
    data.critical.leading_run.toFiniteProduces S
  have hbeforeProducible : S.Producible data.critical.before :=
    hbeforeFinite.toProduces S
  have hbeforeSupportFinite : data.critical.before.1.support.Finite :=
    hbeforeFinite.finite_support_of_seed S
  obtain ⟨beforeShape, hbeforeReachable, hbeforeRaw⟩ :=
    exists_reachableShape3_of_productionCore core data.emptyUndefined
      hbeforeProducible hbeforeSupportFinite
  have hsourceBeforeAfter :=
    (S.canAttach_oneStep data.critical.before
      data.critical.placement.position data.critical.placement.tile
      data.critical.enabled).isSubconfiguration S
  have hdecodedBeforeAfter := R.represented_mono
    Blocks.SliceEmbedding.plane2In3 hsourceBeforeAfter
  change Configuration.IsSubconfiguration
    (R.represented Blocks.SliceEmbedding.plane2In3 data.critical.before.1)
    (R.represented Blocks.SliceEmbedding.plane2In3
      data.critical.step.after.1) at hdecodedBeforeAfter
  rw [hbeforeRaw, hafterRaw] at hdecodedBeforeAfter
  have hsourceBeforeFinal := hsourceBeforeAfter.trans
    (data.critical.trailing_run.isSubconfiguration S)
  have hdecodedBeforeFinal := R.represented_mono
    Blocks.SliceEmbedding.plane2In3 hsourceBeforeFinal
  rw [hbeforeRaw, data.represented_final] at hdecodedBeforeFinal
  have hpositive : 1 ≤ repeats := by omega
  -- Upper arm: the last advertised repeat cell is decoded after the event and
  -- its canonical block is untouched by the critical placement, so it was
  -- already decoded before the event.
  have hafterTopValue :=
    Branch.topArmRepeat_at_of_hasBackbone hpositive hafterBackbones.1
  have hafterTopRole := roleAt_eq_some_of_topValue
    (shape := afterShape) hafterTopValue
  have htopUnchanged :=
    CriticalStepData3.represented_eq_before_of_child_block_ne
      data.critical.step R (point (repeats : ℤ) 3)
      data.critical.step.child_block_ne_topArm
  rw [hafterRaw, hbeforeRaw] at htopUnchanged
  have hbeforeTopMem : point (repeats : ℤ) 3 ∈
      (shapeAssembly beforeShape).support := by
    change shapeAssembly beforeShape (point (repeats : ℤ) 3) ≠ none
    rw [← htopUnchanged]
    simp [shapeAssembly, hafterTopRole]
  have hbeforeTopRole := roleAt_eq_of_shapeAssembly_subconfiguration
    hdecodedBeforeAfter hbeforeTopMem hafterTopRole
  have hbeforeTopBackbone :=
    Tile.Negative.Shape.topBackbone_of_armRepeat_at
      hdecodedBeforeFinal hbeforeTopRole
  -- Lower arm: the mirror image at macro-row `-3`.
  have hafterBottomValue :=
    Branch.bottomArmRepeat_at_of_hasBackbone hpositive hafterBackbones.2
  have hafterBottomRole := roleAt_eq_some_of_bottomValue
    (shape := afterShape) hafterBottomValue
  have hbottomUnchanged :=
    CriticalStepData3.represented_eq_before_of_child_block_ne
      data.critical.step R (point (repeats : ℤ) (-3))
      data.critical.step.child_block_ne_bottomArm
  rw [hafterRaw, hbeforeRaw] at hbottomUnchanged
  have hbeforeBottomMem : point (repeats : ℤ) (-3) ∈
      (shapeAssembly beforeShape).support := by
    change shapeAssembly beforeShape (point (repeats : ℤ) (-3)) ≠ none
    rw [← hbottomUnchanged]
    simp [shapeAssembly, hafterBottomRole]
  have hbeforeBottomRole := roleAt_eq_of_shapeAssembly_subconfiguration
    hdecodedBeforeAfter hbeforeBottomMem hafterBottomRole
  have hbeforeBottomBackbone :=
    Tile.Negative.Shape.bottomBackbone_of_armRepeat_at
      hdecodedBeforeFinal hbeforeBottomRole
  -- The decoded flagpole cell is vacant before the event.  Its canonical
  -- block is the `z = 0` shell of the flagpole macro-column, which
  -- first-event minimality of the three-shell condition (2) forbids.
  have hflagpolePhysicallyVacant : ¬Blocks.OccupiedBlock scale
      data.critical.before.1
      (Blocks.SliceEmbedding.plane2In3.embed
        (point ((repeats : ℤ) + 2) 0)) := by
    intro hoccupied
    apply data.critical.step.not_before
    refine Or.inr ⟨0, by omega, by omega, ?_⟩
    have hx : (repeats : ℤ) + 1 + 1 = (repeats : ℤ) + 2 := by omega
    rw [hx]
    simpa using hoccupied
  have hflagpoleRepresentedVacant : point ((repeats : ℤ) + 2) 0 ∉
      (shapeAssembly beforeShape).support := by
    intro hrepresented
    have hrepresented' : point ((repeats : ℤ) + 2) 0 ∈
        (R.represented Blocks.SliceEmbedding.plane2In3
          data.critical.before.1).support := by
      rw [hbeforeRaw]
      exact hrepresented
    exact hflagpolePhysicallyVacant
      (R.occupiedBlock_of_mem_represented_support
        Blocks.SliceEmbedding.plane2In3 data.critical.before.1
        data.emptyUndefined hrepresented')
  have hpreFlagpole :=
    Tile.Negative.Shape.preFlagpole_of_backbones_of_flagpole_vacant
      hbeforeReachable.valid
      ⟨hbeforeTopBackbone, hbeforeBottomBackbone⟩
      hflagpoleRepresentedVacant
  exact ⟨beforeShape, hbeforeReachable, hbeforeRaw, hpreFlagpole⟩

/-- ProductionCore selects a finite seed-to-flagged run of the
three-dimensional simulator together with its exact first critical
transition, provided the chosen far-east event is absent from the fixed seed.

The event that is guaranteed to fire is condition (2) at the decoded shell: the
final decoded image is the equal-arm flagged assembly, whose flagpole cell is
represented, and a represented cell is backed by an occupied canonical
macroblock — which is `![repeats + 2, 0, 0]`, the `z = 0` member of the
flagpole macro-column.  Selection is nevertheless run against the full
three-shell event, so the returned `before` state is free of shadow bypasses
as well. -/
theorem coveredFirstCriticalRun3_of_productionCore
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (htemperature : S.TemperatureOne) (repeats : ℕ)
    (hseed : ¬CriticalEvent3 scale ((repeats : ℤ) + 1)
      S.glue.interactionLaw S.seed) :
    Nonempty (CoveredFirstCriticalRun3 S scale repeats R) := by
  obtain ⟨targetState, htargetFinite, htargetRaw⟩ :=
    Tile.Negative.exists_equalFlaggedState repeats
  have htargetProducible : Witness.T18.system.Producible targetState :=
    htargetFinite.toProduces Witness.T18.system
  obtain ⟨final, hfinalProducible, hrepresentedFinal⟩ :=
    core.complete targetState htargetProducible
  have htargetSupportFinite : targetState.1.support.Finite :=
    htargetFinite.finite_support_of_seed Witness.T18.system
  have hrepresentedSupportFinite :
      (R.represented Blocks.SliceEmbedding.plane2In3 final.1).support.Finite := by
    rw [hrepresentedFinal]
    exact htargetSupportFinite
  have hfinalClean := core.clean final hfinalProducible
  -- Cleanliness through the plane bounds the whole three-dimensional prefix,
  -- shadows included: this is where "no off-slice growth" is *derived*.
  have hfinalSupportFinite : final.1.support.Finite := by
    unfold Blocks.Representation.MapsCleanly at hfinalClean
    exact Blocks.finite_support_of_mapsCleanlyTo hfinalClean
      hrepresentedSupportFinite
  have hfinalFinite : S.FiniteProduces S.seedState final :=
    hfinalProducible.toFiniteProduces_of_finite_result S hfinalSupportFinite
  obtain ⟨placements, run⟩ :=
    ATAM.System.PlacementRun.exists_of_finiteProduces S hfinalFinite
  have hempty : R.EmptyUndefined :=
    R.emptyUndefined_of_finite_supports Blocks.SliceEmbedding.plane2In3
      final.1 hfinalSupportFinite hrepresentedSupportFinite
  have hflagpoleRepresented : point ((repeats : ℤ) + 2) 0 ∈
      (R.represented Blocks.SliceEmbedding.plane2In3 final.1).support := by
    rw [hrepresentedFinal, htargetRaw]
    exact Tile.Negative.flagpole_mem_equalFlaggedShape repeats
  have hflagpoleOccupied : FlagpoleColumnOccupied3 scale
      ((repeats : ℤ) + 1) final.1 := by
    refine ⟨0, by omega, by omega, ?_⟩
    have hx : (repeats : ℤ) + 1 + 1 = (repeats : ℤ) + 2 := by omega
    rw [hx]
    simpa using R.occupiedBlock_of_mem_represented_support
      Blocks.SliceEmbedding.plane2In3 final.1 hempty hflagpoleRepresented
  obtain ⟨critical, hcriticalFinal⟩ :=
    firstCriticalRunData3_of_placementRun S htemperature scale
      ((repeats : ℤ) + 1) run hseed (Or.inr hflagpoleOccupied)
  have hcriticalProducible : S.Producible critical.final := by
    rw [hcriticalFinal]
    exact hfinalProducible
  have hcriticalRepresented :
      R.represented Blocks.SliceEmbedding.plane2In3 critical.final.1 =
        shapeAssembly (equalFlaggedShape repeats) := by
    rw [hcriticalFinal]
    exact hrepresentedFinal.trans htargetRaw
  exact ⟨{
    critical := critical
    final_producible := hcriticalProducible
    represented_final := hcriticalRepresented
    emptyUndefined := hempty
  }⟩

/-- Production coverage supplies a first-critical run of the three-dimensional
simulator at an arbitrarily large arm length.  Finiteness of the simulator seed
discharges the only clearance hypothesis of
`coveredFirstCriticalRun3_of_productionCore`; no diagram-relative placement
convention, planarity, or flatness is assumed anywhere. -/
theorem exists_coveredFirstCriticalRun3_ge
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (htemperature : S.TemperatureOne) (minimum : ℕ) :
    ∃ repeats : ℕ, minimum ≤ repeats ∧
      Nonempty (CoveredFirstCriticalRun3 S scale repeats R) := by
  obtain ⟨repeats, hminimum, hseed⟩ := exists_seedCriticalClear3_ge S scale minimum
  exact ⟨repeats, hminimum,
    coveredFirstCriticalRun3_of_productionCore S scale R core htemperature
      repeats hseed⟩

end ThreeD

end Negative

end Tile



end

-- source: Tile.Negative.ThreeD.Replay
section

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

open Witness.T18

/-- Cell-level agreement on one three-dimensional macroblock gives equality of
the finite contents a representation decodes.  The two-dimensional statement
`Negative.extract_eq_of_agree_on_block` (`ArmClassification.lean:284`) is
hardwired to `RawAssembly 2`; its body is dimension-agnostic, so it is restated
here for the three-dimensional macrogrid rather than duplicated conceptually. -/
theorem extract_eq_of_agree_on_block3 {Label : Type*} (scale : ℕ+)
    {first second : RawAssembly 3 (GluePort Label)}
    (q : Geometry.Position 3)
    (hagree : ∀ p, Blocks.blockIndex scale p = q → first p = second p) :
    Blocks.extract scale first q = Blocks.extract scale second q := by
  funext r
  exact hagree (Blocks.cellOf scale q r) (Blocks.blockIndex_cellOf scale q r)

/-- **Transfer along `ArmRowsUnchanged3`.**  Arm-row agreement of the physical
three-dimensional assemblies gives arm-row agreement of the *decoded* target
tiles.

Only the `z = 0` block over an arm address is sampled by
`Blocks.Representation.represented`, since the decoder reads
`plane2In3.embed q = ![q 0, q 1, 0]`.  The invariant nevertheless has to hold at
the shadow heights as well: a shadow cell over an arm block is a physical
simulator cell, it participates in bonds, and the replay route must be shown not
to disturb it.  Decoding is where the height collapses, not where the
obligation does. -/
theorem ArmRowsUnchanged3.represented_eq {Label : Type*} {scale : ℕ+}
    {before after : RawAssembly 3 (GluePort Label)}
    (harm : ArmRowsUnchanged3 scale before after)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue)))
    {q : Geometry.Position 2} (hrow : q 1 = 3 ∨ q 1 = -3) :
    R.represented Blocks.SliceEmbedding.plane2In3 after q =
      R.represented Blocks.SliceEmbedding.plane2In3 before q := by
  refine congrArg R.decode (extract_eq_of_agree_on_block3 scale _ ?_)
  intro p hp
  refine harm p ?_
  have hrow' : Blocks.blockIndex scale p 1 = q 1 := by
    rw [hp]
    simp [Blocks.SliceEmbedding.plane2In3]
  rcases hrow with hrow | hrow
  · exact Or.inl (by rw [hrow']; exact hrow)
  · exact Or.inr (by rw [hrow']; exact hrow)

section ExitFamilies

variable {scale : ℕ+} {SimulatorLabel : Type*}
  (R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort SimulatorLabel)) (TileType 2 (GluePort Glue)))
  (simulator : RawAssembly 3 (GluePort SimulatorLabel))
  (shape : Shape) {top bottom : ℕ}

/-- Unfolding of the representation-level cleanliness produced by
`Simulation.EquivalentProductions.clean` at a known represented image.  Isolated
so that the endpoint theorems below read as pure geometry. -/
theorem mapsCleanlyTo_shapeAssembly
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 simulator =
      shapeAssembly shape)
    (hclean : R.MapsCleanly Blocks.SliceEmbedding.plane2In3 simulator) :
    Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3 simulator
      (shapeAssembly shape) := by
  unfold Blocks.Representation.MapsCleanly at hclean
  simpa only [hrepresented] using hclean

/-- **Whole-column endpoint for the two port-exit families.**  For a clean
three-dimensional simulator whose decoded image is a no-tail prefix with the
unequal arms, *no* simulator macroblock whose horizontal projection is an
upper- or lower-exit address is occupied — at any macro-height whatsoever.

This is strictly stronger than
`Negative.not_occupied_exitBlock_of_mapsCleanly` specialised to `plane2In3`,
which forbids only the `z = 0` member of the column. -/
theorem not_occupiedBlock_exitColumn_of_mapsCleanly
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 simulator =
      shapeAssembly shape)
    (hclean : R.MapsCleanly Blocks.SliceEmbedding.plane2In3 simulator)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2}
    (hexit : upperExitFamily bottom p ∨ lowerExitFamily top p)
    {b : Geometry.Position 3}
    (hproject : Blocks.SliceEmbedding.plane2In3.project b = p) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  -- The exit address is not the origin macroblock, so the origin-pinned
  -- exceptional branch of Definition 2.1(3) is unavailable to the fuzz.
  have hnonorigin : p ≠ Geometry.Position.origin := by
    rcases hexit with hupper | hlower
    · exact upperExitFamily_ne_origin hmargin hupper
    · exact lowerExitFamily_ne_origin hmargin hgap hlower
  exact not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace
    (mapsCleanlyTo_shapeAssembly R simulator shape hrepresented hclean)
    hnonorigin
    (hshape.no_target_neighbor_exitFamily hmargin hgap hexit) hproject

/-- **Whole-column endpoint for the flagpole-tail exit family.**  Same
statement for the two normalized locations of a first placement in the flagpole
macroblock. -/
theorem not_occupiedBlock_tailExitColumn_of_mapsCleanly
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 simulator =
      shapeAssembly shape)
    (hclean : R.MapsCleanly Blocks.SliceEmbedding.plane2In3 simulator)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : tailExitFamily top bottom p)
    {b : Geometry.Position 3}
    (hproject : Blocks.SliceEmbedding.plane2In3.project b = p) :
    ¬Blocks.OccupiedBlock scale simulator b :=
  not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace
    (mapsCleanlyTo_shapeAssembly R simulator shape hrepresented hclean)
    (tailExitFamily_ne_origin hmargin hexit)
    (hshape.no_target_neighbor_tailExitFamily hmargin hgap hexit) hproject

end ExitFamilies

section Packaged

variable {scale : ℕ+} {SimulatorLabel : Type*}
  (R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort SimulatorLabel)) (TileType 2 (GluePort Glue)))
  (simulator : RawAssembly 3 (GluePort SimulatorLabel))
  (shape : Shape) {top bottom : ℕ}

/-- **The three-dimensional Figure-7 endpoint.**  Let a three-dimensional
simulator map cleanly onto the plane and decode to a no-tail Figure-4 prefix
whose two arm backbones satisfy the separation margins.  Then no simulator
macroblock whose horizontal projection lies in any of the three forbidden
families — the two Figure-7 arm exits together with the separate condition-(2)
tail exit — is occupied: the drawn block at `z = 0` and both shadows at `z = ±1` alike,
and in fact at every macro-height, since heights `|z| ≥ 2` are already
eliminated by derived confinement.

This is the statement a three-dimensional capstone consumes, and it is strictly
stronger than its two-dimensional ancestor: the latter is the special case
`b = plane2In3.embed p` recovered in `not_occupiedBlock_figureSevenExit_embed`
below. -/
theorem not_occupiedBlock_figureSevenExit_of_mapsCleanly
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 simulator =
      shapeAssembly shape)
    (hclean : R.MapsCleanly Blocks.SliceEmbedding.plane2In3 simulator)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : FigureSevenExit top bottom p)
    {b : Geometry.Position 3}
    (hproject : Blocks.SliceEmbedding.plane2In3.project b = p) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  rcases hexit with hupper | hlower | htail
  · exact not_occupiedBlock_exitColumn_of_mapsCleanly R simulator shape
      hrepresented hclean hshape hmargin hgap (Or.inl hupper) hproject
  · exact not_occupiedBlock_exitColumn_of_mapsCleanly R simulator shape
      hrepresented hclean hshape hmargin hgap (Or.inr hlower) hproject
  · exact not_occupiedBlock_tailExitColumn_of_mapsCleanly R simulator shape
      hrepresented hclean hshape hmargin hgap htail hproject

end Packaged

section Productions

variable {scale : ℕ+} {SimulatorLabel : Type*} [DecidableEq SimulatorLabel]
  {simulatorSystem : System 3 SimulatorLabel}
  {R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort SimulatorLabel)) (TileType 2 (GluePort Glue))}

/-- **The three-dimensional forbidden replay column.**  In a simulation of the
planar temperature-two witness by a three-dimensional simulator, a producible
source state whose decoded image is a no-tail unequal-arm prefix cannot have an
occupied macroblock over any Figure-7 exit address, at any macro-height.

This is the contradiction the three-dimensional first-critical-event analysis
closes with: it no longer matters whether the replay endpoint landed in the
drawn plane or in one of its two legal shadows. -/
theorem forbiddenReplayColumn3
    (core : Simulation.ProductionCore R Blocks.SliceEmbedding.plane2In3
      simulatorSystem Witness.T18.system)
    {source : simulatorSystem.State}
    (hsource : simulatorSystem.Producible source)
    (shape : Shape) {top bottom : ℕ}
    (hrepresented : R.represented Blocks.SliceEmbedding.plane2In3 source.1 =
      shapeAssembly shape)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : FigureSevenExit top bottom p)
    {b : Geometry.Position 3}
    (hproject : Blocks.SliceEmbedding.plane2In3.project b = p)
    (hoccupied : Blocks.OccupiedBlock scale source.1 b) : False :=
  not_occupiedBlock_figureSevenExit_of_mapsCleanly R source.1 shape
    hrepresented (core.clean source hsource) hshape hmargin hgap hexit hproject
    hoccupied

end Productions

end ThreeD

end Negative

end Tile



end

-- source: Tile.Negative.ArmClassification
section

namespace Tile

namespace Negative

open ATAM

open Witness.T18

/-- A branch of backbone length `n` carries no upper arm repeat tile at column
`n + 1`.  This is the negative half of the classification: the frontier column
of a chosen backbone holds a finger turn or nothing at all, never another
repeat. -/
theorem Branch.topArmRepeat_not_at_succ_of_hasBackbone
    {branch : Branch} {n : ℕ} (hbackbone : branch.HasBackbone n) :
    topValue branch (point ((n : ℤ) + 1) 3) ≠ some .topArmRepeat := by
  intro hvalue
  rcases topArmRepeat_support hvalue with
    ⟨actual, hstage, _hrow, _hpositive, hle⟩
  have hactual : actual = n := by
    rcases hstage with rfl | rfl | rfl | rfl <;>
      simpa [Branch.HasBackbone] using hbackbone
  subst actual
  simp at hle

/-- Lower-track counterpart of `topArmRepeat_not_at_succ_of_hasBackbone`. -/
theorem Branch.bottomArmRepeat_not_at_succ_of_hasBackbone
    {branch : Branch} {n : ℕ} (hbackbone : branch.HasBackbone n) :
    bottomValue branch (point ((n : ℤ) + 1) (-3)) ≠
      some .bottomArmRepeat := by
  intro hvalue
  rcases bottomArmRepeat_support hvalue with
    ⟨actual, hstage, _hrow, _hpositive, hle⟩
  have hactual : actual = n := by
    rcases hstage with rfl | rfl | rfl | rfl <;>
      simpa [Branch.HasBackbone] using hbackbone
  subst actual
  simp at hle

/-- **Exact upper backbone from two adjacent arm cells.**  An upper arm repeat
tile at column `n`, together with the absence of an upper arm repeat tile at
column `n + 1`, forces the branch to have chosen backbone length exactly `n`.

The first hypothesis alone is strictly weaker: a branch with backbone `n + 5`
also shows a repeat tile at column `n`.  The second hypothesis is what closes
the gap, and it is a genuine non-occupancy observation rather than an occupancy
one. -/
theorem Branch.hasBackbone_of_topArmRepeat_of_succ_ne
    {branch : Branch} {n : ℕ}
    (hpresent : topValue branch (point (n : ℤ) 3) = some .topArmRepeat)
    (hsucc : topValue branch (point ((n : ℤ) + 1) 3) ≠ some .topArmRepeat) :
    branch.HasBackbone n := by
  rcases topArmRepeat_support hpresent with
    ⟨actual, hstage, _hrow, hpositive, hle⟩
  have hpositive' : (1 : ℤ) ≤ (n : ℤ) := by simpa using hpositive
  have hle' : (n : ℤ) ≤ (actual : ℤ) := by simpa using hle
  have hnotLong : ¬n < actual := by
    intro hlong
    apply hsucc
    have hnextPositive : (1 : ℤ) ≤ (n : ℤ) + 1 := by omega
    have hnextLe : (n : ℤ) + 1 ≤ (actual : ℤ) := by exact_mod_cast hlong
    have hnextNe : (n : ℤ) + 1 ≠ 0 := by omega
    have hnextArm : topArmValue actual (point ((n : ℤ) + 1) 3) =
        some .topArmRepeat := by
      simp [topArmValue, hnextPositive, hnextLe, hnextNe]
    have hnotTurn :
        point ((n : ℤ) + 1) 3 ≠ point ((actual : ℤ) + 1) 3 := by
      intro heq
      have hx := congrFun heq 0
      simp at hx
      omega
    rcases hstage with hstage | hstage | hstage | hstage
    all_goals rw [hstage]
    all_goals simp [topValue, hnextArm, hnotTurn]
  have hactual : actual = n := by omega
  subst actual
  rcases hstage with hstage | hstage | hstage | hstage <;>
    rw [hstage] <;> simp [Branch.HasBackbone]

/-- Lower-track counterpart of `hasBackbone_of_topArmRepeat_of_succ_ne`. -/
theorem Branch.hasBackbone_of_bottomArmRepeat_of_succ_ne
    {branch : Branch} {n : ℕ}
    (hpresent : bottomValue branch (point (n : ℤ) (-3)) =
      some .bottomArmRepeat)
    (hsucc : bottomValue branch (point ((n : ℤ) + 1) (-3)) ≠
      some .bottomArmRepeat) :
    branch.HasBackbone n := by
  rcases bottomArmRepeat_support hpresent with
    ⟨actual, hstage, _hrow, hpositive, hle⟩
  have hpositive' : (1 : ℤ) ≤ (n : ℤ) := by simpa using hpositive
  have hle' : (n : ℤ) ≤ (actual : ℤ) := by simpa using hle
  have hnotLong : ¬n < actual := by
    intro hlong
    apply hsucc
    have hnextPositive : (1 : ℤ) ≤ (n : ℤ) + 1 := by omega
    have hnextLe : (n : ℤ) + 1 ≤ (actual : ℤ) := by exact_mod_cast hlong
    have hnextNe : (n : ℤ) + 1 ≠ 0 := by omega
    have hnextArm : bottomArmValue actual (point ((n : ℤ) + 1) (-3)) =
        some .bottomArmRepeat := by
      simp [bottomArmValue, hnextPositive, hnextLe, hnextNe]
    have hnotTurn : point ((n : ℤ) + 1) (-3) ≠
        point ((actual : ℤ) + 1) (-3) := by
      intro heq
      have hx := congrFun heq 0
      simp at hx
      omega
    rcases hstage with hstage | hstage | hstage | hstage
    all_goals rw [hstage]
    all_goals simp [bottomValue, hnextArm, hnotTurn]
  have hactual : actual = n := by omega
  subst actual
  rcases hstage with hstage | hstage | hstage | hstage <;>
    rw [hstage] <;> simp [Branch.HasBackbone]

/-- A shape whose upper backbone has positive length `n` displays an upper arm
repeat tile at column `n`. -/
theorem Shape.roleAt_topArmRepeat_of_hasBackbone {shape : Shape} {n : ℕ}
    (hpositive : 1 ≤ n) (hbackbone : shape.top.HasBackbone n) :
    roleAt shape (point (n : ℤ) 3) = some .topArmRepeat :=
  roleAt_eq_some_of_topValue
    (Tile.Negative.Branch.topArmRepeat_at_of_hasBackbone hpositive hbackbone)

/-- The same shape displays no upper arm repeat tile one column further east. -/
theorem Shape.roleAt_succ_ne_topArmRepeat_of_hasBackbone {shape : Shape}
    {n : ℕ} (hbackbone : shape.top.HasBackbone n) :
    roleAt shape (point ((n : ℤ) + 1) 3) ≠ some .topArmRepeat := by
  intro hrole
  exact Tile.Negative.Branch.topArmRepeat_not_at_succ_of_hasBackbone hbackbone
    (topValue_eq_some_of_roleAt rfl hrole)

/-- Lower-track counterpart of `roleAt_topArmRepeat_of_hasBackbone`. -/
theorem Shape.roleAt_bottomArmRepeat_of_hasBackbone {shape : Shape} {n : ℕ}
    (hpositive : 1 ≤ n) (hbackbone : shape.bottom.HasBackbone n) :
    roleAt shape (point (n : ℤ) (-3)) = some .bottomArmRepeat :=
  roleAt_eq_some_of_bottomValue
    (Tile.Negative.Branch.bottomArmRepeat_at_of_hasBackbone hpositive hbackbone)

/-- Lower-track counterpart of
`roleAt_succ_ne_topArmRepeat_of_hasBackbone`. -/
theorem Shape.roleAt_succ_ne_bottomArmRepeat_of_hasBackbone {shape : Shape}
    {n : ℕ} (hbackbone : shape.bottom.HasBackbone n) :
    roleAt shape (point ((n : ℤ) + 1) (-3)) ≠ some .bottomArmRepeat := by
  intro hrole
  exact Tile.Negative.Branch.bottomArmRepeat_not_at_succ_of_hasBackbone
    hbackbone (bottomValue_eq_some_of_roleAt rfl hrole)

/-- **Exact upper backbone of a shape** from an arm repeat tile at column `n`
and its absence at column `n + 1`. -/
theorem Shape.topBackbone_of_roleAt_armRepeat_of_succ_ne {shape : Shape}
    {n : ℕ} (hpresent : roleAt shape (point (n : ℤ) 3) = some .topArmRepeat)
    (hsucc : roleAt shape (point ((n : ℤ) + 1) 3) ≠ some .topArmRepeat) :
    shape.top.HasBackbone n := by
  refine Branch.hasBackbone_of_topArmRepeat_of_succ_ne
    (topValue_eq_some_of_roleAt rfl hpresent) ?_
  intro hvalue
  exact hsucc (roleAt_eq_some_of_topValue hvalue)

/-- **Exact lower backbone of a shape**, the mirror statement. -/
theorem Shape.bottomBackbone_of_roleAt_armRepeat_of_succ_ne {shape : Shape}
    {n : ℕ}
    (hpresent : roleAt shape (point (n : ℤ) (-3)) = some .bottomArmRepeat)
    (hsucc : roleAt shape (point ((n : ℤ) + 1) (-3)) ≠
      some .bottomArmRepeat) :
    shape.bottom.HasBackbone n := by
  refine Branch.hasBackbone_of_bottomArmRepeat_of_succ_ne
    (bottomValue_eq_some_of_roleAt rfl hpresent) ?_
  intro hvalue
  exact hsucc (roleAt_eq_some_of_bottomValue hvalue)

/-- Two normal forms whose raw assemblies carry the same value at a pair of
coordinates already agree there at the level of roles.  The eighteen-row tile
table is injective, so a raw tile record determines its role name; this is what
lets the coordinate observations above be transported across an equality of
decoded assemblies, including across the horizontal displacement introduced by
the splice. -/
theorem roleAt_eq_of_shapeAssembly_eq {first second : Shape}
    {q q' : Geometry.Position 2}
    (heq : shapeAssembly first q = shapeAssembly second q') :
    roleAt first q = roleAt second q' := by
  have hmap : (roleAt first q).map tile = (roleAt second q').map tile := heq
  cases hfirst : roleAt first q with
  | none =>
      cases hsecond : roleAt second q' with
      | none => rfl
      | some role =>
          rw [hfirst, hsecond] at hmap
          simp at hmap
  | some roleFirst =>
      cases hsecond : roleAt second q' with
      | none =>
          rw [hfirst, hsecond] at hmap
          simp at hmap
      | some roleSecond =>
          rw [hfirst, hsecond] at hmap
          simp only [Option.map_some, Option.some.injEq] at hmap
          rw [tile_injective hmap]

namespace Figure4PrefixGeometry

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 2 PortState} {shape : Shape}

end Figure4PrefixGeometry

namespace Figure4PrefixGeometry

section Representation

variable {Label : Type*} {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ}
  {law : Model.InteractionLaw (GluePort Label)}
  {prefixAssembly : RawAssembly 2 (GluePort Label)} {shape : Shape}

end Representation

section Margins

variable {PortState : Type*} {scale : ℕ+} {repeats short : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 2 PortState} {shape : Shape}

end Margins

end Figure4PrefixGeometry

section Classification

variable {Label : Type*} {scale : ℕ+} {repeats short : ℕ} {cut delta : ℤ}
  {law : Model.InteractionLaw (GluePort Label)}
  {before hybrid finish : RawAssembly 2 (GluePort Label)}
  {shape target : Shape}
  {R : Blocks.Representation 2 2 scale
    (TileType 2 (GluePort Label)) (TileType 2 (GluePort Glue))}

end Classification

end Negative

end Tile



end

-- source: Tile.Negative.ThreeD.DoubleWindow
section

namespace Tile

namespace Negative

namespace ThreeD

open Witness.T18

namespace Figure4PrefixGeometry3

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 3 PortState} {shape : Shape}

/-- The two translated windows carry exactly the same component colour on the
real six-block critical region. -/
theorem descriptors_agree_atCritical3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale ((repeats : ℤ) + 1) p) :
    context.firstDescriptor3.toWindow p =
      context.secondDescriptor3.toWindow p := by
  rw [context.firstDescriptor3_atCritical hp,
    context.secondDescriptor3_atCritical hp]

/-- Every old positive bond incident to the real critical region is constant
for the first Figure-5 window.  Route-level form consumed by the endpoint
replay proof. -/
theorem firstDescriptor3_bond_constant_from_critical
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {inside outside : Geometry.Position 3}
    (hinside : InCriticalBox3 scale ((repeats : ℤ) + 1) inside)
    (hbonded : ATAM.Bonded law assembly inside outside) :
    context.firstDescriptor3.toWindow inside =
      context.firstDescriptor3.toWindow outside := by
  have houtsideOccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale outside) := by
    rcases hbonded with ⟨face, hcell, hneighbor, hpositive⟩
    simpa only [hneighbor] using
      (occupiedBlock_neighbor_of_positiveBond3 scale hpositive)
  exact window_compatible_from_critical3 context cut context.firstDescriptor3
    context.cut_le_repeats_sub_two
    (fun {_p} hp => context.firstDescriptor3_atCritical hp)
    (fun {_p} hrow => context.firstDescriptor3_offRow hrow)
    hinside hbonded houtsideOccupied

/-- The translated Figure-5 window has the same route-level bond constancy at
the shared real critical region. -/
theorem secondDescriptor3_bond_constant_from_critical
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {inside outside : Geometry.Position 3}
    (hinside : InCriticalBox3 scale ((repeats : ℤ) + 1) inside)
    (hbonded : ATAM.Bonded law assembly inside outside) :
    context.secondDescriptor3.toWindow inside =
      context.secondDescriptor3.toWindow outside := by
  have houtsideOccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale outside) := by
    rcases hbonded with ⟨face, hcell, hneighbor, hpositive⟩
    simpa only [hneighbor] using
      (occupiedBlock_neighbor_of_positiveBond3 scale hpositive)
  exact window_compatible_from_critical3 context (cut + delta)
    context.secondDescriptor3 context.cut_east
    (fun {_p} hp => context.secondDescriptor3_atCritical hp)
    (fun {_p} hrow => context.secondDescriptor3_offRow hrow)
    hinside hbonded houtsideOccupied

/-- A grid neighbour of a first-event cell is at least as far east as the
translated cutting plane.  The bound is read off the macro-column range of the
replay region, which is height-blind, so the `z = ±1` shadows of the region
are covered by the same computation. -/
theorem physical_x_lower_of_neighbor_replayRegion3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {parent child : Geometry.Position 3}
    (hchild : InCriticalReplayRegion3 scale ((repeats : ℤ) + 1) child)
    (hadjacent : Geometry.Adjacent parent child) :
    Blocks.scaleInt scale * (cut + delta) ≤ parent 0 := by
  have hchildX := (blockColumn_bounds_of_inCriticalReplayRegion3 hchild).1
  have hparentClose : Blocks.blockIndex scale child 0 - 1 ≤
      Blocks.blockIndex scale parent 0 := by
    rcases Blocks.blockIndex_eq_or_adjacent_of_adjacent scale hadjacent with
        hequal | ⟨⟨axis, sign⟩, hstep⟩
    · have hx := congrFun hequal 0
      omega
    · have hx := congrFun hstep 0
      fin_cases axis <;> cases sign <;>
        simp [Geometry.Position.translate, Geometry.Direction.step,
          Geometry.AxisSign.coefficient] at hx <;>
        omega
  have hblock : cut + delta ≤ Blocks.blockIndex scale parent 0 := by
    have := context.cut_east
    omega
  have hphysical := (Blocks.coordinate_bounds_of_blockIndex_eq scale parent 0
    (Blocks.blockIndex scale parent 0) rfl).1
  exact (Int.mul_le_mul_of_nonneg_left hblock
    (Blocks.scaleInt_pos scale).le).trans hphysical

/-- Every occupied old neighbour of a first-event cell receives the same side
from the two translated windows.  Override membership forces the neighbour
into the shared real tower; outside all overrides, the two southeast slabs
agree by the east-of-cut bound. -/
theorem descriptors_agree_at_occupied_neighbor3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {parent child : Geometry.Position 3}
    (hchild : InCriticalReplayRegion3 scale ((repeats : ℤ) + 1) child)
    (hparent : parent ∈ assembly.support)
    (hadjacent : Geometry.Adjacent parent child) :
    context.firstDescriptor3.toWindow parent =
      context.secondDescriptor3.toWindow parent := by
  have hoccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale parent) :=
    (Blocks.occupiedBlock_iff_exists_physical assembly
      (Blocks.blockIndex scale parent)).mpr
      ⟨parent, (Blocks.mem_cells_iff scale
        (Blocks.blockIndex scale parent) parent).mpr rfl, hparent⟩
  by_cases hfirst : context.firstDescriptor3.IsOverride parent
  · exact context.descriptors_agree_atCritical3
      (context.criticalBox_of_firstOverride_of_occupied3
        (by simpa [firstDescriptor3] using hfirst) hoccupied)
  · by_cases hsecond : context.secondDescriptor3.IsOverride parent
    · exact context.descriptors_agree_atCritical3
        (context.criticalBox_of_secondOverride_of_occupied3 hsecond hoccupied)
    · rw [context.firstDescriptor3.toWindow_outside hfirst,
        context.secondDescriptor3.toWindow_outside hsecond,
        context.firstDescriptor3_complement,
        context.secondDescriptor3_complement,
        congrFun context.firstDescriptor3_base parent,
        congrFun context.secondDescriptor3_base parent]
      have hx : Blocks.scaleInt scale * (cut + delta) ≤ parent 0 :=
        physical_x_lower_of_neighbor_replayRegion3 context hchild hadjacent
      have hcut : cut ≤ cut + delta := by
        have := context.gap
        omega
      have hfirstX : Blocks.scaleInt scale * cut ≤ parent 0 :=
        (Int.mul_le_mul_of_nonneg_left hcut
          (Blocks.scaleInt_pos scale).le).trans hx
      by_cases hy : parent 1 < 0 <;>
        simp [southeastBase3, hy, hx, hfirstX]

end Figure4PrefixGeometry3

namespace Figure4PrefixGeometry3

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 3 PortState} {shape : Shape}

/-- Changing the dummy-box displacement does not change the first window on the
flat carrier.  Each of the five cross blocks is covered by the same macro-row
argument; the two shadow blocks need no separate case, because
`InArmCross.row_bounds` bounds the row of all five. -/
theorem firstDescriptors_agreeOn_flatArmFaces3
    {otherDelta : ℤ}
    (first : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (second : Figure4PrefixGeometry3 scale repeats cut otherDelta law assembly
      shape)
    {face : Geometry.Face 3} (hface : face ∈ flatArmFaces3 scale cut) :
    first.firstDescriptor3.toWindow face.cell =
        second.firstDescriptor3.toWindow face.cell ∧
      first.firstDescriptor3.toWindow face.neighbor =
        second.firstDescriptor3.toWindow face.neighbor := by
  have hcross :=
    (mem_flatArmFaces3_iff_coordinates scale cut face).mp hface |>.2.2
  have hrows := hcross.row_bounds
  have hcellRow : Blocks.blockIndex scale face.cell 1 ≠ 0 := by omega
  have hneighborRowEq := flatArmFace3_neighbor_blockRow_eq scale cut hface
  have hneighborRow : Blocks.blockIndex scale face.neighbor 1 ≠ 0 := by
    rw [hneighborRowEq]
    exact hcellRow
  constructor
  · rw [first.firstDescriptor3_offRow hcellRow,
      second.firstDescriptor3_offRow hcellRow]
  · rw [first.firstDescriptor3_offRow hneighborRow,
      second.firstDescriptor3_offRow hneighborRow]

/-- A first descriptor based at the translated cut and the pair-specific second
descriptor agree on that cut's flat carrier.  Same five-block argument as
above, transported to the translated cut. -/
theorem firstSecondDescriptors_agreeOn_flatArmFaces3
    {candidateDelta : ℤ}
    (candidate : Figure4PrefixGeometry3 scale repeats (cut + delta)
      candidateDelta law assembly shape)
    (pair : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {face : Geometry.Face 3}
    (hface : face ∈ flatArmFaces3 scale (cut + delta)) :
    candidate.firstDescriptor3.toWindow face.cell =
        pair.secondDescriptor3.toWindow face.cell ∧
      candidate.firstDescriptor3.toWindow face.neighbor =
        pair.secondDescriptor3.toWindow face.neighbor := by
  have hcross :=
    (mem_flatArmFaces3_iff_coordinates scale (cut + delta) face).mp hface |>.2.2
  have hrows := hcross.row_bounds
  have hcellRow : Blocks.blockIndex scale face.cell 1 ≠ 0 := by omega
  have hneighborRowEq :=
    flatArmFace3_neighbor_blockRow_eq scale (cut + delta) hface
  have hneighborRow : Blocks.blockIndex scale face.neighbor 1 ≠ 0 := by
    rw [hneighborRowEq]
    exact hcellRow
  constructor
  · rw [candidate.firstDescriptor3_offRow hcellRow,
      pair.secondDescriptor3_offRow hcellRow]
  · rw [candidate.firstDescriptor3_offRow hneighborRow,
      pair.secondDescriptor3_offRow hneighborRow]

/-- The first-window bond movie is independent of the auxiliary dummy-box gap.
Confinement turns the pointwise carrier equality above into equality of the
complete chronological movies, via the dimension-generic congruence lemma. -/
theorem firstBondMovie_eq_of_deltas3
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 3 Label}
    {otherDelta : ℤ} {final : S.State}
    (first : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (second : Figure4PrefixGeometry3 scale repeats cut otherDelta
      S.glue.interactionLaw final.1 shape)
    (placements : List S.Placement) :
    Movies.bondMovieOf S.glue final.1 first.firstDescriptor3.toWindow
        placements =
      Movies.bondMovieOf S.glue final.1 second.firstDescriptor3.toWindow
        placements := by
  apply bondMovieOf_eq_of_boundaryBondsConfined_of_agreeOn S.glue final.1
    first.firstDescriptor3.toWindow second.firstDescriptor3.toWindow
    (flatArmFaces3 scale cut) placements first.firstBoundaryBondsConfined3
    second.firstBoundaryBondsConfined3
  intro face hface
  exact firstDescriptors_agreeOn_flatArmFaces3 first second hface

/-- At the translated cut, a fixed-gap candidate first movie equals the
pair-specific second movie. -/
theorem firstBondMovie_eq_secondBondMovie3
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 3 Label}
    {candidateDelta : ℤ} {final : S.State}
    (candidate : Figure4PrefixGeometry3 scale repeats (cut + delta)
      candidateDelta S.glue.interactionLaw final.1 shape)
    (pair : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (placements : List S.Placement) :
    Movies.bondMovieOf S.glue final.1 candidate.firstDescriptor3.toWindow
        placements =
      Movies.bondMovieOf S.glue final.1 pair.secondDescriptor3.toWindow
        placements := by
  apply bondMovieOf_eq_of_boundaryBondsConfined_of_agreeOn S.glue final.1
    candidate.firstDescriptor3.toWindow pair.secondDescriptor3.toWindow
    (flatArmFaces3 scale (cut + delta)) placements
    candidate.firstBoundaryBondsConfined3 pair.secondBoundaryBondsConfined3
  intro face hface
  exact firstSecondDescriptors_agreeOn_flatArmFaces3 candidate pair hface

end Figure4PrefixGeometry3

/-- Boundary-bond confinement implies event-level movie confinement in three
dimensions. -/
theorem movieConfined3_of_boundaryBondsConfined
    {Label : Type*} [DecidableEq Label]
    (scale : ℕ+) (cut : ℤ) (glue : ATAM.GluePhysics Label)
    (final : ATAM.RawAssembly 3 (ATAM.GluePort Label))
    (window : Geometry.Window 3) {S : ATAM.System 3 Label}
    (placements : List S.Placement)
    (hconfined : BoundaryBondsConfined glue.interactionLaw final window
      (flatArmFaces3 scale cut)) :
    MovieConfined3 scale cut
      (Movies.bondMovieOf glue final window placements) := by
  intro batch hbatch event hevent
  rcases (Movies.mem_bondMovieOf_iff glue final window placements batch).mp
      hbatch with ⟨placement, _hplacement, hplacementBatch⟩
  have heventData := Movies.event_of_bondBatchOf_eq_some glue final window
    hplacementBatch hevent
  exact hconfined event.face
    (Movies.mem_eventsOf_boundary window placement.position placement.tile
      heventData.1)
    ((Movies.eventuallyBonded_iff glue final event).mp heventData.2).1

namespace UniformDoubleWindow3

/-- The two confinement fields provide the exact event-level hypotheses used by
repeated-signature injectivity.  This is where the obligation stated by
`ThreeD/FlatMovie.lean` is finally paid. -/
theorem movieConfined3
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 3 Label}
    {scale : ℕ+} {cut delta : ℤ} {final : S.State}
    (certificate : UniformDoubleWindow3 S scale cut delta final)
    (placements : List S.Placement) :
    MovieConfined3 scale cut
        (Movies.bondMovieOf S.glue final.1 certificate.descriptor.toWindow
          placements) ∧
      MovieConfined3 scale (cut + delta)
        (Movies.bondMovieOf S.glue final.1
          (certificate.descriptor.translate
            (Blocks.scaleVector scale ![delta, 0, 0])).toWindow
          placements) :=
  ⟨movieConfined3_of_boundaryBondsConfined scale cut S.glue final.1
      certificate.descriptor.toWindow placements certificate.first_confined,
    movieConfined3_of_boundaryBondsConfined scale (cut + delta) S.glue final.1
      (certificate.descriptor.translate
        (Blocks.scaleVector scale ![delta, 0, 0])).toWindow placements
      certificate.second_confined⟩

/-- Exact normalized bond-movie equality splices the two shores of the same
critical-prefix run into a new producible hybrid.  The splice itself is the
dimension-generic `Movies.finiteBondWindowSplice`; nothing about it is
re-proved at dimension three. -/
theorem splice_of_bondMovie_eq3
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 3 Label}
    {scale : ℕ+} {cut delta : ℤ} {final : S.State}
    (certificate : UniformDoubleWindow3 S scale cut delta final)
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final)
    (hmovie : Movies.bondMovieOf S.glue final.1
        certificate.descriptor.toWindow placements =
      Movies.translate
        (-Blocks.scaleVector scale ![delta, 0, 0])
        (Movies.bondMovieOf S.glue final.1
          (certificate.descriptor.translate
            (Blocks.scaleVector scale ![delta, 0, 0])).toWindow
          placements)) :
    ∃ finish : S.State,
      S.FiniteProduces S.seedState finish ∧
        finish.1 = Movies.hybridRaw certificate.descriptor.toWindow
          (Blocks.scaleVector scale ![delta, 0, 0]) final.1 final.1 := by
  have hseedSecond : S.seed.support ⊆
      (certificate.descriptor.toWindow.translate
        (Blocks.scaleVector scale ![delta, 0, 0])).shore false := by
    simpa only [Geometry.Window.FiniteOverride.toWindow_translate] using
      certificate.seed_second
  have hseedBondSecond : Movies.SeedBondClear S final
      (certificate.descriptor.toWindow.translate
        (Blocks.scaleVector scale ![delta, 0, 0])) := by
    simpa only [Geometry.Window.FiniteOverride.toWindow_translate] using
      certificate.seedBond_second
  apply Movies.finiteBondWindowSplice S certificate.descriptor.toWindow
    (Blocks.scaleVector scale ![delta, 0, 0]) run run
    certificate.seed_first hseedSecond certificate.seedBond_first
    hseedBondSecond
  simpa [Movies.normalizedBondMovie,
    Geometry.Window.FiniteOverride.toWindow_translate] using hmovie

/-- Equality of the finite flat signatures is already sufficient for the
splice: the confinement certificate makes the `10 m²` signature coding
injective on these genuine bond movies.  This is the three-dimensional entry
point consumed by the pigeonhole selection of `ThreeD/FiniteAlphabet.lean`. -/
theorem splice_of_flatMovieSignature_eq3
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 3 Label}
    {scale : ℕ+} {cut delta : ℤ} {final : S.State}
    (certificate : UniformDoubleWindow3 S scale cut delta final)
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements final)
    (hsignature : flatMovieSignature3 scale cut
        (Movies.bondMovieOf S.glue final.1
          certificate.descriptor.toWindow placements) =
      flatMovieSignature3 scale (cut + delta)
        (Movies.bondMovieOf S.glue final.1
          (certificate.descriptor.translate
            (Blocks.scaleVector scale ![delta, 0, 0])).toWindow
          placements)) :
    ∃ finish : S.State,
      S.FiniteProduces S.seedState finish ∧
        finish.1 = Movies.hybridRaw certificate.descriptor.toWindow
          (Blocks.scaleVector scale ![delta, 0, 0]) final.1 final.1 := by
  rcases certificate.movieConfined3 placements with ⟨hfirst, hsecond⟩
  apply certificate.splice_of_bondMovie_eq3 run
  exact flatMovieSignature3_eq_implies_translated_bondMovie_eq scale cut delta
    S.glue run run certificate.descriptor.toWindow
    (certificate.descriptor.translate
      (Blocks.scaleVector scale ![delta, 0, 0])).toWindow
    hfirst hsecond hsignature

end UniformDoubleWindow3

end ThreeD

end Negative

end Tile



end

-- source: Tile.Negative.ThreeD.PathReplay
section

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

open Witness.T18

/-- Normalizing by a horizontal, scale-aligned displacement preserves the
macroblock row exactly.  The pumping displacement `![delta, 0, 0]` moves
neither the macro-row nor the macro-height, so this single lemma covers all
three shells at once — the reason the arm-row invariant survives the transport
in three dimensions for exactly the planar reason. -/
theorem blockRow_normalize_horizontal3 (scale : ℕ+) (delta : ℤ)
    (p : Geometry.Position 3) :
    Blocks.blockIndex scale
        (Movies.normalizePosition
          (Blocks.scaleVector scale ![delta, 0, 0]) p) 1 =
      Blocks.blockIndex scale p 1 := by
  unfold Movies.normalizePosition
  rw [Blocks.blockIndex_translate_neg_scale]
  simp

/-- Every vertex of a walk in the restricted graph is a region cell.  The
induction is on the walk and reads no coordinate, so it is insensitive to the
region having grown from two blocks to six. -/
theorem criticalBoxWalk_support3
    {PortState : Type*} {scale : ℕ+} {column : ℤ}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 3 PortState} {first last : Geometry.Position 3}
    (walk : (criticalBoxBindingGraph3 scale column law assembly).Walk first last)
    (hfirst : InCriticalBox3 scale column first) :
    ∀ p ∈ walk.support, InCriticalBox3 scale column p := by
  induction walk with
  | nil => simpa using hfirst
  | @cons first second last hedge rest ih =>
      intro p hp
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hedge.1
      · exact ih hedge.2.1 p hp

/-- A walk of the post-event binding graph that avoids the fresh cell is
already a walk of the pre-event binding graph.  This is the freshness engine:
it converts "the connection exists after the placement and does not use it"
into "the connection existed before", which contradicts minimality of the
critical step. -/
theorem oldRestrictedPath_of_walk_away3
    {PortState : Type*} {law : Model.InteractionLaw PortState}
    {before after : RawAssembly 3 PortState} {child : Geometry.Position 3}
    {tile : TileType 3 PortState} {region : Set (Geometry.Position 3)}
    {first last : Geometry.Position 3}
    (walk : (bindingGraph law after).Walk first last)
    (hafter : after = before.place child tile)
    (hregion : ∀ p ∈ walk.support, p ∈ region)
    (haway : child ∉ walk.support) :
    Relation.ReflTransGen
      (Geometry.RestrictedEdge (Bonded law before) region) first last := by
  subst after
  induction walk with
  | nil => exact Relation.ReflTransGen.refl
  | @cons first second last hbond rest ih =>
      have hfirstRegion : first ∈ region := hregion first (by simp)
      have hsecondRegion : second ∈ region := hregion second (by simp)
      have hfirstAway : first ≠ child := by
        intro heq
        apply haway
        simp [heq]
      have hsecondAway : second ≠ child := by
        intro heq
        apply haway
        simp only [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem first
          (by simpa [heq] using rest.start_mem_support)
      have hrestRegion : ∀ p ∈ rest.support, p ∈ region := by
        intro p hp
        exact hregion p (by simp [hp])
      have hrestAway : child ∉ rest.support := by
        intro hp
        exact haway (by simp [hp])
      have hold : Bonded law before first second :=
        hbond.of_place_of_away hfirstAway hsecondAway
      exact (Relation.ReflTransGen.single
        ⟨hfirstRegion, hsecondRegion, hold⟩).trans
          (ih hrestRegion hrestAway)

/-- Coordinatewise reading of a north/south port step: the macro-column and the macro
-height of the external partner equal those of the region cell, and its macro
-row is displaced by the sign coefficient.

The macro-height clause is the three-dimensional content: a port out of a
`z = ±1` shadow lands in the collar *at the same shadow height*, which is why
the eighteen-block collar has to be height-closed. -/
theorem portNeighbor_coords3 {scale : ℕ+} {sign : Geometry.AxisSign}
    {cell neighbor : Geometry.Position 3}
    (hblock : Blocks.blockIndex scale neighbor =
      Geometry.Position.translate ![0, sign.coefficient, 0]
        (Blocks.blockIndex scale cell)) :
    Blocks.blockIndex scale neighbor 0 = Blocks.blockIndex scale cell 0 ∧
      Blocks.blockIndex scale neighbor 1 =
        sign.coefficient + Blocks.blockIndex scale cell 1 ∧
        Blocks.blockIndex scale neighbor 2 =
          Blocks.blockIndex scale cell 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hblock] <;>
    simp [Geometry.Position.translate]

/-- The external endpoint of a port bond lies in the eighteen-block collar.
Its macro-column is one of the two critical ones, its macro-row is `±1`, and —
new in three dimensions — its macro-height is inherited unchanged from the
region cell, hence still clean-legal. -/
theorem neighbor_inCriticalCollar3_of_port
    {scale : ℕ+} {column : ℤ} {sign : Geometry.AxisSign}
    {cell neighbor : Geometry.Position 3}
    (hcell : InCriticalBox3 scale column cell)
    (hblock : Blocks.blockIndex scale neighbor =
      Geometry.Position.translate ![0, sign.coefficient, 0]
        (Blocks.blockIndex scale cell)) :
    InCriticalCollar3 scale column neighbor := by
  obtain ⟨hx, hy, hz⟩ := portNeighbor_coords3 hblock
  obtain ⟨hcolumn, hrow, hlow, hhigh⟩ :=
    (inCriticalBox3_iff_coords scale column cell).mp hcell
  have hsign : sign.coefficient = 1 ∨ sign.coefficient = -1 := by
    cases sign <;> simp [Geometry.AxisSign.coefficient]
  rw [inCriticalCollar3_iff_coords]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- A port partner is never itself a region cell: the region has macro-row `0`
throughout and the partner has macro-row `±1`.  Stated as a disequality of
lattice cells, the form the loop-erasure step consumes. -/
theorem portNeighbor_ne_box3
    {scale : ℕ+} {column : ℤ} {sign : Geometry.AxisSign}
    {cell neighbor p : Geometry.Position 3}
    (hcell : InCriticalBox3 scale column cell)
    (hblock : Blocks.blockIndex scale neighbor =
      Geometry.Position.translate ![0, sign.coefficient, 0]
        (Blocks.blockIndex scale cell))
    (hp : InCriticalBox3 scale column p) : neighbor ≠ p := by
  intro heq
  obtain ⟨-, hy, -⟩ := portNeighbor_coords3 hblock
  have hcellRow : Blocks.blockIndex scale cell 1 = 0 := hcell.blockRow_eq_zero
  have hpRow : Blocks.blockIndex scale p 1 = 0 := hp.blockRow_eq_zero
  have hsign : sign.coefficient = 1 ∨ sign.coefficient = -1 := by
    cases sign <;> simp [Geometry.AxisSign.coefficient]
  rw [heq] at hy
  omega

/-- The north and south port partners are distinct: their macro-rows are `1`
and `-1`.  The macro-heights play no part, so a north partner in the upper
shadow and a south partner in the lower shadow are separated by the same
argument as two partners in the drawn plane. -/
theorem oppositePortNeighbors_ne3
    {scale : ℕ+} {column : ℤ}
    {northCell northNeighbor southCell southNeighbor : Geometry.Position 3}
    (hnorthCell : InCriticalBox3 scale column northCell)
    (hnorthBlock : Blocks.blockIndex scale northNeighbor =
      Geometry.Position.translate
        ![0, Geometry.AxisSign.positive.coefficient, 0]
        (Blocks.blockIndex scale northCell))
    (hsouthCell : InCriticalBox3 scale column southCell)
    (hsouthBlock : Blocks.blockIndex scale southNeighbor =
      Geometry.Position.translate
        ![0, Geometry.AxisSign.negative.coefficient, 0]
        (Blocks.blockIndex scale southCell)) :
    northNeighbor ≠ southNeighbor := by
  intro heq
  obtain ⟨-, hnorthRow, -⟩ := portNeighbor_coords3 hnorthBlock
  obtain ⟨-, hsouthRow, -⟩ := portNeighbor_coords3 hsouthBlock
  have hnorthZero : Blocks.blockIndex scale northCell 1 = 0 :=
    hnorthCell.blockRow_eq_zero
  have hsouthZero : Blocks.blockIndex scale southCell 1 = 0 :=
    hsouthCell.blockRow_eq_zero
  rw [heq] at hnorthRow
  simp [Geometry.AxisSign.coefficient] at hnorthRow hsouthRow
  omega

namespace CriticalReplayAnchor3

variable {Label : Type*} [DecidableEq Label]
  {S : System 3 Label} {scale : ℕ+} {column : ℤ}
  {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {data : CriticalStepData3 S scale column before placement enabled}
  {window : Geometry.Window 3} {translation : Geometry.Position 3}

/-- Abstract shift lemma.  Agreement of the two windows at the old parent
chooses a retained copy; the two directional vacancy facts make the
corresponding critical coordinate fresh. -/
theorem exists_of_parent_agreement
    (hparentAgreement : window data.parent =
      (window.translate translation) data.parent)
    (hforward : Configuration.Vacant before.1
      (Geometry.Position.translate translation placement.position))
    (hbackward : Configuration.Vacant before.1
      (Movies.normalizePosition translation placement.position)) :
    Nonempty (CriticalReplayAnchor3 data window translation) := by
  cases hparent : window data.parent with
  | false => exact ⟨leftOfForwardVacant hparent hforward⟩
  | true =>
      have hsecond : (window.translate translation) data.parent = true := by
        rw [← hparentAgreement]
        exact hparent
      exact ⟨rightOfBackwardVacant hsecond hbackward⟩

/-- The recorded parent really carries a tile in the prefix. -/
theorem exists_parentTile :
    ∃ parentTile, before.1 data.parent = some parentTile := by
  cases hparent : before.1 data.parent with
  | none => exact (data.parent_mem hparent).elim
  | some parentTile => exact ⟨parentTile, rfl⟩

/-- The single positive step from the retained old parent to the critical tile.
This is the step temperature one certifies, and it is read off `before` plus
the recorded bond, never off the post-event assembly's other neighbours. -/
theorem sourceRoute {parentTile : TileType 3 (GluePort Label)}
    (hparent : before.1 data.parent = some parentTile) :
    PositiveRouteStep S.glue.interactionLaw
      (data.parent, parentTile) (placement.position, placement.tile) := by
  have hparentAfter : data.after.1 data.parent = some parentTile := by
    rw [CriticalStepData3.after, S.attachState_val]
    exact (Configuration.place_of_ne before.1 placement.tile
      data.parent_ne_child).trans hparent
  have hchildAfter : data.after.1 placement.position = some placement.tile := by
    rw [CriticalStepData3.after, S.attachState_val]
    exact Configuration.place_same before.1 placement.position placement.tile
  exact PositiveRouteStep.of_bonded hparentAfter hchildAfter data.parent_bond

/-- **Temperature one replays the critical tile from either certified retained
parent.**  The returned history contains exactly one new placement, and the
theorem never assumes that the endpoint already exists — the vacancy premise it
consumes is stored in the anchor and speaks about the hybrid. -/
theorem replay
    (anchor : CriticalReplayAnchor3 data window translation)
    (htemperature : S.TemperatureOne) (hybrid : S.State)
    (hhybrid : hybrid.1 =
      Movies.hybridRaw window translation before.1 before.1) :
    ∃ next : S.State,
      S.FiniteProduces hybrid next ∧
        next.1 anchor.childPosition = some placement.tile ∧
          next.1 = hybrid.1.place anchor.childPosition placement.tile := by
  rcases exists_parentTile (data := data) with ⟨parentTile, hparent⟩
  have hroute := sourceRoute (data := data) hparent
  cases anchor with
  | left hparentSide hsourceVacant =>
      have hparentHybrid : hybrid.1 data.parent = some parentTile := by
        rw [hhybrid, Movies.hybridRaw_of_false _ _ _ _ hparentSide]
        exact hparent
      have hchildVacant :
          Configuration.Vacant hybrid.1 placement.position := by
        rw [hhybrid]
        exact hsourceVacant
      have hattach : S.CanAttach hybrid placement.position placement.tile :=
        System.CanAttach.of_positiveRouteStep S htemperature hybrid
          hparentHybrid enabled.1 hchildVacant hroute
      let next := S.attachState hybrid placement.position placement.tile hattach
      refine ⟨next, Relation.ReflTransGen.single
        (S.canAttach_oneStep hybrid _ _ hattach), ?_, ?_⟩
      · simp [childPosition, next]
      · simp [childPosition, next]
  | right hparentSide hsourceVacant =>
      have hparentNormalized :
          window (Movies.normalizePosition translation data.parent) = true := by
        simpa [Geometry.Window.translate, Movies.normalizePosition,
          Geometry.Position.translate, sub_eq_add_neg, add_comm] using
          hparentSide
      have hparentHybrid : hybrid.1
          (Movies.normalizePosition translation data.parent) =
            some parentTile := by
        rw [hhybrid, Movies.hybridRaw_of_true _ _ _ _ hparentNormalized]
        simpa [Movies.normalizePosition] using
          (Configuration.translate_apply (-translation) before.1
            data.parent).trans hparent
      have hchildVacant : Configuration.Vacant hybrid.1
          (Movies.normalizePosition translation placement.position) := by
        rw [hhybrid]
        exact hsourceVacant
      have htranslatedRoute : PositiveRouteStep S.glue.interactionLaw
          (Movies.normalizePosition translation data.parent, parentTile)
          (Movies.normalizePosition translation placement.position,
            placement.tile) := by
        simpa [Movies.normalizePosition] using hroute.translate (-translation)
      have hattach : S.CanAttach hybrid
          (Movies.normalizePosition translation placement.position)
          placement.tile :=
        System.CanAttach.of_positiveRouteStep S htemperature hybrid
          hparentHybrid enabled.1 hchildVacant htranslatedRoute
      let next := S.attachState hybrid
        (Movies.normalizePosition translation placement.position)
        placement.tile hattach
      refine ⟨next, Relation.ReflTransGen.single
        (S.canAttach_oneStep hybrid _ _ hattach), ?_, ?_⟩
      · simp [childPosition, next]
      · simp [childPosition, next]

end CriticalReplayAnchor3

namespace CriticalPortRoute3

variable {Label : Type*} [DecidableEq Label]
  {S : System 3 Label} {scale : ℕ+} {column : ℤ}
  {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {data : CriticalStepData3 S scale column before placement enabled}

theorem northward_isPath (route : CriticalPortRoute3 data) :
    route.northward.IsPath :=
  (route.route_isPath.takeUntil route.child_mem).reverse

theorem southward_isPath (route : CriticalPortRoute3 data) :
    route.southward.IsPath :=
  route.route_isPath.dropUntil route.child_mem

/-- The start of a simple walk does not recur in its tail.  Used to certify
that the fresh tile is replayed once and only once. -/
theorem start_not_mem_support_tail_of_isPath3
    {V : Type*} {G : SimpleGraph V} {first last : V}
    {walk : G.Walk first last} (hpath : walk.IsPath) :
    first ∉ walk.support.tail := by
  have hnodup := hpath.support_nodup
  rw [← walk.cons_tail_support] at hnodup
  exact (List.nodup_cons.mp hnodup).1

theorem child_not_mem_northward_tail (route : CriticalPortRoute3 data) :
    placement.position ∉ route.northward.support.tail :=
  start_not_mem_support_tail_of_isPath3 route.northward_isPath

theorem child_not_mem_southward_tail (route : CriticalPortRoute3 data) :
    placement.position ∉ route.southward.support.tail :=
  start_not_mem_support_tail_of_isPath3 route.southward_isPath

/-- The two directed halves meet only at the fresh tile: the north endpoint
does not reappear on the southward half. -/
theorem northOutside_not_mem_southward_tail
    (route : CriticalPortRoute3 data) :
    route.northOutside ∉ route.southward.support.tail := by
  intro hnorth
  let first := route.route.takeUntil placement.position route.child_mem
  let second := route.route.dropUntil placement.position route.child_mem
  have hsecondNonNil : ¬second.Nil := by
    intro hnil
    have : route.northOutside ∈ second.support.tail := by
      simpa [southward, second] using hnorth
    have hsupport : second.support = [placement.position] :=
      SimpleGraph.Walk.nil_iff_support_eq.mp hnil
    rw [hsupport] at this
    simp at this
  have happendPath : (first.append second).IsPath := by
    rw [SimpleGraph.Walk.take_spec route.route route.child_mem]
    exact route.route_isPath
  have hdisjoint := happendPath.disjoint_support_of_append hsecondNonNil
  apply hdisjoint first.start_mem_support
  rw [second.support_tail_of_not_nil hsecondNonNil]
  simpa [southward, second] using hnorth

/-- Symmetric statement: the south endpoint does not reappear on the northward
half. -/
theorem southOutside_not_mem_northward_tail
    (route : CriticalPortRoute3 data) :
    route.southOutside ∉ route.northward.support.tail := by
  intro hsouth
  by_cases hchild : placement.position = route.southOutside
  · apply route.child_not_mem_northward_tail
    simpa [hchild] using hsouth
  · have hnot : route.southOutside ∉
        (route.route.takeUntil placement.position route.child_mem).support :=
      SimpleGraph.Walk.endpoint_notMem_support_takeUntil route.route_isPath
        route.child_mem (Ne.symm hchild)
    apply hnot
    have hsupport : route.southOutside ∈ route.northward.support :=
      List.mem_of_mem_tail hsouth
    simpa [northward] using hsupport

/-- Every copied northward vertex is either the designated north external port
or a cell of the six-block region — including, without distinction, one of the
four off-slice shadow blocks. -/
theorem northward_tail_kind (route : CriticalPortRoute3 data)
    {p : Geometry.Position 3} (hp : p ∈ route.northward.support.tail) :
    p = route.northOutside ∨ InCriticalBox3 scale column p := by
  have hpTake : p ∈
      (route.route.takeUntil placement.position route.child_mem).support := by
    have hpSupport : p ∈ route.northward.support := List.mem_of_mem_tail hp
    simpa [northward] using hpSupport
  have hpRoute : p ∈ route.route.support :=
    route.route.support_takeUntil_subset_support route.child_mem hpTake
  rcases route.support_kind p hpRoute with hnorth | hbox | hsouth
  · exact Or.inl hnorth
  · exact Or.inr hbox
  · exact (route.southOutside_not_mem_northward_tail (hsouth ▸ hp)).elim

/-- Every copied southward vertex lies in the six-block region or is the
designated south external port. -/
theorem southward_tail_kind (route : CriticalPortRoute3 data)
    {p : Geometry.Position 3} (hp : p ∈ route.southward.support.tail) :
    InCriticalBox3 scale column p ∨ p = route.southOutside := by
  have hpDrop : p ∈
      (route.route.dropUntil placement.position route.child_mem).support :=
    List.mem_of_mem_tail hp
  have hpRoute : p ∈ route.route.support :=
    route.route.support_dropUntil_subset_support route.child_mem hpDrop
  rcases route.support_kind p hpRoute with hnorth | hbox | hsouth
  · exact (route.northOutside_not_mem_southward_tail (hnorth ▸ hp)).elim
  · exact Or.inl hbox
  · exact Or.inr hsouth

/-- Every replayed northward vertex lies in the complete finite replay region,
hence in macro-rows `-1 .. 1` and at a clean-legal macro-height. -/
theorem northward_tail_inCriticalReplayRegion3
    (route : CriticalPortRoute3 data) {p : Geometry.Position 3}
    (hp : p ∈ route.northward.support.tail) :
    InCriticalReplayRegion3 scale column p := by
  have hpSupport : p ∈ route.northward.support := List.mem_of_mem_tail hp
  have hpTake : p ∈
      (route.route.takeUntil placement.position route.child_mem).support := by
    simpa [northward] using hpSupport
  exact Or.inl (route.support_in_collar p
    (route.route.support_takeUntil_subset_support route.child_mem hpTake))

/-- Southward counterpart. -/
theorem southward_tail_inCriticalReplayRegion3
    (route : CriticalPortRoute3 data) {p : Geometry.Position 3}
    (hp : p ∈ route.southward.support.tail) :
    InCriticalReplayRegion3 scale column p := by
  have hpDrop : p ∈ route.southward.support := List.mem_of_mem_tail hp
  exact Or.inl (route.support_in_collar p
    (route.route.support_dropUntil_subset_support route.child_mem hpDrop))

/-- Every binding walk carries a positive labelled path on the tiles the
assembly actually holds.  The tiles are read from the assembly, never invented;
the recursion is dimension-generic and only the ambient dimension changed. -/
theorem exists_positiveLabeledPath_of_bindingWalk3
    {PortState : Type*} {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 3 PortState}
    {first last : Geometry.Position 3}
    (walk : (bindingGraph law assembly).Walk first last)
    {firstTile : TileType 3 PortState}
    (hfirst : assembly first = some firstTile) :
    ∃ tail : List (Geometry.Position 3 × TileType 3 PortState),
      tail.map Prod.fst = walk.support.tail ∧
        PositiveLabeledPath law (first, firstTile) tail ∧
          ∀ node ∈ tail, assembly node.1 = some node.2 := by
  induction walk generalizing firstTile with
  | nil =>
      exact ⟨[], rfl, .nil _, by simp⟩
  | @cons first second last hbond rest ih =>
      have hbonded : Bonded law assembly first second := hbond
      rcases hbonded with ⟨face, hcell, hneighbor, hpositive⟩
      rcases exists_neighbor_tile_of_positiveBond hpositive with
        ⟨secondTile, hsecondFace⟩
      have hsecond : assembly second = some secondTile := by
        rw [← hneighbor]
        exact hsecondFace
      rcases ih hsecond with ⟨tail, hpositions, hchain, hvalues⟩
      refine ⟨(second, secondTile) :: tail, ?_, ?_, ?_⟩
      · simp only [List.map_cons, hpositions]
        exact rest.cons_tail_support
      · exact .cons
          (PositiveRouteStep.of_bonded hfirst hsecond hbond) hchain
      · intro node hnode
        rcases List.mem_cons.mp hnode with rfl | hnode
        · exact hsecond
        · exact hvalues node hnode

/-- Label a simple child-to-port segment with the tile values already present
after the critical step, and roll every non-child entry back to the prefix.
The rollback is the anti-circularity step: after it, the whole list is a set of
facts about `before`. -/
theorem exists_labeledContinuation3
    (route : CriticalPortRoute3 data)
    {endpoint : Geometry.Position 3}
    (walk : (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position endpoint)
    (hpath : walk.IsPath)
    (hchildAway : placement.position ∉ walk.support.tail) :
    Nonempty (LabeledContinuation3 route walk) := by
  have hchild : data.after.1 placement.position = some placement.tile := by
    simp [CriticalStepData3.after]
  rcases exists_positiveLabeledPath_of_bindingWalk3 walk hchild with
    ⟨tail, hpositions, hchain, hvalues⟩
  have hnodup : (tail.map Prod.fst).Nodup := by
    rw [hpositions]
    exact hpath.support_nodup.tail
  have hold : ∀ node ∈ tail, before.1 node.1 = some node.2 := by
    intro node hnode
    have hposition : node.1 ∈ walk.support.tail := by
      rw [← hpositions]
      exact List.mem_map.mpr ⟨node, hnode, rfl⟩
    have hne : node.1 ≠ placement.position := by
      intro heq
      rw [heq] at hposition
      exact hchildAway hposition
    have hvalue := hvalues node hnode
    have hafter : data.after.1 =
        before.1.place placement.position placement.tile := by
      simp [CriticalStepData3.after]
    rw [hafter, Configuration.place_of_ne before.1 placement.tile hne] at hvalue
    exact hvalue
  have hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet := by
    intro node hnode
    exact before.2.1 node.1 node.2 (hold node hnode)
  exact ⟨{
    tail := tail
    positions := hpositions
    chain := hchain
    values_after := hvalues
    positions_nodup := hnodup
    old_values := hold
    inventory := hinventory
  }⟩

theorem exists_northContinuation3 (route : CriticalPortRoute3 data) :
    Nonempty (LabeledContinuation3 route route.northward) :=
  route.exists_labeledContinuation3 route.northward route.northward_isPath
    route.child_not_mem_northward_tail

theorem exists_southContinuation3 (route : CriticalPortRoute3 data) :
    Nonempty (LabeledContinuation3 route route.southward) :=
  route.exists_labeledContinuation3 route.southward route.southward_isPath
    route.child_not_mem_southward_tail

/-- Either the fresh tile *is* the endpoint of the segment, or the endpoint
occurs in the labelled tail.  The endpoint's tile is obtained here, from the
already-constructed list, and never used as a premise for constructing it. -/
theorem LabeledContinuation3.parent_or_endpoint
    {route : CriticalPortRoute3 data} {endpoint : Geometry.Position 3}
    {walk : (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position endpoint}
    (continuation : LabeledContinuation3 route walk) :
    placement.position = endpoint ∨
      ∃ tile, (endpoint, tile) ∈ continuation.tail := by
  by_cases heq : placement.position = endpoint
  · exact Or.inl heq
  · have hend : endpoint ∈ walk.support.tail :=
      walk.end_mem_tail_support_of_ne heq
    have hendMap : endpoint ∈ continuation.tail.map Prod.fst := by
      rw [continuation.positions]
      exact hend
    rcases List.mem_map.mp hendMap with ⟨node, hnode, hposition⟩
    rcases node with ⟨position, tile⟩
    simp only at hposition
    subst position
    exact Or.inr ⟨tile, hnode⟩

set_option backward.isDefEq.respectTransparency false in
/-- **A first box-critical event supplies a loop-erased simple route through
the fresh cell.**

The construction is: take the region-restricted connection guaranteed by
condition (1), realize it as a *simple* walk (this is where loop erasure
happens, via `SimpleGraph.Reachable.exists_isPath`), lift it to the full
binding graph, and re-attach the two external port bonds at its ends.  The
result is simple because a port partner has macro-row `±1` while the region has macro
-row `0`, and the two partners are distinct for the same reason.

Membership of the fresh cell is proved by contradiction, and that argument is
the freshness core: a route avoiding the fresh cell would consist entirely of
bonds that already existed, giving a box-critical event in `before` and
contradicting `CriticalStepData3.not_before`.  Nothing about the drawn plane is
used — the extracted route is free to run through the `z = ±1` shadows of
either critical macro-column, which is exactly the connectivity the planar
page-20 reading misses. -/
theorem exists_ofBoxCritical3
    (hbox : BoxPortCritical3 scale column S.glue.interactionLaw data.after.1) :
    Nonempty (CriticalPortRoute3 data) := by
  classical
  rcases hbox with ⟨northCell, southCell,
    ⟨hnorthBox, northOutside, hnorthBond, hnorthBlock⟩,
    ⟨hsouthBox, southOutside, hsouthBond, hsouthBlock⟩,
    hinterior⟩
  let boxGraph := criticalBoxBindingGraph3 scale column
    S.glue.interactionLaw data.after.1
  have hreachable : boxGraph.Reachable northCell southCell :=
    (boxGraph.reachable_iff_reflTransGen northCell southCell).mpr hinterior
  rcases hreachable.exists_isPath with ⟨boxWalk, hboxPath⟩
  have hboxSupport : ∀ p ∈ boxWalk.support,
      InCriticalBox3 scale column p :=
    criticalBoxWalk_support3 boxWalk hnorthBox
  have hboxLe : boxGraph ≤ bindingGraph S.glue.interactionLaw data.after.1 := by
    intro first second hedge
    exact hedge.2.2
  let inside := boxWalk.mapLe hboxLe
  have hinsidePath : inside.IsPath :=
    (SimpleGraph.Walk.isPath_mapLe hboxLe).mpr hboxPath
  have hinsideSupport : ∀ p ∈ inside.support,
      InCriticalBox3 scale column p := by
    intro p hp
    apply hboxSupport p
    change p ∈ (boxWalk.mapLe hboxLe).support at hp
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at hp
    exact hp
  have hsouthOutsideNot : southOutside ∉ inside.support := by
    intro hp
    exact portNeighbor_ne_box3 hsouthBox hsouthBlock
      (hinsideSupport southOutside hp) rfl
  let throughSouth := inside.concat hsouthBond
  have hthroughSouthPath : throughSouth.IsPath :=
    hinsidePath.concat hsouthOutsideNot hsouthBond
  have hnorthOutsideNot : northOutside ∉ throughSouth.support := by
    intro hp
    have hp' : northOutside ∈ inside.support ∨ northOutside = southOutside := by
      simpa [throughSouth] using hp
    rcases hp' with hpInside | heq
    · exact portNeighbor_ne_box3 hnorthBox hnorthBlock
        (hinsideSupport northOutside hpInside) rfl
    · exact oppositePortNeighbors_ne3 hnorthBox hnorthBlock hsouthBox
        hsouthBlock heq
  let full := throughSouth.cons hnorthBond.symm
  have hfullPath : full.IsPath :=
    hthroughSouthPath.cons hnorthOutsideNot
  have hnorthCollar : InCriticalCollar3 scale column northOutside :=
    neighbor_inCriticalCollar3_of_port hnorthBox hnorthBlock
  have hsouthCollar : InCriticalCollar3 scale column southOutside :=
    neighbor_inCriticalCollar3_of_port hsouthBox hsouthBlock
  have hfullSupport : ∀ p ∈ full.support,
      InCriticalCollar3 scale column p := by
    intro p hp
    have hp' : p = northOutside ∨ p ∈ inside.support ∨ p = southOutside := by
      simpa [full, throughSouth] using hp
    rcases hp' with rfl | hpInside | rfl
    · exact hnorthCollar
    · exact inCriticalBox3_implies_inCriticalCollar3
        (hinsideSupport p hpInside)
    · exact hsouthCollar
  have hchildMem : placement.position ∈ full.support := by
    by_contra hawayFull
    have hawayInside : placement.position ∉ inside.support := by
      intro hp
      apply hawayFull
      simp [full, throughSouth, hp]
    have hnorthCellAway : northCell ≠ placement.position := by
      intro heq
      apply hawayFull
      have hmem : northCell ∈ full.support := by
        simp [full, throughSouth, inside.start_mem_support]
      simpa [heq] using hmem
    have hnorthOutsideAway : northOutside ≠ placement.position := by
      intro heq
      apply hawayFull
      simp [full, heq]
    have hsouthCellAway : southCell ≠ placement.position := by
      intro heq
      apply hawayFull
      have hmem : southCell ∈ full.support := by
        simp [full, throughSouth, inside.end_mem_support]
      simpa [heq] using hmem
    have hsouthOutsideAway : southOutside ≠ placement.position := by
      intro heq
      apply hawayFull
      simp [full, throughSouth, heq]
    have hafter : data.after.1 =
        before.1.place placement.position placement.tile := by
      simp [CriticalStepData3.after]
    have holdInside : Relation.ReflTransGen
        (Geometry.RestrictedEdge
          (Bonded S.glue.interactionLaw before.1)
          (InCriticalBox3 scale column)) northCell southCell :=
      oldRestrictedPath_of_walk_away3 inside hafter hinsideSupport
        hawayInside
    have hnorthOld : Bonded S.glue.interactionLaw before.1
        northCell northOutside := by
      have hbond : Bonded S.glue.interactionLaw
          (before.1.place placement.position placement.tile)
          northCell northOutside := by
        simpa only [hafter] using hnorthBond
      exact hbond.of_place_of_away hnorthCellAway hnorthOutsideAway
    have hsouthOld : Bonded S.glue.interactionLaw before.1
        southCell southOutside := by
      have hbond : Bonded S.glue.interactionLaw
          (before.1.place placement.position placement.tile)
          southCell southOutside := by
        simpa only [hafter] using hsouthBond
      exact hbond.of_place_of_away hsouthCellAway hsouthOutsideAway
    exact data.not_before (Or.inl ⟨northCell, southCell,
      ⟨hnorthBox, northOutside, hnorthOld, hnorthBlock⟩,
      ⟨hsouthBox, southOutside, hsouthOld, hsouthBlock⟩,
      holdInside⟩)
  exact ⟨{
    northCell := northCell
    northOutside := northOutside
    southCell := southCell
    southOutside := southOutside
    northCell_in_box := hnorthBox
    southCell_in_box := hsouthBox
    northBond := hnorthBond
    southBond := hsouthBond
    northOutside_block := hnorthBlock
    southOutside_block := hsouthBlock
    route := full
    route_isPath := hfullPath
    support_kind := by
      intro p hp
      have hp' : p = northOutside ∨
          p ∈ inside.support ∨ p = southOutside := by
        simpa [full, throughSouth] using hp
      rcases hp' with rfl | hpInside | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hinsideSupport p hpInside))
      · exact Or.inr (Or.inr rfl)
    support_in_collar := hfullSupport
    child_mem := hchildMem
  }⟩

end CriticalPortRoute3

/-- Horizontal projection of a macroblock address, written in the
`Witness.T18.point` normal form the target-side exit families use.

This is `plane2In3_project_eq_point` of `ThreeD/DoubleWindowBase.lean`
specialized to a macroblock address; the two macro-heights
`z = 0` and `z = ±1` over one planar address are identified here, which is the
whole reason the exit families are stated about projections. -/
theorem project_blockIndex_point3 (scale : ℕ+) (q : Geometry.Position 3) :
    Blocks.SliceEmbedding.plane2In3.project (Blocks.blockIndex scale q) =
      point (Blocks.blockIndex scale q 0) (Blocks.blockIndex scale q 1) := by
  simpa using plane2In3_project_eq_point (Blocks.blockIndex scale q)

/-- Normalizing by the horizontal pumping displacement subtracts it from the macro
-column.  Companion of `blockRow_normalize_horizontal3`; together they say
that the transport moves the route exactly `delta` macro-columns west and
touches neither the macro-row nor the macro-height. -/
theorem blockColumn_normalize_horizontal3 (scale : ℕ+) (delta : ℤ)
    (p : Geometry.Position 3) :
    Blocks.blockIndex scale
        (Movies.normalizePosition
          (Blocks.scaleVector scale ![delta, 0, 0]) p) 0 =
      Blocks.blockIndex scale p 0 - delta := by
  unfold Movies.normalizePosition
  rw [Blocks.blockIndex_translate_neg_scale]
  simp only [Geometry.Position.translate, Pi.add_apply, Pi.neg_apply,
    Matrix.cons_val_zero]
  omega

namespace CriticalPortRoute3

section Figure4Route

variable {Label : Type*} [DecidableEq Label]
  {S : System 3 Label} {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ}
  {shape : Shape} {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {descriptor : Geometry.Window.FiniteOverride 3}
  {data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
    before placement enabled}

/-- The north external endpoint sits in macro-row `1`.  Its macro-height is
whatever the north port cell's was and is never inspected. -/
theorem northOutside_blockRow3
    (route : CriticalPortRoute3 data) :
    Blocks.blockIndex scale route.northOutside 1 = 1 := by
  obtain ⟨-, hrow, -⟩ := portNeighbor_coords3 route.northOutside_block
  have hcell : Blocks.blockIndex scale route.northCell 1 = 0 :=
    route.northCell_in_box.blockRow_eq_zero
  simp [Geometry.AxisSign.coefficient] at hrow
  omega

/-- The south external endpoint sits in macro-row `-1`. -/
theorem southOutside_blockRow3
    (route : CriticalPortRoute3 data) :
    Blocks.blockIndex scale route.southOutside 1 = -1 := by
  obtain ⟨-, hrow, -⟩ := portNeighbor_coords3 route.southOutside_block
  have hcell : Blocks.blockIndex scale route.southCell 1 = 0 :=
    route.southCell_in_box.blockRow_eq_zero
  simp [Geometry.AxisSign.coefficient] at hrow
  omega

/-- The south external endpoint is no further west than the western critical macro
-column. -/
theorem southOutside_blockColumn_lower3
    (route : CriticalPortRoute3 data) :
    (repeats : ℤ) ≤ Blocks.blockIndex scale route.southOutside 0 := by
  obtain ⟨hcolumn, -, -⟩ := portNeighbor_coords3 route.southOutside_block
  obtain ⟨hcell, -, -, -⟩ :=
    (inCriticalBox3_iff_coords scale ((repeats : ℤ) + 1)
      route.southCell).mp route.southCell_in_box
  omega

/-- The designated south endpoint lies on the true shore of the original
window.  Only the macro-row and the macro-column enter, so the statement holds
at whichever shell the south port happened to leave the region from. -/
theorem southOutside_first_eq_true
    (route : CriticalPortRoute3 data)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 descriptor) :
    descriptor.toWindow route.southOutside = true := by
  have hrowBlock := route.southOutside_blockRow3
  have hrowBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
    route.southOutside 1 (-1) hrowBlock
  have hrowNegative : route.southOutside 1 < 0 := by
    simpa using hrowBounds.2
  have hcolumnBlock := route.southOutside_blockColumn_lower3
  have hcolumnBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
    route.southOutside 0
      (Blocks.blockIndex scale route.southOutside 0) rfl
  have hcutBlock : cut ≤ Blocks.blockIndex scale route.southOutside 0 := by
    have := context.cut_east
    have := context.gap
    omega
  have hcolumnPhysical :
      Blocks.scaleInt scale * cut ≤ route.southOutside 0 :=
    (Int.mul_le_mul_of_nonneg_left hcutBlock
      (Blocks.scaleInt_pos scale).le).trans hcolumnBounds.1
  rw [ledger.first_offRow (by omega)]
  simp [southeastBase3, hrowNegative, hcolumnPhysical]

/-- The designated north endpoint lies on the false shore of the translated
window. -/
theorem northOutside_second_eq_false
    (route : CriticalPortRoute3 data)
    (ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 descriptor) :
    (descriptor.translate
        (Blocks.scaleVector scale ![delta, 0, 0])).toWindow
      route.northOutside = false := by
  have hrowBlock := route.northOutside_blockRow3
  have hrowBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
    route.northOutside 1 1 hrowBlock
  have hrowNonnegative : 0 ≤ route.northOutside 1 := by
    have hscale := Blocks.scaleInt_pos scale
    omega
  rw [ledger.second_offRow (by omega)]
  simp [southeastBase3, not_lt.mpr hrowNonnegative]

/-- Every old prefix tile on the southward segment lies on the discarded true
shore of the first window.

The colouring is propagated from the south endpoint back along the segment.
Every internal step is a bond between two *old* cells with at least one
endpoint in the six-block region, so the ledger's constancy applies; the fresh
tile is excluded because the propagation runs on the tail only. -/
theorem southward_tail_first_eq_true
    (route : CriticalPortRoute3 data)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 descriptor)
    {p : Geometry.Position 3} (hp : p ∈ route.southward.support.tail) :
    descriptor.toWindow p = true := by
  have hafter : data.after.1 =
      before.1.place placement.position placement.tile := by
    simp [CriticalStepData3.after]
  have heq := Geometry.value_eq_end_on_walk_tail descriptor.toWindow
    route.southward
    (by
      intro x y hx hy hbond
      have hxAway : x ≠ placement.position := by
        intro heq
        apply route.child_not_mem_southward_tail
        simpa [heq] using hx
      have hyAway : y ≠ placement.position := by
        intro heq
        apply route.child_not_mem_southward_tail
        simpa [heq] using hy
      have hold : Bonded S.glue.interactionLaw before.1 x y := by
        have hbond' : Bonded S.glue.interactionLaw data.after.1 x y := hbond
        rw [hafter] at hbond'
        exact hbond'.of_place_of_away hxAway hyAway
      rcases route.southward_tail_kind hx with hxBox | rfl
      · exact ledger.first_bond_constant hxBox hold
      · rcases route.southward_tail_kind hy with hyBox | rfl
        · exact (ledger.first_bond_constant hyBox hold.symm).symm
        · rfl)
    p hp
  exact heq.trans (route.southOutside_first_eq_true context ledger)

/-- Every old prefix tile on the northward segment lies on the discarded false
shore of the translated window. -/
theorem northward_tail_second_eq_false
    (route : CriticalPortRoute3 data)
    (ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 descriptor)
    {p : Geometry.Position 3} (hp : p ∈ route.northward.support.tail) :
    (descriptor.translate
      (Blocks.scaleVector scale ![delta, 0, 0])).toWindow p = false := by
  have hafter : data.after.1 =
      before.1.place placement.position placement.tile := by
    simp [CriticalStepData3.after]
  have heq := Geometry.value_eq_end_on_walk_tail
    (descriptor.translate
      (Blocks.scaleVector scale ![delta, 0, 0])).toWindow route.northward
    (by
      intro x y hx hy hbond
      have hxAway : x ≠ placement.position := by
        intro heq
        apply route.child_not_mem_northward_tail
        simpa [heq] using hx
      have hyAway : y ≠ placement.position := by
        intro heq
        apply route.child_not_mem_northward_tail
        simpa [heq] using hy
      have hold : Bonded S.glue.interactionLaw before.1 x y := by
        have hbond' : Bonded S.glue.interactionLaw data.after.1 x y := hbond
        rw [hafter] at hbond'
        exact hbond'.of_place_of_away hxAway hyAway
      rcases route.northward_tail_kind hx with rfl | hxBox
      · rcases route.northward_tail_kind hy with rfl | hyBox
        · rfl
        · exact (ledger.second_bond_constant hyBox hold.symm).symm
      · exact ledger.second_bond_constant hxBox hold)
    p hp
  exact heq.trans (route.northOutside_second_eq_false ledger)

/-- The projected south route endpoint is one of the two planar columns in the
long upper arm's forbidden lower exit family. -/
theorem southOutside_project_mem_lowerExitFamily3
    (route : CriticalPortRoute3 data) :
    lowerExitFamily repeats
      (Blocks.SliceEmbedding.plane2In3.project
        (Blocks.blockIndex scale route.southOutside)) := by
  rw [project_blockIndex_point3]
  obtain ⟨hcolumn, -, -⟩ := portNeighbor_coords3 route.southOutside_block
  have hrow := route.southOutside_blockRow3
  obtain ⟨hcell, -, -, -⟩ :=
    (inCriticalBox3_iff_coords scale ((repeats : ℤ) + 1)
      route.southCell).mp route.southCell_in_box
  rcases hcell with hwest | heast
  · exact Or.inl (by rw [point_eq_point]; omega)
  · exact Or.inr (by unfold missingLower; rw [point_eq_point]; omega)

/-- After normalization, the projected north route endpoint is one of the two
planar columns in the shortened lower arm's forbidden upper exit family. -/
theorem normalizedNorthOutside_project_mem_upperExitFamily3
    (route : CriticalPortRoute3 data) {short : ℕ}
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    upperExitFamily short
      (Blocks.SliceEmbedding.plane2In3.project
        (Blocks.blockIndex scale (Movies.normalizePosition
          (Blocks.scaleVector scale ![delta, 0, 0]) route.northOutside))) := by
  rw [project_blockIndex_point3, blockColumn_normalize_horizontal3,
    blockRow_normalize_horizontal3]
  obtain ⟨hcolumn, -, -⟩ := portNeighbor_coords3 route.northOutside_block
  have hrow := route.northOutside_blockRow3
  obtain ⟨hcell, -, -, -⟩ :=
    (inCriticalBox3_iff_coords scale ((repeats : ℤ) + 1)
      route.northCell).mp route.northCell_in_box
  rcases hcell with hwest | heast
  · exact Or.inl (by rw [point_eq_point]; omega)
  · exact Or.inr (by unfold missingUpper; rw [point_eq_point]; omega)

/-- **Replay the critical tile and then only the old prefix tiles on the
discarded shore.**

The result is a genuine production from the hybrid whose last placement sits in
a macroblock whose horizontal projection is a genuine Figure-7 port exit
address.  Two points of discipline:

* the whole replayed list is old material — `LabeledContinuation3.old_values`
  rolled every value back to `before` — and each of its vacancy obligations is
  discharged against the *hybrid*, using `Figure4PrefixGeometry3`'s pumping
  eliminators, before the corresponding tile is placed;
* the exit address is named as the projection of the endpoint's macroblock, so
  the theorem makes no claim about which macro-height the replay landed at.
  `ThreeD.forbiddenReplayColumn3` forbids the whole column, so a `z = ±1`
  landing needs no separate treatment.

The empty-continuation case is the direct landing, where the critical tile is
itself the port endpoint. -/
theorem replay_to_forbiddenPort3
    (route : CriticalPortRoute3 data)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 descriptor)
    (anchor : CriticalReplayAnchor3 data descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]))
    (htemperature : S.TemperatureOne)
    (hybrid : S.State)
    (hhybrid : hybrid.1 = Movies.hybridRaw descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1)
    {short : ℕ} (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ finish : S.State,
      S.FiniteProduces hybrid finish ∧
        ArmRowsUnchanged3 scale hybrid.1 finish.1 ∧
          Blocks.OccupiedBlock scale finish.1
            (Blocks.blockIndex scale (replayExitPosition3 route anchor)) ∧
            (upperExitFamily short
                (Blocks.SliceEmbedding.plane2In3.project
                  (Blocks.blockIndex scale
                    (replayExitPosition3 route anchor))) ∨
              lowerExitFamily repeats
                (Blocks.SliceEmbedding.plane2In3.project
                  (Blocks.blockIndex scale
                    (replayExitPosition3 route anchor)))) := by
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  cases anchor with
  | left hparentSide hchildVacant =>
      let anchor : CriticalReplayAnchor3 data descriptor.toWindow shift :=
        .left hparentSide hchildVacant
      rcases anchor.replay htemperature hybrid hhybrid with
        ⟨next, hcritical, hchildNext, hnextRaw⟩
      rcases route.exists_southContinuation3 with ⟨continuation⟩
      have htailPosition : ∀ node ∈ continuation.tail,
          node.1 ∈ route.southward.support.tail := by
        intro node hnode
        rw [← continuation.positions]
        exact List.mem_map.mpr ⟨node, hnode, rfl⟩
      have hvacant : ∀ node ∈ continuation.tail,
          Configuration.Vacant next.1 node.1 := by
        intro node hnode
        have hpTail := htailPosition node hnode
        have hpRegion := route.southward_tail_inCriticalReplayRegion3 hpTail
        have hpSide := route.southward_tail_first_eq_true context ledger hpTail
        have hpForward := context.forwardReplayRegion_vacant hpRegion
        have hpHybrid : Configuration.Vacant hybrid.1 node.1 := by
          rw [hhybrid]
          change Movies.hybridRaw descriptor.toWindow shift
            before.1 before.1 node.1 = none
          rw [Movies.hybridRaw_of_true _ _ _ _ hpSide]
          have htranslate := Configuration.translate_apply (-shift) before.1
            (Geometry.Position.translate shift node.1)
          simpa [shift] using htranslate.trans hpForward
        have hpNe : node.1 ≠ placement.position := by
          intro heq
          apply route.child_not_mem_southward_tail
          simpa [heq] using hpTail
        rw [hnextRaw]
        simpa [CriticalReplayAnchor3.childPosition, anchor] using
          (show Configuration.Vacant
              (hybrid.1.place placement.position placement.tile) node.1 by
            change hybrid.1.place placement.position placement.tile node.1 =
              none
            rw [Configuration.place_of_ne hybrid.1 placement.tile hpNe]
            exact hpHybrid)
      rcases S.replayPositivePath htemperature next
          (placement.position, placement.tile) continuation.tail hchildNext
          continuation.chain continuation.positions_nodup
          continuation.inventory hvacant with
        ⟨finish, htailReplay, htailPlaced, htailUnchanged⟩
      have hnextFinish := htailReplay.isSubconfiguration S
      have hendValue : ∃ tile,
          finish.1 route.southOutside = some tile := by
        rcases continuation.parent_or_endpoint with hdirect | ⟨tile, htile⟩
        · exact ⟨placement.tile, hnextFinish _ _ (by
            rw [← hdirect]
            exact hchildNext)⟩
        · exact ⟨tile, htailPlaced _ htile⟩
      rcases hendValue with ⟨endpointTile, hendValue⟩
      have hoccupied : Blocks.OccupiedBlock scale finish.1
          (Blocks.blockIndex scale route.southOutside) :=
        (Blocks.occupiedBlock_iff_exists_physical finish.1
          (Blocks.blockIndex scale route.southOutside)).mpr
          ⟨route.southOutside,
            (Blocks.mem_cells_iff scale _ _).mpr rfl,
            by simp [Configuration.support, hendValue]⟩
      have hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1 := by
        intro p hpRow
        have hpNotTail : p ∉ continuation.tail.map Prod.fst := by
          intro hpTail
          rcases List.mem_map.mp hpTail with ⟨node, hnode, hposition⟩
          have hrouteTail := htailPosition node hnode
          have hregion :=
            route.southward_tail_inCriticalReplayRegion3 hrouteTail
          have hrowNe := hregion.blockRow_ne_three
          have hpBlock := congrArg (fun q => Blocks.blockIndex scale q 1)
            hposition
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.trans hpThree)
          · exact hrowNe.2 (hpBlock.trans hpNegThree)
        have hpNotChild : p ≠ anchor.childPosition := by
          intro hpChild
          have hregion := data.child_inCriticalReplayRegion3
          have hrowNe := hregion.blockRow_ne_three
          have hpBlock := congrArg (fun q => Blocks.blockIndex scale q 1)
            hpChild
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        calc
          finish.1 p = next.1 p := htailUnchanged p hpNotTail
          _ = (hybrid.1.place anchor.childPosition placement.tile) p := by
            rw [hnextRaw]
          _ = hybrid.1 p :=
            Configuration.place_of_ne hybrid.1 placement.tile hpNotChild
      refine ⟨finish, hcritical.trans htailReplay, hrows, ?_, ?_⟩
      · simpa [replayExitPosition3, anchor] using hoccupied
      · exact Or.inr (by
          simpa [replayExitPosition3, anchor] using
            route.southOutside_project_mem_lowerExitFamily3)
  | right hparentSide hchildVacant =>
      let anchor : CriticalReplayAnchor3 data descriptor.toWindow shift :=
        .right hparentSide hchildVacant
      rcases anchor.replay htemperature hybrid hhybrid with
        ⟨next, hcritical, hchildNext, hnextRaw⟩
      rcases route.exists_northContinuation3 with ⟨continuation⟩
      let normalizedTail := continuation.tail.map fun node =>
        (Movies.normalizePosition shift node.1, node.2)
      have hnormalizedChain : PositiveLabeledPath S.glue.interactionLaw
          (Movies.normalizePosition shift placement.position, placement.tile)
          normalizedTail := by
        simpa [normalizedTail, Movies.normalizePosition] using
          continuation.chain.translate (-shift)
      have hnormalizedNodup : (normalizedTail.map Prod.fst).Nodup := by
        have hpositions : normalizedTail.map Prod.fst =
            (continuation.tail.map Prod.fst).map
              (Geometry.Position.translate (-shift)) := by
          simp [normalizedTail, Movies.normalizePosition, Function.comp_def]
        rw [hpositions, List.nodup_map_iff
          (Geometry.Position.translate_injective (-shift))]
        exact continuation.positions_nodup
      have hnormalizedInventory : ∀ node ∈ normalizedTail,
          node.2 ∈ S.tileSet := by
        intro node hnode
        rcases List.mem_map.mp hnode with ⟨source, hsource, rfl⟩
        exact continuation.inventory source hsource
      have hnormalizedVacant : ∀ node ∈ normalizedTail,
          Configuration.Vacant next.1 node.1 := by
        intro node hnode
        rcases List.mem_map.mp hnode with ⟨source, hsource, rfl⟩
        have hpTail : source.1 ∈ route.northward.support.tail := by
          rw [← continuation.positions]
          exact List.mem_map.mpr ⟨source, hsource, rfl⟩
        have hpRegion := route.northward_tail_inCriticalReplayRegion3 hpTail
        have hpSecondSide := route.northward_tail_second_eq_false ledger hpTail
        have hpSide : descriptor.toWindow
            (Movies.normalizePosition shift source.1) = false := by
          have htranslate :=
            Geometry.Window.FiniteOverride.toWindow_translate_apply shift
              (Movies.normalizePosition shift source.1) descriptor
          have hdescriptor :
              (descriptor.translate shift).toWindow source.1 =
                descriptor.toWindow
                  (Movies.normalizePosition shift source.1) := by
            simpa [shift] using htranslate
          calc
            descriptor.toWindow
                (Movies.normalizePosition shift source.1) =
                (descriptor.translate shift).toWindow source.1 :=
              hdescriptor.symm
            _ = false := hpSecondSide
        have hpBackward := context.backwardReplayRegion_vacant hpRegion
        have hpHybrid : Configuration.Vacant hybrid.1
            (Movies.normalizePosition shift source.1) := by
          rw [hhybrid]
          change Movies.hybridRaw descriptor.toWindow shift
            before.1 before.1 (Movies.normalizePosition shift source.1) = none
          rw [Movies.hybridRaw_of_false _ _ _ _ hpSide]
          exact hpBackward
        have hpNe : source.1 ≠ placement.position := by
          intro heq
          apply route.child_not_mem_northward_tail
          simpa [heq] using hpTail
        have hpNormalizedNe :
            Movies.normalizePosition shift source.1 ≠
              Movies.normalizePosition shift placement.position := by
          intro heq
          apply hpNe
          exact Geometry.Position.translate_injective (-shift) (by
            simpa [Movies.normalizePosition] using heq)
        rw [hnextRaw]
        simpa [CriticalReplayAnchor3.childPosition, anchor] using
          (show Configuration.Vacant
              (hybrid.1.place
                (Movies.normalizePosition shift placement.position)
                placement.tile)
              (Movies.normalizePosition shift source.1) by
            change hybrid.1.place
              (Movies.normalizePosition shift placement.position)
              placement.tile
              (Movies.normalizePosition shift source.1) = none
            rw [Configuration.place_of_ne hybrid.1 placement.tile
              hpNormalizedNe]
            exact hpHybrid)
      rcases S.replayPositivePath htemperature next
          (Movies.normalizePosition shift placement.position, placement.tile)
          normalizedTail hchildNext hnormalizedChain hnormalizedNodup
          hnormalizedInventory hnormalizedVacant with
        ⟨finish, htailReplay, htailPlaced, htailUnchanged⟩
      have hnextFinish := htailReplay.isSubconfiguration S
      have hendValue : ∃ tile,
          finish.1 (Movies.normalizePosition shift route.northOutside) =
            some tile := by
        rcases continuation.parent_or_endpoint with hdirect | ⟨tile, htile⟩
        · exact ⟨placement.tile, hnextFinish _ _ (by
            rw [← hdirect]
            exact hchildNext)⟩
        · exact ⟨tile, htailPlaced _
            (List.mem_map.mpr ⟨(route.northOutside, tile), htile, rfl⟩)⟩
      rcases hendValue with ⟨endpointTile, hendValue⟩
      have hoccupied : Blocks.OccupiedBlock scale finish.1
          (Blocks.blockIndex scale
            (Movies.normalizePosition shift route.northOutside)) :=
        (Blocks.occupiedBlock_iff_exists_physical finish.1
          (Blocks.blockIndex scale
            (Movies.normalizePosition shift route.northOutside))).mpr
          ⟨Movies.normalizePosition shift route.northOutside,
            (Blocks.mem_cells_iff scale _ _).mpr rfl,
            by simp [Configuration.support, hendValue]⟩
      have hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1 := by
        intro p hpRow
        have hpNotTail : p ∉ normalizedTail.map Prod.fst := by
          intro hpTail
          rcases List.mem_map.mp hpTail with ⟨normalized, hnormalized,
            hposition⟩
          rcases List.mem_map.mp hnormalized with ⟨source, hsource,
            hnormalizedEq⟩
          have hsourceTail : source.1 ∈ route.northward.support.tail := by
            rw [← continuation.positions]
            exact List.mem_map.mpr ⟨source, hsource, rfl⟩
          have hregion :=
            route.northward_tail_inCriticalReplayRegion3 hsourceTail
          have hrowNe := hregion.blockRow_ne_three
          have hrowNormalized :=
            blockRow_normalize_horizontal3 scale delta source.1
          have hnormalizedPosition :
              Movies.normalizePosition shift source.1 = p := by
            calc
              Movies.normalizePosition shift source.1 = normalized.1 :=
                congrArg Prod.fst hnormalizedEq
              _ = p := hposition
          have hpBlock : Blocks.blockIndex scale p 1 =
              Blocks.blockIndex scale source.1 1 := by
            calc
              Blocks.blockIndex scale p 1 =
                  Blocks.blockIndex scale
                    (Movies.normalizePosition shift source.1) 1 := by
                rw [hnormalizedPosition]
              _ = Blocks.blockIndex scale source.1 1 := hrowNormalized
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        have hpNotChild : p ≠ anchor.childPosition := by
          intro hpChild
          have hregion := data.child_inCriticalReplayRegion3
          have hrowNe := hregion.blockRow_ne_three
          have hrowNormalized :=
            blockRow_normalize_horizontal3 scale delta placement.position
          have hpBlock : Blocks.blockIndex scale p 1 =
              Blocks.blockIndex scale placement.position 1 := by
            rw [hpChild]
            simpa [CriticalReplayAnchor3.childPosition, anchor, shift] using
              hrowNormalized
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        calc
          finish.1 p = next.1 p := htailUnchanged p hpNotTail
          _ = (hybrid.1.place anchor.childPosition placement.tile) p := by
            rw [hnextRaw]
          _ = hybrid.1 p :=
            Configuration.place_of_ne hybrid.1 placement.tile hpNotChild
      refine ⟨finish, hcritical.trans htailReplay, hrows, ?_, ?_⟩
      · simpa [replayExitPosition3, anchor, shift] using hoccupied
      · exact Or.inl (by
          simpa [replayExitPosition3, anchor, shift] using
            route.normalizedNorthOutside_project_mem_upperExitFamily3 hshort)

end Figure4Route

end CriticalPortRoute3

namespace CriticalReplayAnchor3

variable {Label : Type*} [DecidableEq Label]
  {S : System 3 Label} {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ}
  {shape : Shape} {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {descriptor : Geometry.Window.FiniteOverride 3}
  {data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
    before placement enabled}

/-- Build the retained anchor for the three-dimensional Figure-4 geometry.

Both vacancy halves come from the pumping eliminators of
`Figure4PrefixGeometry3`, which already cover the whole replay region including
its four off-slice shadows and the three flagpole shells.  The only fact left
to the sibling double-window module is the *parent agreement*: that the two
window copies assign the retained old parent the same side.  Isolating it here
records exactly one open interface point rather than importing an unfinished
module. -/
theorem exists_of_parent_agreement_of_context3
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hparentAgreement : descriptor.toWindow data.parent =
      (descriptor.translate
        (Blocks.scaleVector scale ![delta, 0, 0])).toWindow data.parent) :
    Nonempty (CriticalReplayAnchor3 data descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0])) := by
  have hchild := data.child_inCriticalReplayRegion3
  have hagreeWindow : descriptor.toWindow data.parent =
      (descriptor.toWindow.translate
        (Blocks.scaleVector scale ![delta, 0, 0])) data.parent := by
    rw [hparentAgreement,
      Geometry.Window.FiniteOverride.toWindow_translate]
  exact exists_of_parent_agreement hagreeWindow
    (context.forwardReplayRegion_vacant hchild)
    (context.backwardReplayRegion_vacant hchild)

/-- If the least critical event is entry into the flagpole macro-column, replay
of the critical tile itself already occupies a macroblock over one of the two
unequal-arm tail exit addresses.

The three-dimensional content is entirely in what is *not* said: the fresh tile
may sit in the flagpole column's upper or lower shadow, and the conclusion
names only the projection, so that shell is forbidden by the same
`ThreeD.forbiddenReplayColumn3` application as the drawn block.  Restricting
this statement to the decoded `z = 0` block would leave the east wrap live
through a shadow, which is the failure mode `InFlagpoleColumn3` was widened to
close. -/
theorem replay_flagpole_to_forbiddenTail3
    (hflagpole : FlagpoleColumnOccupied3 scale ((repeats : ℤ) + 1)
      data.after.1)
    (anchor : CriticalReplayAnchor3 data descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]))
    (htemperature : S.TemperatureOne)
    (hybrid : S.State)
    (hhybrid : hybrid.1 = Movies.hybridRaw descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1)
    {short : ℕ} (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ finish : S.State,
      S.FiniteProduces hybrid finish ∧
        ArmRowsUnchanged3 scale hybrid.1 finish.1 ∧
          Blocks.OccupiedBlock scale finish.1
            (Blocks.blockIndex scale anchor.childPosition) ∧
            tailExitFamily repeats short
              (Blocks.SliceEmbedding.plane2In3.project
                (Blocks.blockIndex scale anchor.childPosition)) := by
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  obtain ⟨z, -, -, hsourceBlock⟩ := data.eastWrapSoleBreak3 hflagpole
  have hsourceColumn :
      Blocks.blockIndex scale placement.position 0 = (repeats : ℤ) + 2 := by
    rw [hsourceBlock]; simp; omega
  have hsourceRow :
      Blocks.blockIndex scale placement.position 1 = 0 := by
    rw [hsourceBlock]; simp
  cases anchor with
  | left hparentSide hchildVacant =>
      let anchor : CriticalReplayAnchor3 data descriptor.toWindow shift :=
        .left hparentSide hchildVacant
      rcases anchor.replay htemperature hybrid hhybrid with
        ⟨finish, hproduce, hchild, hraw⟩
      have hchildValue : finish.1 placement.position = some placement.tile := by
        simpa [CriticalReplayAnchor3.childPosition, anchor] using hchild
      have hoccupied : Blocks.OccupiedBlock scale finish.1
          (Blocks.blockIndex scale placement.position) :=
        (Blocks.occupiedBlock_iff_exists_physical finish.1
          (Blocks.blockIndex scale placement.position)).mpr
          ⟨placement.position, (Blocks.mem_cells_iff scale _ _).mpr rfl,
            by
              change finish.1 placement.position ≠ none
              rw [hchildValue]
              simp⟩
      have hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1 := by
        intro p hpRow
        have hpNotChild : p ≠ anchor.childPosition := by
          intro hpChild
          have hrowNe := data.child_inCriticalReplayRegion3.blockRow_ne_three
          have hpBlock := congrArg (fun q => Blocks.blockIndex scale q 1)
            hpChild
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        rw [hraw]
        exact Configuration.place_of_ne hybrid.1 placement.tile hpNotChild
      refine ⟨finish, hproduce, hrows, ?_, ?_⟩
      · simpa [CriticalReplayAnchor3.childPosition, anchor] using hoccupied
      · left
        have hproject :
            Blocks.SliceEmbedding.plane2In3.project
                (Blocks.blockIndex scale placement.position) =
              point ((repeats : ℤ) + 2) 0 := by
          rw [project_blockIndex_point3, point_eq_point]
          omega
        simpa [CriticalReplayAnchor3.childPosition, anchor] using hproject
  | right hparentSide hchildVacant =>
      let anchor : CriticalReplayAnchor3 data descriptor.toWindow shift :=
        .right hparentSide hchildVacant
      rcases anchor.replay htemperature hybrid hhybrid with
        ⟨finish, hproduce, hchild, hraw⟩
      let endpoint := Movies.normalizePosition shift placement.position
      have hchildValue : finish.1 endpoint = some placement.tile := by
        simpa [endpoint, CriticalReplayAnchor3.childPosition, anchor] using
          hchild
      have hoccupied : Blocks.OccupiedBlock scale finish.1
          (Blocks.blockIndex scale endpoint) :=
        (Blocks.occupiedBlock_iff_exists_physical finish.1
          (Blocks.blockIndex scale endpoint)).mpr
          ⟨endpoint, (Blocks.mem_cells_iff scale _ _).mpr rfl,
            by
              change finish.1 endpoint ≠ none
              rw [hchildValue]
              simp⟩
      have hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1 := by
        intro p hpRow
        have hpNotChild : p ≠ anchor.childPosition := by
          intro hpChild
          have hrowNe := data.child_inCriticalReplayRegion3.blockRow_ne_three
          have hrowNormalized :=
            blockRow_normalize_horizontal3 scale delta placement.position
          have hpBlock : Blocks.blockIndex scale p 1 =
              Blocks.blockIndex scale placement.position 1 := by
            rw [hpChild]
            simpa [CriticalReplayAnchor3.childPosition, anchor, shift] using
              hrowNormalized
          rcases hpRow with hpThree | hpNegThree
          · exact hrowNe.1 (hpBlock.symm.trans hpThree)
          · exact hrowNe.2 (hpBlock.symm.trans hpNegThree)
        rw [hraw]
        exact Configuration.place_of_ne hybrid.1 placement.tile hpNotChild
      refine ⟨finish, hproduce, hrows, ?_, ?_⟩
      · simpa [CriticalReplayAnchor3.childPosition, anchor, endpoint] using
          hoccupied
      · right
        -- The transport is horizontal: it moves the flagpole placement
        -- exactly `delta` macro-columns west and touches neither its
        -- macro-row nor its (unknown) macro-height.
        have hcolumn : Blocks.blockIndex scale endpoint 0 =
            Blocks.blockIndex scale placement.position 0 - delta :=
          blockColumn_normalize_horizontal3 scale delta placement.position
        have hrow : Blocks.blockIndex scale endpoint 1 =
            Blocks.blockIndex scale placement.position 1 :=
          blockRow_normalize_horizontal3 scale delta placement.position
        have hproject :
            Blocks.SliceEmbedding.plane2In3.project
                (Blocks.blockIndex scale endpoint) =
              point ((short : ℤ) + 2) 0 := by
          rw [project_blockIndex_point3, point_eq_point]
          omega
        simpa [CriticalReplayAnchor3.childPosition, anchor, endpoint] using
          hproject

end CriticalReplayAnchor3

/-- **The three-dimensional critical replay core.**  Given the first critical
transition of a run, the Figure-4 prefix geometry, the window ledger and a
retained anchor, replaying from the hybrid reaches an occupied macroblock whose
horizontal projection is a Figure-7 exit address, without disturbing either arm
lane.

The two branches are the two conditions of the repaired critical event:
condition (1) is discharged by extracting the loop-erased route and replaying
one of its directed halves, condition (2) by replaying the critical tile alone,
which is already in the flagpole column. -/
theorem replay_firstCriticalEvent_to_figureSevenExit3
    {Label : Type*} [DecidableEq Label] {S : System 3 Label}
    {scale : ℕ+} {repeats short : ℕ} {cut delta : ℤ} {shape : Shape}
    {before : S.State} {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    {data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
      before placement enabled}
    {descriptor : Geometry.Window.FiniteOverride 3}
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 descriptor)
    (anchor : CriticalReplayAnchor3 data descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]))
    (htemperature : S.TemperatureOne)
    (hybrid : S.State)
    (hhybrid : hybrid.1 = Movies.hybridRaw descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ finish : S.State, ∃ endpoint : Geometry.Position 3,
      S.FiniteProduces hybrid finish ∧
        ArmRowsUnchanged3 scale hybrid.1 finish.1 ∧
          Blocks.OccupiedBlock scale finish.1
            (Blocks.blockIndex scale endpoint) ∧
            FigureSevenExit repeats short
              (Blocks.SliceEmbedding.plane2In3.project
                (Blocks.blockIndex scale endpoint)) := by
  rcases data.critical_after with hbox | hflagpole
  · -- Condition (1): a positive-bond component of the six-block region joins
    -- the two finger sides.  Extract the route and replay one directed half.
    rcases CriticalPortRoute3.exists_ofBoxCritical3 hbox with ⟨route⟩
    rcases route.replay_to_forbiddenPort3 context ledger anchor htemperature
        hybrid hhybrid hshort with ⟨finish, hreplay, hrows, hoccupied, hport⟩
    refine ⟨finish, CriticalPortRoute3.replayExitPosition3 route anchor,
      hreplay, hrows, hoccupied, ?_⟩
    rcases hport with hupper | hlower
    · exact Or.inl hupper
    · exact Or.inr (Or.inl hlower)
  · -- Condition (2): the fresh tile is already in a flagpole shell.
    rcases anchor.replay_flagpole_to_forbiddenTail3 hflagpole htemperature
        hybrid hhybrid hshort with ⟨finish, hreplay, hrows, hoccupied, htail⟩
    exact ⟨finish, anchor.childPosition, hreplay, hrows, hoccupied,
      Or.inr (Or.inr htail)⟩

end ThreeD

end Negative

end Tile



end

-- source: Tile.Negative.ThreeD.ArmClassification
section

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

open Witness.T18

/-- Every cell of a macroblock in a nonnegative macro-row is weakly north of
the horizontal cut, so the southeast slab is `false` on the whole block,
including on its `z = ±1` shells.

This is `Negative.southeastBase_eq_false_of_blockRow_nonneg` for the
three-dimensional slab; the planar statement is hardwired to
`Geometry.Position 2` and cannot be instantiated here. -/
theorem southeastBase3_eq_false_of_blockRow_nonneg (scale : ℕ+) (xCut : ℤ)
    {p : Geometry.Position 3}
    (hrow : 0 ≤ Blocks.blockIndex scale p 1) :
    southeastBase3 xCut 0 p = false := by
  have hbounds := Blocks.coordinate_bounds_of_blockIndex_eq scale p 1
    (Blocks.blockIndex scale p 1) rfl
  have hscale := Blocks.scaleInt_pos scale
  have hproduct : 0 ≤ Blocks.scaleInt scale * Blocks.blockIndex scale p 1 :=
    mul_nonneg hscale.le hrow
  have hnorth : ¬p 1 < 0 := by
    have := hbounds.1
    omega
  simp [southeastBase3, hnorth]

/-- Every cell of a macroblock strictly south of macro-row zero and weakly east
of macro-column `cut` lies in the southeast slab, so the slab is `true` on the
whole block, again at all three shells. -/
theorem southeastBase3_eq_true_of_block (scale : ℕ+) {cut : ℤ}
    {p : Geometry.Position 3}
    (hrow : Blocks.blockIndex scale p 1 < 0)
    (hcolumn : cut ≤ Blocks.blockIndex scale p 0) :
    southeastBase3 (Blocks.scaleInt scale * cut) 0 p = true := by
  have hrowBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale p 1
    (Blocks.blockIndex scale p 1) rfl
  have hcolumnBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale p 0
    (Blocks.blockIndex scale p 0) rfl
  have hscale := Blocks.scaleInt_pos scale
  have hsouthProduct :
      Blocks.scaleInt scale * (Blocks.blockIndex scale p 1 + 1) ≤ 0 := by
    have hle : Blocks.blockIndex scale p 1 + 1 ≤ 0 := by omega
    simpa using mul_nonpos_of_nonneg_of_nonpos hscale.le hle
  have hsouth : p 1 < 0 := lt_of_lt_of_le hrowBounds.2 hsouthProduct
  have heastProduct : Blocks.scaleInt scale * cut ≤
      Blocks.scaleInt scale * Blocks.blockIndex scale p 0 :=
    Int.mul_le_mul_of_nonneg_left hcolumn (Blocks.scaleInt_pos scale).le
  have heast : Blocks.scaleInt scale * cut ≤ p 0 :=
    heastProduct.trans hcolumnBounds.1
  simp [southeastBase3, hsouth, heast]

/-- North of the horizontal cut such a window is `false` at every cell of every
macroblock: the whole upper arm lane, and every one of its shells, is on the
retained shore of the splice. -/
theorem PatchedInBlockRowZero3.eq_false_of_blockRow_pos
    {scale : ℕ+} {cut : ℤ} {window : Geometry.Window 3}
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    {p : Geometry.Position 3} (hrow : 0 < Blocks.blockIndex scale p 1) :
    window p = false := by
  rw [hwindow p (by omega)]
  exact southeastBase3_eq_false_of_blockRow_nonneg scale _ (by omega)

/-- South of the horizontal cut and east of the vertical cut such a window is
`true` at every cell of every macroblock: the lower arm lane east of the cut,
and every one of its shells, is on the translated shore. -/
theorem PatchedInBlockRowZero3.eq_true_of_blockRow_neg
    {scale : ℕ+} {cut : ℤ} {window : Geometry.Window 3}
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    {p : Geometry.Position 3} (hrow : Blocks.blockIndex scale p 1 < 0)
    (hcolumn : cut ≤ Blocks.blockIndex scale p 0) :
    window p = true := by
  rw [hwindow p (by omega)]
  exact southeastBase3_eq_true_of_block scale hrow hcolumn

namespace Figure4PrefixGeometry3

section Margins

variable {PortState : Type*} {scale : ℕ+} {repeats short : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 3 PortState} {shape : Shape}

/-- The untouched arm is nonempty.  The cut margins already force
`repeats ≥ 8`; only positivity is needed downstream, where it is the hypothesis
of `Shape.roleAt_topArmRepeat_of_hasBackbone`. -/
theorem one_le_repeats
    (context :
      Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    1 ≤ repeats := by
  have hwest := context.cut_west
  have heast := context.cut_east
  have hgap := context.gap
  omega

/-- The shortened arm is at least two macroblocks long, which is the launcher
margin required by the unequal-arm envelope lemmas of Figure 7. -/
theorem two_le_short
    (context :
      Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) : 2 ≤ short := by
  have hwest := context.cut_west
  have heast := context.cut_east
  have hgap := context.gap
  omega

/-- The two arms differ by at least three macroblocks, the separation the
unequal-arm envelope lemmas require. -/
theorem short_add_three_le_repeats
    (context :
      Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    short + 3 ≤ repeats := by
  have hgap := context.gap
  omega

/-- The shortened arm ends east of the vertical cut, so its last two
macroblocks — and all six of their shells — are on the translated shore of the
splice. -/
theorem cut_le_short
    (context :
      Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    cut ≤ (short : ℤ) := by
  have heast := context.cut_east
  omega

end Margins

end Figure4PrefixGeometry3

/-- A three-dimensional macroblock lying entirely on the retained shore keeps
the left source's content verbatim — all `scale³` of its cells, shells
included. -/
theorem extract_hybridRaw3_of_window_false {Label : Type*} (scale : ℕ+)
    (window : Geometry.Window 3) (translation : Geometry.Position 3)
    (left right : RawAssembly 3 (GluePort Label)) (q : Geometry.Position 3)
    (hshore : ∀ p, Blocks.blockIndex scale p = q → window p = false) :
    Blocks.extract scale (Movies.hybridRaw window translation left right) q =
      Blocks.extract scale left q := by
  apply extract_eq_of_agree_on_block3
  intro p hp
  exact Movies.hybridRaw_of_false window translation left right (hshore p hp)

/-- A three-dimensional macroblock lying entirely on the translated shore shows
the right source's content read exactly `k` macroblocks away.  The displacement
is scale-aligned, so it acts on block addresses by the same integer vector `k`;
this is the precise sense in which the splice *moves* material by whole
macroblocks, and in three dimensions by whole three-shell towers when `k` is
horizontal. -/
theorem extract_hybridRaw3_of_window_true {Label : Type*} (scale : ℕ+)
    (window : Geometry.Window 3) (k : Geometry.Position 3)
    (left right : RawAssembly 3 (GluePort Label)) (q : Geometry.Position 3)
    (hshore : ∀ p, Blocks.blockIndex scale p = q → window p = true) :
    Blocks.extract scale
        (Movies.hybridRaw window (Blocks.scaleVector scale k) left right) q =
      Blocks.extract scale right (Geometry.Position.translate k q) := by
  funext r
  rw [Blocks.extract_apply, Blocks.extract_apply,
    Movies.hybridRaw_of_true _ _ _ _
      (hshore (Blocks.cellOf scale q r) (Blocks.blockIndex_cellOf scale q r)),
    Blocks.cellOf_translate_block]
  have hpoint : Geometry.Position.translate (-Blocks.scaleVector scale k)
      (Geometry.Position.translate (Blocks.scaleVector scale k)
        (Blocks.cellOf scale q r)) = Blocks.cellOf scale q r := by
    ext i
    simp [Geometry.Position.translate]
  calc
    right.translate (-Blocks.scaleVector scale k) (Blocks.cellOf scale q r)
        = right.translate (-Blocks.scaleVector scale k)
            (Geometry.Position.translate (-Blocks.scaleVector scale k)
              (Geometry.Position.translate (Blocks.scaleVector scale k)
                (Blocks.cellOf scale q r))) := by rw [hpoint]
    _ = right (Geometry.Position.translate (Blocks.scaleVector scale k)
            (Blocks.cellOf scale q r)) :=
        Configuration.translate_apply _ right _

/-- Decoded form of `extract_hybridRaw3_of_window_false`: on the retained shore
the hybrid and the left source represent the same target tile.  The block
sampled by the decoder is `plane2In3.embed q`, the `z = 0` member of the
column over `q`; the shore hypothesis is nevertheless about *all* of its
physical cells. -/
theorem represented_hybridRaw3_of_window_false {Label : Type*} {scale : ℕ+}
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (window : Geometry.Window 3) (translation : Geometry.Position 3)
    (left right : RawAssembly 3 (GluePort Label)) (q : Geometry.Position 2)
    (hshore : ∀ p, Blocks.blockIndex scale p =
      Blocks.SliceEmbedding.plane2In3.embed q → window p = false) :
    R.represented Blocks.SliceEmbedding.plane2In3
        (Movies.hybridRaw window translation left right) q =
      R.represented Blocks.SliceEmbedding.plane2In3 left q :=
  congrArg R.decode
    (extract_hybridRaw3_of_window_false scale window translation left right _
      hshore)

/-- Decoded form of `extract_hybridRaw3_of_window_true`: on the translated shore
the hybrid represents at the target address `q` whatever the right source
represents at the target address obtained by moving the *embedded* block by
`k`. -/
theorem represented_hybridRaw3_of_window_true {Label : Type*} {scale : ℕ+}
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (window : Geometry.Window 3) (k : Geometry.Position 3)
    (left right : RawAssembly 3 (GluePort Label)) (q : Geometry.Position 2)
    (hshore : ∀ p, Blocks.blockIndex scale p =
      Blocks.SliceEmbedding.plane2In3.embed q → window p = true) :
    R.represented Blocks.SliceEmbedding.plane2In3
        (Movies.hybridRaw window (Blocks.scaleVector scale k) left right) q =
      R.decode (Blocks.extract scale right
        (Geometry.Position.translate k
          (Blocks.SliceEmbedding.plane2In3.embed q))) :=
  congrArg R.decode
    (extract_hybridRaw3_of_window_true scale window k left right _ hshore)

/-- The horizontal splice displacement moves an embedded target macroblock to
the embedded image of the displaced target macroblock.

This is the one coordinate identity that the three-dimensional splice needs:
`![δ, 0, 0]` and `plane2In3.embed` commute, because the embedding pins `z = 0`
and the displacement leaves `z` alone.  Without it the translated shore of the
hybrid would land on a block address that the decoder never samples. -/
theorem translate_embed_horizontal (delta x y : ℤ) :
    Geometry.Position.translate (![delta, 0, 0] : Geometry.Position 3)
        (Blocks.SliceEmbedding.plane2In3.embed (point x y)) =
      Blocks.SliceEmbedding.plane2In3.embed (point (x + delta) y) := by
  funext i
  fin_cases i <;>
    simp [Geometry.Position.translate, Blocks.SliceEmbedding.plane2In3]
  omega

/-- **The splice never touches the upper arm lane.**  Every macroblock of
target row `3` decodes in the hybrid exactly as it does in the left source. -/
theorem represented_hybridRaw3_topRow {Label : Type*} {scale : ℕ+} {cut : ℤ}
    {window : Geometry.Window 3}
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (delta : ℤ) (left right : RawAssembly 3 (GluePort Label)) (x : ℤ) :
    R.represented Blocks.SliceEmbedding.plane2In3
        (Movies.hybridRaw window
          (Blocks.scaleVector scale ![delta, 0, 0]) left right)
        (point x 3) =
      R.represented Blocks.SliceEmbedding.plane2In3 left (point x 3) := by
  refine represented_hybridRaw3_of_window_false R _ _ left right _ ?_
  intro p hp
  refine hwindow.eq_false_of_blockRow_pos ?_
  rw [hp]
  simp [Blocks.SliceEmbedding.plane2In3]

/-- **East of the vertical cut the splice slides the lower arm lane west by
`delta` macroblocks.**  The hybrid's target macroblock `(x, -3)` decodes as the
right source's target macroblock `(x + delta, -3)`.

This is the asymmetry that shortens exactly one of the two arms: the upper lane
is retained verbatim by the previous lemma, while the lower lane is read
`delta` macroblocks further east. -/
theorem represented_hybridRaw3_bottomRow {Label : Type*} {scale : ℕ+}
    {cut : ℤ} {window : Geometry.Window 3}
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue)))
    (delta : ℤ) (left right : RawAssembly 3 (GluePort Label)) {x : ℤ}
    (hcut : cut ≤ x) :
    R.represented Blocks.SliceEmbedding.plane2In3
        (Movies.hybridRaw window
          (Blocks.scaleVector scale ![delta, 0, 0]) left right)
        (point x (-3)) =
      R.represented Blocks.SliceEmbedding.plane2In3 right
        (point (x + delta) (-3)) := by
  have hshore : ∀ p : Geometry.Position 3,
      Blocks.blockIndex scale p =
          Blocks.SliceEmbedding.plane2In3.embed (point x (-3)) →
        window p = true := by
    intro p hp
    refine hwindow.eq_true_of_blockRow_neg ?_ ?_
    · rw [hp]; simp [Blocks.SliceEmbedding.plane2In3]
    · rw [hp]; simpa [Blocks.SliceEmbedding.plane2In3] using hcut
  rw [represented_hybridRaw3_of_window_true R window ![delta, 0, 0] left right
    _ hshore, translate_embed_horizontal delta x (-3)]
  rfl

section Classification

variable {Label : Type*} {scale : ℕ+} {repeats short : ℕ} {cut delta : ℤ}
  {law : Model.InteractionLaw (GluePort Label)}
  {before hybrid finish : RawAssembly 3 (GluePort Label)}
  {shape target : Shape}
  {window : Geometry.Window 3}
  {R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue))}

/-- **Exact arm classification after the three-dimensional splice and replay.**

The hypotheses are: the pre-critical three-dimensional prefix `before` decodes
to a pre-flagpole normal form `shape` whose two backbones are both `repeats`;
`hybrid` is the raw double-window splice of that prefix with itself at the
horizontal displacement `delta`; the replay from `hybrid` to `finish` leaves
both arm macro-rows untouched **at every macro-height**; and `finish` decodes
to `target`.

The conclusion is that `target` has upper backbone exactly `repeats` and lower
backbone exactly `short`, where `short + delta = repeats`.

*Upper arm.*  Its lane is entirely on the retained shore of the window (§1), so
the splice copies it verbatim (§3) and the replay does not touch it
(`ArmRowsUnchanged3.represented_eq`).

*Lower arm.*  Its lane east of the cut is entirely on the translated shore, so
the hybrid reads target column `x` off target column `x + delta` of the prefix.
The last lower repeat tile, at column `repeats`, therefore reappears at column
`short`, and the *absence* of a lower repeat tile at column `repeats + 1`
reappears as absence at column `short + 1`.

Exactness of each length uses that second, negative, observation: occupancy of
column `short` alone is consistent with every longer lower arm and could never
determine the length.  And no step compares the hybrid with the equal-arm
target — the hybrid's arms are unequal, so it is provably not a
subconfiguration of that target.

Finally, nothing here restricts the simulator to the decoded plane.  The macro
-height is absent from every hypothesis: the window property is a macro
-row property, the arm-row invariant quantifies over all heights, and the
height collapses only inside `Blocks.Representation.represented`, which samples
`plane2In3.embed q` by definition. -/
theorem armBackbones_of_hybridReplay3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law before shape)
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    (hbefore : R.represented Blocks.SliceEmbedding.plane2In3 before =
      shapeAssembly shape)
    (hhybrid : hybrid = Movies.hybridRaw window
      (Blocks.scaleVector scale ![delta, 0, 0]) before before)
    (hrows : ArmRowsUnchanged3 scale hybrid finish)
    (hfinish : R.represented Blocks.SliceEmbedding.plane2In3 finish =
      shapeAssembly target)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    target.top.HasBackbone repeats ∧ target.bottom.HasBackbone short := by
  have hbackbones := context.preFlagpole
  have hpositive : 1 ≤ repeats := context.one_le_repeats
  have hcutShort : cut ≤ (short : ℤ) := context.cut_le_short hshort
  -- Upper lane: retained shore, then arm-row transfer.
  have htopRow : ∀ x : ℤ,
      roleAt target (point x 3) = roleAt shape (point x 3) := by
    intro x
    refine Tile.Negative.roleAt_eq_of_shapeAssembly_eq ?_
    calc shapeAssembly target (point x 3)
        = R.represented Blocks.SliceEmbedding.plane2In3 finish
            (point x 3) := (congrFun hfinish _).symm
      _ = R.represented Blocks.SliceEmbedding.plane2In3 hybrid
            (point x 3) := hrows.represented_eq R (Or.inl (by simp))
      _ = R.represented Blocks.SliceEmbedding.plane2In3 before
            (point x 3) := by
            rw [hhybrid]
            exact represented_hybridRaw3_topRow hwindow R delta before before x
      _ = shapeAssembly shape (point x 3) := congrFun hbefore _
  -- Lower lane east of the cut: translated shore, then arm-row transfer.
  have hbottomRow : ∀ x : ℤ, cut ≤ x →
      roleAt target (point x (-3)) =
        roleAt shape (point (x + delta) (-3)) := by
    intro x hx
    refine Tile.Negative.roleAt_eq_of_shapeAssembly_eq ?_
    calc shapeAssembly target (point x (-3))
        = R.represented Blocks.SliceEmbedding.plane2In3 finish
            (point x (-3)) := (congrFun hfinish _).symm
      _ = R.represented Blocks.SliceEmbedding.plane2In3 hybrid
            (point x (-3)) := hrows.represented_eq R (Or.inr (by simp))
      _ = R.represented Blocks.SliceEmbedding.plane2In3 before
            (point (x + delta) (-3)) := by
            rw [hhybrid]
            exact represented_hybridRaw3_bottomRow hwindow R delta before
              before hx
      _ = shapeAssembly shape (point (x + delta) (-3)) := congrFun hbefore _
  constructor
  · refine Tile.Negative.Shape.topBackbone_of_roleAt_armRepeat_of_succ_ne ?_ ?_
    · rw [htopRow (repeats : ℤ)]
      exact Tile.Negative.Shape.roleAt_topArmRepeat_of_hasBackbone hpositive
        hbackbones.1
    · rw [htopRow ((repeats : ℤ) + 1)]
      exact Tile.Negative.Shape.roleAt_succ_ne_topArmRepeat_of_hasBackbone
        hbackbones.1
  · refine Tile.Negative.Shape.bottomBackbone_of_roleAt_armRepeat_of_succ_ne
      ?_ ?_
    · rw [hbottomRow (short : ℤ) hcutShort,
        show (short : ℤ) + delta = (repeats : ℤ) from hshort]
      exact Tile.Negative.Shape.roleAt_bottomArmRepeat_of_hasBackbone hpositive
        hbackbones.2.1
    · rw [hbottomRow ((short : ℤ) + 1) (by omega),
        show (short : ℤ) + 1 + delta = (repeats : ℤ) + 1 by omega]
      exact Tile.Negative.Shape.roleAt_succ_ne_bottomArmRepeat_of_hasBackbone
        hbackbones.2.1

/-- Classification in the form the three-dimensional Figure-7 endpoint of
`ThreeD/Replay.lean` consumes.  Once the two backbones are known to differ,
validity of the target normal form forbids any cooperative tail, which is
exactly `Shape.NoTailBackbones`.

`Shape.NoTailBackbones` is the hypothesis of
`ThreeD.not_occupiedBlock_figureSevenExit_of_mapsCleanly`, so this is the
statement that ties the arm classification to the whole-column endpoint that
covers the `z = ±1` shadows. -/
theorem noTailBackbones_of_hybridReplay3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law before shape)
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    (hbefore : R.represented Blocks.SliceEmbedding.plane2In3 before =
      shapeAssembly shape)
    (hhybrid : hybrid = Movies.hybridRaw window
      (Blocks.scaleVector scale ![delta, 0, 0]) before before)
    (hrows : ArmRowsUnchanged3 scale hybrid finish)
    (hfinish : R.represented Blocks.SliceEmbedding.plane2In3 finish =
      shapeAssembly target)
    (hvalid : target.Valid)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    target.NoTailBackbones repeats short := by
  have hbackbones := armBackbones_of_hybridReplay3 context hwindow hbefore
    hhybrid hrows hfinish hshort
  have hgap : short + 3 ≤ repeats := context.short_add_three_le_repeats hshort
  exact Shape.noTailBackbones_of_valid hvalid hbackbones.1 hbackbones.2
    (by omega)

end Classification

section Interface

variable {Label : Type*} [DecidableEq Label] {S : System 3 Label} {scale : ℕ+}
  {repeats short : ℕ} {cut delta : ℤ} {shape : Shape}
  {window : Geometry.Window 3} {before hybrid finish : S.State}
  {R : Blocks.Representation 3 2 scale
    (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue))}

/-- **Reachable unequal-arm target of the three-dimensional replay endpoint.**

From production-core soundness applied to the finite producible endpoint
`finish`, together with the pre-flagpole decoding of the three-dimensional prefix
, the raw-hybrid equation, and arm-row preservation across the replay, we
recover a reachable target normal form whose upper backbone is exactly
`repeats`, whose lower backbone is exactly `short`, and whose cooperative tail
is absent.

The arm lengths are *derived*, not assumed: the only length hypotheses are the
pre-critical ones stored in `context.preFlagpole`, and the post-splice values
come from the block-content laws of `Movies.hybridRaw` in §3.  Exactness comes
from the next-column non-repeat witness supplied by the imported target-side
lemmas of `Tile/Negative/ArmClassification.lean`, so no step infers a length
from mere occupancy.

Three-dimensionally, note what is *not* assumed.  The simulator prefix may grow
off the decoded plane; `context.clean` is stated at
`Blocks.SliceEmbedding.plane2In3`, so every macro-height that occurs is derived
from cleanliness rather than excluded by hypothesis, and `hrows` is the
height-free arm-row invariant of `ThreeD/Replay.lean`. -/
theorem exists_unequalArmTarget_of_productionCore3
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (hempty : R.EmptyUndefined)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    (hbefore : R.represented Blocks.SliceEmbedding.plane2In3 before.1 =
      shapeAssembly shape)
    (hhybrid : hybrid.1 = Movies.hybridRaw window
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1)
    (hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1)
    (hproducible : S.Producible finish)
    (hfinite : finish.1.support.Finite)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ target : Shape, ShapeReachable target ∧
      R.represented Blocks.SliceEmbedding.plane2In3 finish.1 =
          shapeAssembly target ∧
        target.top.HasBackbone repeats ∧
          target.bottom.HasBackbone short ∧
            target.NoTailBackbones repeats short := by
  rcases exists_reachableShape3_of_productionCore core hempty hproducible
      hfinite with ⟨target, hreachable, hfinish⟩
  have hbackbones := armBackbones_of_hybridReplay3 context hwindow hbefore
    hhybrid hrows hfinish hshort
  exact ⟨target, hreachable, hfinish, hbackbones.1, hbackbones.2,
    noTailBackbones_of_hybridReplay3 context hwindow hbefore hhybrid hrows
      hfinish hreachable.valid hshort⟩

/-- Run-shaped restatement of `exists_unequalArmTarget_of_productionCore3`.

A three-dimensional splice followed by a replay hands back exactly a
seed-to-hybrid production and a hybrid-to-finish production; concatenating them
makes the endpoint producible with finite support, which are the two remaining
hypotheses of the previous theorem.  Finiteness of the endpoint support is a
statement about the whole of `ℤ³`, shadows included, and it is obtained from
the run rather than assumed.  No new mathematical content is added here. -/
theorem exists_unequalArmTarget_of_spliceReplay3
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (hempty : R.EmptyUndefined)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hwindow : PatchedInBlockRowZero3 scale cut window)
    (hbefore : R.represented Blocks.SliceEmbedding.plane2In3 before.1 =
      shapeAssembly shape)
    (hsplice : S.FiniteProduces S.seedState hybrid)
    (hhybrid : hybrid.1 = Movies.hybridRaw window
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1)
    (hreplay : S.FiniteProduces hybrid finish)
    (hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    ∃ target : Shape, ShapeReachable target ∧
      R.represented Blocks.SliceEmbedding.plane2In3 finish.1 =
          shapeAssembly target ∧
        target.top.HasBackbone repeats ∧
          target.bottom.HasBackbone short ∧
            target.NoTailBackbones repeats short := by
  have hrun : S.FiniteProduces S.seedState finish :=
    Relation.ReflTransGen.trans hsplice hreplay
  exact exists_unequalArmTarget_of_productionCore3 core hempty context hwindow
    hbefore hhybrid hrows (hrun.toProduces S) (hrun.finite_support_of_seed S)
    hshort

/-- The two Figure-7 margins in the exact form the three-dimensional endpoint
theorems require, read off the prefix geometry.

`ThreeD.not_occupiedBlock_figureSevenExit_of_mapsCleanly` and its production-level
wrappers take `2 ≤ bottom` and `bottom + 3 ≤ top`; here `top = repeats` and
`bottom = short`, and both bounds are already consequences of the cut
inequalities.  Packaging them saves the capstone from re-deriving the same
arithmetic at each of the three forbidden families — the two Figure-7 arm exits
and the separate condition-(2) tail exit. -/
theorem figureSevenMargins3
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hshort : (short : ℤ) + delta = (repeats : ℤ)) :
    2 ≤ short ∧ short + 3 ≤ repeats :=
  ⟨context.two_le_short hshort, context.short_add_three_le_repeats hshort⟩

end Interface

end ThreeD

end Negative

end Tile



end

-- source: Tile.Negative.ThreeD.SelectionReplay
section

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

open Witness.T18

/-- Every hypothesis of `Figure4PrefixGeometry3` other than the two cut
inequalities is already available at the pre-critical prefix of a covered
first-critical run: the decoded image is a pre-flagpole shape
(`CoveredFirstCriticalRun3.before_isPreFlagpole`), the Definition 2.1(3)
clean-mapping field `core.clean` supplies universal clean mapping *through the
plane embedding* `plane2In3`, and minimality of the critical step supplies
non-criticality of the repaired three-shell event.  The attribution matters:
`ProductionCore` has three fields, and production coverage — `sound` and
`complete` — supplies only the producible prefix and its decoded image, while
`clean` is a separate clause of the same bundle.  Only the cut placement is a
genuine choice, so it is the only thing this constructor asks for.

The clean field is what makes the macro-height of every occupied macroblock
derivable downstream instead of assumed; nothing here restricts it. -/
theorem figure4PrefixGeometry3_of_covered
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+} {repeats : ℕ}
    {R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue))}
    (data : CoveredFirstCriticalRun3 S scale repeats R)
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    {shape : Shape}
    (hshape : R.represented Blocks.SliceEmbedding.plane2In3
      data.critical.before.1 = shapeAssembly shape)
    (hpre : shape.PreFlagpole repeats)
    {cut delta : ℤ} (hwest : 3 ≤ cut)
    (heast : cut + delta ≤ (repeats : ℤ) - 2) (hgap : 3 ≤ delta) :
    Figure4PrefixGeometry3 scale repeats cut delta S.glue.interactionLaw
      data.critical.before.1 shape := by
  have hbeforeProducible : S.Producible data.critical.before :=
    (data.critical.leading_run.toFiniteProduces S).toProduces S
  have hclean := core.clean data.critical.before hbeforeProducible
  unfold Blocks.Representation.MapsCleanly at hclean
  rw [hshape] at hclean
  exact
    { preFlagpole := hpre
      clean := hclean
      notCritical := data.critical.step.not_before
      cut_west := hwest
      cut_east := heast
      gap := hgap }

/-- Two sampled cuts with equal three-dimensional flat movie signatures,
together with the geometric separation the double-window construction needs.

The sampled cuts are `base, base + 3, base + 6, …`, one more of them than there
are signatures in `flatCodeFinset (Fintype.card (ArmSlot3 scale)) (systemGlues
S)`, so the pigeonhole principle applies with no instance on `Label`.  Sampling
every third macroblock is not cosmetic: it is what makes the displacement
between the two chosen cuts at least three, which the dummy-box margins
require.  All candidate windows share the *fixed* auxiliary gap `3`; the
pair-specific gap is the output of this lemma, not an input to it. -/
theorem exists_repeatedCandidatePair3
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+} {repeats : ℕ}
    {shape : Shape} {final : S.State}
    (placements : List S.Placement) (base : ℤ)
    (candidate : ∀ index : Fin (signatureBoundOf3 scale S + 1),
      Figure4PrefixGeometry3 scale repeats (sampledCut base index) 3
        S.glue.interactionLaw final.1 shape) :
    ∃ first second : Fin (signatureBoundOf3 scale S + 1),
      first < second ∧
        3 ≤ sampledCut base second - sampledCut base first ∧
          sampledCut base second - sampledCut base first =
            3 * ((second : ℕ) - (first : ℕ)) ∧
            flatMovieSignature3 scale (sampledCut base first)
                (Movies.bondMovieOf S.glue final.1
                  (candidate first).firstDescriptor3.toWindow placements) =
              flatMovieSignature3 scale (sampledCut base second)
                (Movies.bondMovieOf S.glue final.1
                  (candidate second).firstDescriptor3.toWindow placements) := by
  obtain ⟨first, second, hlt, hgap, hdelta, hequal⟩ :=
    exists_repeated_flatMovieSignature3 scale base S.glue final.2.1 placements
      (fun index => (candidate index).firstDescriptor3.toWindow)
  exact ⟨first, second, hlt, hgap, hdelta, hequal⟩

/-- Move a flat signature equality from the two fixed-gap counting candidates
to the pair-specific translated double window.

This is the non-circularity step of the whole selection.  The counting argument
must range over windows fixed in advance, so its candidates all carry the
auxiliary dummy-box gap `3`; the splice, however, needs the window pair whose
gap is the displacement discovered by the pigeonhole.  The two movie-congruence
theorems say that neither substitution changes the observed bond movie: the
auxiliary gap does not affect the first window's flat carrier
(`firstBondMovie_eq_of_deltas3`), and a candidate first window based at the
translated cut has the same movie as the pair's second window
(`firstBondMovie_eq_secondBondMovie3`).  Hence the equality is *transported*,
never assumed of the pair.

Both congruence theorems are proved from boundary-bond confinement against the
five-block transverse carrier `flatArmFaces3`, so this transport is valid at
every macro-height and assumes nothing about the shadows. -/
theorem flatSignature_transport3
    {Label : Type*} [DecidableEq Label] {S : System 3 Label}
    {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ} {shape : Shape}
    {final : S.State}
    (pair : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (candidateFirst : Figure4PrefixGeometry3 scale repeats cut 3
      S.glue.interactionLaw final.1 shape)
    (candidateSecond : Figure4PrefixGeometry3 scale repeats (cut + delta) 3
      S.glue.interactionLaw final.1 shape)
    (placements : List S.Placement)
    (hcounted : flatMovieSignature3 scale cut
          (Movies.bondMovieOf S.glue final.1
            candidateFirst.firstDescriptor3.toWindow placements) =
        flatMovieSignature3 scale (cut + delta)
          (Movies.bondMovieOf S.glue final.1
            candidateSecond.firstDescriptor3.toWindow placements)) :
    flatMovieSignature3 scale cut
        (Movies.bondMovieOf S.glue final.1
          pair.firstDescriptor3.toWindow placements) =
      flatMovieSignature3 scale (cut + delta)
        (Movies.bondMovieOf S.glue final.1
          pair.secondDescriptor3.toWindow placements) := by
  rw [Figure4PrefixGeometry3.firstBondMovie_eq_of_deltas3 pair candidateFirst
      placements,
    ← Figure4PrefixGeometry3.firstBondMovie_eq_secondBondMovie3 candidateSecond
      pair placements]
  exact hcounted

/-- **End-to-end physical Figure-7 endpoint in three dimensions.**  Equal flat
movies splice the pre-critical prefix into a producible hybrid; the first
critical tile is replayed; then either a finite old prefix segment reaches a
port exit, or a first flagpole placement is already in a tail exit.

The endpoint is reported through its horizontal projection only.  The theorem
therefore makes no claim about which macro-height the replay landed at, and in
particular does not exclude the `z = ±1` shadows of the keystone column — the
demonstrated bypass — which is precisely why the downstream elimination is
`ThreeD.forbiddenReplayColumn3` rather than a planar block statement. -/
theorem spliceAndReplay_toFigure7Forbidden3
    {Label : Type*} [DecidableEq Label] {S : System 3 Label}
    {scale : ℕ+} {repeats short : ℕ} {cut delta : ℤ}
    {shape : Shape} {before : S.State}
    {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
      before placement enabled)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hseed : SupportWestWithNeighborMargin3 S.seed.support
      (Blocks.scaleInt scale * cut))
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements before)
    (htemperature : S.TemperatureOne)
    (hshort : (short : ℤ) + delta = (repeats : ℤ))
    (hsignature : flatMovieSignature3 scale cut
        (Movies.bondMovieOf S.glue before.1
          context.firstDescriptor3.toWindow placements) =
      flatMovieSignature3 scale (cut + delta)
        (Movies.bondMovieOf S.glue before.1
          context.secondDescriptor3.toWindow placements)) :
    ∃ hybrid finish : S.State, ∃ endpoint : Geometry.Position 3,
      S.FiniteProduces S.seedState hybrid ∧
        hybrid.1 = Movies.hybridRaw context.firstDescriptor3.toWindow
          (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1 ∧
        S.FiniteProduces hybrid finish ∧
          ArmRowsUnchanged3 scale hybrid.1 finish.1 ∧
            Blocks.OccupiedBlock scale finish.1
              (Blocks.blockIndex scale endpoint) ∧
              Figure7Forbidden repeats short
                (Blocks.SliceEmbedding.plane2In3.project
                  (Blocks.blockIndex scale endpoint)) := by
  -- The complete two-window certificate, from the prefix geometry and the
  -- finite-seed west margin.  No window, separator, macro-height, or
  -- emptiness of any shadow is assumed.
  let certificate : UniformDoubleWindow3 S scale cut delta before :=
    UniformDoubleWindow3.ofFigure4 S scale repeats cut delta before shape
      context hseed
  have hsignature' : flatMovieSignature3 scale cut
        (Movies.bondMovieOf S.glue before.1
          certificate.descriptor.toWindow placements) =
      flatMovieSignature3 scale (cut + delta)
        (Movies.bondMovieOf S.glue before.1
          (certificate.descriptor.translate
            (Blocks.scaleVector scale ![delta, 0, 0])).toWindow placements) := by
    simpa [certificate, UniformDoubleWindow3.ofFigure4,
      Figure4PrefixGeometry3.secondDescriptor3] using hsignature
  obtain ⟨hybrid, hsplice, hhybrid⟩ :=
    certificate.splice_of_flatMovieSignature_eq3 run hsignature'
  have hhybrid' : hybrid.1 = Movies.hybridRaw context.firstDescriptor3.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1 := by
    simpa [certificate, UniformDoubleWindow3.ofFigure4] using hhybrid
  -- The window ledger consumed by the route layer.
  have ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 context.firstDescriptor3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro inside outside hinside hbonded
      exact context.firstDescriptor3_bond_constant_from_critical hinside hbonded
    · intro inside outside hinside hbonded
      simpa [Figure4PrefixGeometry3.secondDescriptor3] using
        context.secondDescriptor3_bond_constant_from_critical hinside hbonded
    · intro p hrow
      exact context.firstDescriptor3_offRow hrow
    · intro p hrow
      simpa [Figure4PrefixGeometry3.secondDescriptor3] using
        context.secondDescriptor3_offRow hrow
  -- The retained replay anchor: both vacancy halves are pumping eliminators of
  -- the prefix geometry, and the parent agreement is the double window's.
  have hparentAgreement : context.firstDescriptor3.toWindow data.parent =
      (context.firstDescriptor3.translate
        (Blocks.scaleVector scale ![delta, 0, 0])).toWindow data.parent := by
    simpa [Figure4PrefixGeometry3.secondDescriptor3] using
      context.descriptors_agree_at_occupied_neighbor3
        data.child_inCriticalReplayRegion3 data.parent_mem
        data.parent_bond.adjacent
  obtain ⟨anchor⟩ :=
    CriticalReplayAnchor3.exists_of_parent_agreement_of_context3 context
      hparentAgreement
  obtain ⟨finish, endpoint, hreplay, hrows, hoccupied, hexit⟩ :=
    replay_firstCriticalEvent_to_figureSevenExit3 context ledger anchor
      htemperature hybrid hhybrid' hshort
  exact ⟨hybrid, finish, endpoint, hsplice, hhybrid', hreplay, hrows, hoccupied,
    hexit⟩

/-- The full `ProductionCore` bundle together with temperature-one yields a
spliced, replayed Figure-7 endpoint for a three-dimensional simulator.

The binders record the division of labour, and it is not "coverage alone":
production coverage (`core.sound`, `core.complete`) supplies the producible
target prefix and the covered first-critical run; the separate Definition
2.1(3) clean-mapping clause `core.clean` supplies the macro-height confinement
and the empty-region eliminations; and `htemperature : S.TemperatureOne`
supplies the replay of the first critical tile.

This is the finite-selection half of the paper's Section 3.4 argument at
dimension three, with no window, cut, displacement, or movie equality supplied
from outside: the sampled cuts are chosen far enough east of the fixed finite
seed, the arm length is chosen to exceed the finite signature alphabet
`signatureBoundOf3 scale S`, the repeated pair is produced by pigeonhole, and
the resulting equality is transported onto the pair-specific double window
before the splice consumes it.

The conclusion deliberately exposes the prefix geometry `context` itself rather
than only its window: the downstream arm classification needs
`context.firstDescriptor3` in the raw-hybrid equation and needs the cut
inequalities of `context` to derive the arm-separation margins `2 ≤ short` and
`short + 3 ≤ repeats`.  It also exposes `R.EmptyUndefined`, which the decoding
step of the final contradiction consumes.  Nothing here is assumed: every
conjunct is produced.

The Figure-7 address is the *projection* of the endpoint macroblock, so the
statement is silent about macro-height; the target `Witness.T18.system` remains
the two-dimensional temperature-two witness, and only the simulator lives in
`ℤ³`. -/
theorem exists_spliceReplay_figure7Forbidden_of_productionCore3
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (htemperature : S.TemperatureOne) :
    ∃ (repeats short : ℕ) (shape : Shape) (cut delta : ℤ)
      (before hybrid finish : S.State) (endpoint : Geometry.Position 3)
      (context : Figure4PrefixGeometry3 scale repeats cut delta
        S.glue.interactionLaw before.1 shape),
      (short : ℤ) + delta = (repeats : ℤ) ∧
      3 ≤ delta ∧
      R.EmptyUndefined ∧
      S.FiniteProduces S.seedState before ∧
      R.represented Blocks.SliceEmbedding.plane2In3 before.1 =
        shapeAssembly shape ∧
      shape.PreFlagpole repeats ∧
      ¬CriticalEvent3 scale ((repeats : ℤ) + 1)
        S.glue.interactionLaw before.1 ∧
      S.FiniteProduces S.seedState hybrid ∧
      hybrid.1 = Movies.hybridRaw context.firstDescriptor3.toWindow
        (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1 ∧
      S.FiniteProduces hybrid finish ∧
      ArmRowsUnchanged3 scale hybrid.1 finish.1 ∧
      Blocks.OccupiedBlock scale finish.1 (Blocks.blockIndex scale endpoint) ∧
      Figure7Forbidden repeats short
        (Blocks.SliceEmbedding.plane2In3.project
          (Blocks.blockIndex scale endpoint)) := by
  classical
  -- Step 1: a scale-aligned base cut with the seed's one-cell neighbor margin.
  obtain ⟨base, hbase3, hbaseMargin⟩ :
      ∃ base : ℤ, (3 : ℤ) ≤ base ∧
        SupportWestWithNeighborMargin3 S.seed.support
          (Blocks.scaleInt scale * base) :=
    exists_supportWestWithNeighborMargin3_ge S.seed_finite scale 3
  -- Step 2: a covered first-critical run whose arm exceeds the signature
  -- alphabet, so that every sampled cut still satisfies the east margin.
  obtain ⟨repeats, hrepeats, ⟨data⟩⟩ :=
    exists_coveredFirstCriticalRun3_ge S scale R core htemperature
      (base + 3 * (signatureBoundOf3 scale S : ℤ) + 5).toNat
  have hrepeatsZ : base + 3 * (signatureBoundOf3 scale S : ℤ) + 5
      ≤ (repeats : ℤ) := by omega
  -- Step 3: the pre-critical prefix decodes to a pre-flagpole shape.
  obtain ⟨shape, _hreachable, hshape, hpre⟩ :=
    data.before_isPreFlagpole core (by omega)
  -- Step 4: one counting candidate per sampled cut, all at auxiliary gap `3`.
  have candidate : ∀ index : Fin (signatureBoundOf3 scale S + 1),
      Figure4PrefixGeometry3 scale repeats (sampledCut base index) 3
        S.glue.interactionLaw data.critical.before.1 shape := by
    intro index
    refine figure4PrefixGeometry3_of_covered data core hshape hpre ?_ ?_ ?_
    · simp only [sampledCut]; omega
    · simp only [sampledCut]; omega
    · omega
  -- Step 5: pigeonhole the finitely many flat signatures.
  obtain ⟨first, second, hlt, hgapPair, _hmultiple, hsig⟩ :=
    exists_repeatedCandidatePair3 data.critical.leading base candidate
  -- Step 6: the pair-specific geometry at the discovered displacement.
  set cut : ℤ := sampledCut base first with hcutDef
  set delta : ℤ := sampledCut base second - sampledCut base first with hdeltaDef
  have hcut : cut + delta = sampledCut base second := by
    simp only [hcutDef, hdeltaDef]; ring
  have hpair : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw data.critical.before.1 shape := by
    refine figure4PrefixGeometry3_of_covered data core hshape hpre ?_ ?_ hgapPair
    · simp only [hcutDef, sampledCut]; omega
    · rw [hcut]; simp only [sampledCut]; omega
  -- The second counting candidate, retyped at the syntactic cut `cut + delta`.
  obtain ⟨candidateSecond, hcounted⟩ :
      ∃ cs : Figure4PrefixGeometry3 scale repeats (cut + delta) 3
        S.glue.interactionLaw data.critical.before.1 shape,
        flatMovieSignature3 scale cut
            (Movies.bondMovieOf S.glue data.critical.before.1
              (candidate first).firstDescriptor3.toWindow
              data.critical.leading) =
          flatMovieSignature3 scale (cut + delta)
            (Movies.bondMovieOf S.glue data.critical.before.1
              cs.firstDescriptor3.toWindow data.critical.leading) := by
    rw [hcut]
    exact ⟨candidate second, hsig⟩
  -- The transported, pair-specific signature equality.
  have htransport := flatSignature_transport3 hpair (candidate first)
    candidateSecond data.critical.leading hcounted
  -- Step 7: the seed margin transports east from `base` to the chosen cut.
  have hcutOrder : Blocks.scaleInt scale * base ≤ Blocks.scaleInt scale * cut :=
    Int.mul_le_mul_of_nonneg_left
      (by simp only [hcutDef, sampledCut]; omega)
      (Blocks.scaleInt_pos scale).le
  have hseed : SupportWestWithNeighborMargin3 S.seed.support
      (Blocks.scaleInt scale * cut) := hbaseMargin.mono hcutOrder
  -- Step 8: the shortened arm length.
  have hshort : ((((repeats : ℤ) - delta).toNat : ℕ) : ℤ) + delta
      = (repeats : ℤ) := by
    have hwest := hpair.cut_west
    have heast := hpair.cut_east
    omega
  -- Step 9: splice, replay, and package the endpoint.
  obtain ⟨hybrid, finish, endpoint, hhybridProduces, hhybridRaw,
      hfinishProduces, hrows, hoccupied, hforbidden⟩ :=
    spliceAndReplay_toFigure7Forbidden3 data.critical.step hpair hseed
      data.critical.leading_run htemperature hshort htransport
  exact ⟨repeats, (((repeats : ℤ) - delta).toNat), shape, cut, delta,
    data.critical.before, hybrid, finish, endpoint, hpair, hshort, hgapPair,
    data.emptyUndefined, data.critical.leading_run.toFiniteProduces S, hshape,
    hpre, data.critical.step.not_before, hhybridProduces, hhybridRaw,
    hfinishProduces, hrows, hoccupied, hforbidden⟩

end ThreeD

end Negative

end Tile



end

-- source: Tile.Negative.ThreeD.Capstone
section

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

open Witness.T18

/-- The endpoint half of the three-dimensional contradiction: a spliced,
replayed Figure-7 endpoint cannot exist, at any macro-height.

Stated over exactly the data the three-dimensional selection capstone returns,
so it is neither vacuous nor circular — the occupied endpoint block is an input
produced by the replay, and the impossibility comes from clean mapping of the
decoded shape.

The endpoint lives in `ℤ³` and its macroblock is unrestricted in `z`; only the
horizontal projection of that macroblock is asked to lie in a Figure-7 exit
family.  This is the exact point at which the three-dimensional argument is
stronger than a planar transcription would be. -/
theorem false_of_figure7Forbidden_endpoint3
    {Label : Type*} [DecidableEq Label] {S : System 3 Label} {scale : ℕ+}
    {repeats short : ℕ} {cut delta : ℤ} {shape : Shape}
    {before hybrid finish : S.State}
    {R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue))}
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (hempty : R.EmptyUndefined)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hbefore : R.represented Blocks.SliceEmbedding.plane2In3 before.1 =
      shapeAssembly shape)
    (hsplice : S.FiniteProduces S.seedState hybrid)
    (hhybrid : hybrid.1 = Movies.hybridRaw context.firstDescriptor3.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1)
    (hreplay : S.FiniteProduces hybrid finish)
    (hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1)
    (hshort : (short : ℤ) + delta = (repeats : ℤ))
    {endpoint : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale finish.1
      (Blocks.blockIndex scale endpoint))
    (hforbidden : Figure7Forbidden repeats short
      (Blocks.SliceEmbedding.plane2In3.project
        (Blocks.blockIndex scale endpoint))) :
    False := by
  -- The sampled first descriptor is patched inside macro-row zero only; this
  -- is the single window property the arm classification consumes, and it is a
  -- macro-ROW fact, never a macro-height one.
  have hwindow : PatchedInBlockRowZero3 scale cut
      context.firstDescriptor3.toWindow :=
    fun _p hrow => context.firstDescriptor3_offRow hrow
  -- Decode the replay endpoint: a reachable target shape with exact, unequal
  -- arm backbones and no cooperative tail.
  obtain ⟨target, _hreachable, hrepresented, _htop, _hbottom, hnotail⟩ :=
    exists_unequalArmTarget_of_spliceReplay3 core hempty context hwindow
      hbefore hsplice hhybrid hreplay hrows hshort
  -- The two Figure-7 margins, read off the prefix cut inequalities.
  obtain ⟨hmargin, hgap⟩ := figureSevenMargins3 context hshort
  -- The endpoint state is producible: splice, then replay.
  have hfinishRun : S.FiniteProduces S.seedState finish :=
    Relation.ReflTransGen.trans hsplice hreplay
  -- `Figure7Forbidden` and `ThreeD.FigureSevenExit` are the same union of the
  -- three forbidden planar families -- the two Figure-7 arm exits plus the
  -- separate condition-(2) tail exit; no 3D clone of the predicate is
  -- introduced.
  have hexit : FigureSevenExit repeats short
      (Blocks.SliceEmbedding.plane2In3.project
        (Blocks.blockIndex scale endpoint)) := by
    rcases hforbidden with hupper | hlower | htail
    · exact Or.inl hupper
    · exact Or.inr (Or.inl hlower)
    · exact Or.inr (Or.inr htail)
  -- Whole-column emptiness: the drawn block and both `z = ±1` shadows alike.
  exact forbiddenReplayColumn3 core (hfinishRun.toProduces S) target
    hrepresented hnotail hmargin hgap hexit rfl hoccupied

/-- No temperature-one **three-dimensional** tile assembly system satisfies even
the production core of the source's Definition 2.1 with respect to the planar
Figure-4 witness `T18`, at any scale and under any block representation.

The simulator is read through the canonical plane `plane2In3`; it is not
assumed to stay in that plane, and its off-plane growth is eliminated by
derived cleanliness rather than excluded by hypothesis. -/
theorem no_temperatureOne_productionCore_of_T18_dim3
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (htemperature : S.TemperatureOne) :
    False := by
  obtain ⟨repeats, short, shape, cut, delta, before, hybrid, finish, endpoint,
    context, hshortEq, _hgap, hempty, _hbeforeRun, hbefore, _hpre, _hnotcrit,
    hsplice, hhybrid, hreplay, hrows, hoccupied, hforbidden⟩ :=
    exists_spliceReplay_figure7Forbidden_of_productionCore3 S scale R core
      htemperature
  exact false_of_figure7Forbidden_endpoint3 core hempty context hbefore hsplice
    hhybrid hreplay hrows hshortEq hoccupied hforbidden

/-- **The three-dimensional half of the source's Theorem 1.6.**  No
temperature-one three-dimensional tile assembly system simulates the
two-dimensional temperature-two witness `T18`, at any scale and under any block
representation.

`Simulation.Simulates` is Definition 2.4; its `equivalentProductions` field
yields Definition 2.1, whose production clauses are exactly the core refuted
above.  Discarding `follows` and `models` strengthens the refutation rather
than weakening it: what is contradicted is the least a simulator must do, so
every stronger notion of simulation is refuted along with it.

**Under which reading of Definition 2.1(3).**  The result is proved against
`Blocks.MapsCleanlyTo`, the library's *conservative typed repair* of the
source's clean-mapping clause, which measures the one-face allowance in the
simulator macrogrid before projection. The printed clause is stated with an
ill-typed cross-dimensional `f` and, read literally, places no bound on macro
-height at all. Every height claim this theorem rests on — height
confinement, no-diagonal-fuzz, the whole-column emptiness of the exit families
— is a theorem of the repaired predicate and **not** a literal consequence of
the printed formula. See the preamble of `ThreeD/Clean.lean`. Labelled per
`UNDERSTANDING.md:1111`: conservative repair, not transcription.

There is no finiteness hypothesis on the glue-label type: the counting step
draws its finite alphabet from the system's own finite `tileSet`, via
`Tile.Negative.ThreeD.FiniteAlphabet`.  `DecidableEq Label` is the only
instance argument, and neither the statement nor its chain carries a flatness,
off-slice-emptiness or macro-height hypothesis on the simulator.  The target
`T18` is of course planar; what is unassumed is planarity of the simulator. -/
theorem not_simulates_T18_of_temperatureOne_dim3_proof
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (htemperature : S.TemperatureOne) :
    ¬Tile.Simulation.Simulates R Blocks.SliceEmbedding.plane2In3 S
      Witness.T18.system := by
  intro hsim
  exact no_temperatureOne_productionCore_of_T18_dim3 S scale R
    hsim.equivalentProductions.productionCore htemperature

end ThreeD

end Negative

end Tile



end

section
open Tile in
open Tile.Negative in
open Tile.Negative.ThreeD in
open Tile.ATAM in
open Tile.Witness.T18 in
theorem solution :
    ∀ {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (htemperature : S.TemperatureOne),
    ¬Tile.Simulation.Simulates R Blocks.SliceEmbedding.plane2In3 S
      Witness.T18.system :=
  @Tile.Negative.ThreeD.not_simulates_T18_of_temperatureOne_dim3_proof
end
