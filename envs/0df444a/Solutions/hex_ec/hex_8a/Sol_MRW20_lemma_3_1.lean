-- Prove2me | solution 1 for MRW20.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-14T01:54:39.942914+00:00
-- url     : https://prove2.me/submissions/77b05f0c-a47a-4b04-8d37-748ef80c92c4

import Definitions.hex_1b.hex_24.Def_Tile_ATAM_Sequence
import Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun
import Definitions.hex_19.hex_b8.Def_Tile_ATAM_Replay
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_79.hex_a1.Def_Tile_ATAM_SingletonRoot
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
import Definitions.hex_c3.hex_fc.Def_Tile_MRW20_RouteRegion
import Definitions.hex_8c.hex_95.Def_Tile_MRW20_TwoWay
import Definitions.hex_78.hex_d1.Def_Tile_MRW20_ShieldLemmaProof
import Definitions.hex_b5.hex_fc.Def_Tile_MRW20_Init
import Definitions.hex_60.hex_fb.Def_Tile_MRW20_CaseBReset
import Definitions.hex_3c.hex_6e.Def_Tile_MRW20_SideRegion
import Definitions.hex_2b.hex_c6.Def_Tile_MRW20_ShieldConflict
import Definitions.hex_7b.hex_2a.Def_Tile_MRW20_ResetClaimR
import Definitions.hex_79.hex_2d.Def_Tile_MRW20_ShieldLemmaFull
import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility
import Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Theorems.hex_35.hex_63.Thm_MRW20_lemma_3_1_full

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

/-- A run preserves its initial raw configuration. -/
theorem isSubconfiguration (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    Configuration.IsSubconfiguration before.1 finish.1 := by
  induction run with
  | nil => exact Configuration.isSubconfiguration_refl _
  | @cons before finish placement rest enabled tail ih =>
      exact (S.canAttach_oneStep before placement.position placement.tile
        enabled).isSubconfiguration S |>.trans ih

end PlacementRun

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.Replay
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Exact-list form of `replayPositivePath`.  A collision-free positive-bond
route at temperature one produces the specified chronological placement list,
while retaining the endpoint and off-route equations used by later physical
protocols. -/
theorem placementRunPositivePath (S : System d Label)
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
      S.PlacementRun current (tail.map (placementOfNode S)) finish ∧
        (∀ node ∈ tail, finish.1 node.1 = some node.2) ∧
          ∀ p, p ∉ tail.map Prod.fst → finish.1 p = current.1 p := by
  induction tail using List.rec generalizing current parent with
  | nil => exact ⟨current, PlacementRun.nil current, by simp, by simp⟩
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
          refine ⟨finish, PlacementRun.cons hattach hnextFinish, ?_, ?_⟩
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

-- source: Tile.ATAM.Paths.Typed
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

namespace TypedWord

end TypedWord

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

end TypedPath

namespace TypedWord

variable {law : Model.InteractionLaw PortState}

end TypedWord

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

end TypedPath

namespace TypedRay

variable {law : Model.InteractionLaw PortState}

end TypedRay

/-- The core replay input `PositiveLabeledPath law parent tail` is exactly the chain
condition on `parent :: tail`. -/
theorem positiveLabeledPath_iff_isChain (law : Model.InteractionLaw PortState)
    (parent : Node d PortState) (tail : TypedWord d PortState) :
    PositiveLabeledPath law parent tail ↔
      (parent :: tail).IsChain (PositiveRouteStep law) := by
  induction tail generalizing parent with
  | nil =>
      exact ⟨fun _ => List.isChain_singleton parent, fun _ => .nil parent⟩
  | cons child rest ih =>
      rw [List.isChain_cons_cons, ← ih]
      constructor
      · intro h
        cases h with
        | cons hstep hrest => exact ⟨hstep, hrest⟩
      · rintro ⟨hstep, hrest⟩
        exact .cons hstep hrest

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.ATAM.Paths.Anchored
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **PATH2 (finite).** At temperature one, a path anchored at a legal state `α` is
realised by an exact chronological `PlacementRun` from `α` whose placement list is the
node list of `P`.  The final state `β` satisfies `β = α ∪ asm P`: each node is placed with
its tile and every cell off `P` is unchanged. -/
theorem anchored_placementRun (S : System d Label) (htemperature : S.TemperatureOne)
    {α : S.State} {parent : Node d (GluePort Label)}
    {P : TypedPath d S.glue.interactionLaw} (h : Anchored S α parent P) :
    ∃ β : S.State,
      S.PlacementRun α (P.nodes.map (System.placementOfNode S)) β ∧
        S.FiniteProduces α β ∧
          (∀ n ∈ P.nodes, β.1 n.1 = some n.2) ∧
            ∀ p, p ∉ P.nodes.map Prod.fst → β.1 p = α.1 p := by
  have hchain : PositiveLabeledPath S.glue.interactionLaw parent P.nodes := by
    rw [positiveLabeledPath_iff_isChain, List.isChain_cons]
    refine ⟨?_, P.chain⟩
    intro y hy
    rw [List.head?_eq_head P.ne_nil, Option.mem_some_iff] at hy
    subst y
    exact h.parent_step
  rcases System.placementRunPositivePath S htemperature α parent P.nodes
      h.parent_occupied hchain P.nodup h.inventory h.vacant with
    ⟨β, hrun, hplaced, hoff⟩
  exact ⟨β, hrun, hrun.toFiniteProduces S, hplaced, hoff⟩

namespace RayAnchored

variable {S : System d Label} {α : S.State} {parent : Node d (GluePort Label)}
  {r : TypedRay d S.glue.interactionLaw}

end RayAnchored

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.MRW20.TwoWay
section

namespace Tile

namespace MRW20

namespace TwoWay

open Geometry Geometry.Planar ATAM ATAM.Paths Route

variable {Label : Type*} [DecidableEq Label]

section Steps

variable {law : Model.InteractionLaw (GluePort Label)}

end Steps

section Grow

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

end Grow

section RouteFacts

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end RouteFacts

section Common

variable {S : System 2 Label}

section Defs

variable (P : TypedPath 2 S.glue.interactionLaw) (i j k : ℕ)

end Defs

variable {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Common

section Witness

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 34, fragility in the conflict branch** (mrw. 1751–1752, 1769–1770): the appended
anchored path produces `σ ∪ W` from the seed, which carries `z.2 ≠ type(P_a)` at `pos(P_a)`. -/
theorem lastNode_fragile (htemperature : S.TemperatureOne) {parent : Node 2 (GluePort Label)}
    {W : TypedPath 2 S.glue.interactionLaw} (hW : SeedAnchored S parent W)
    {z : Node 2 (GluePort Label)} (hz : z ∈ W.nodes) {a : ℕ} (ha : a < P.nodes.length)
    (hpos : z.1 = pathPos P a) (hne : z.2 ≠ (pathNode P a).2) : FragilePath S P := by
  obtain ⟨β, -, hfin, hon, -⟩ := anchored_placementRun S htemperature hW
  refine ⟨β, hfin, pathNode P a, ?_, z.2, ?_, hne⟩
  · rw [pathNode_eq_getElem P ha]; exact List.getElem_mem ha
  · rw [show (pathNode P a).1 = z.1 from hpos.symm]; exact hon z hz

end Witness

section Main

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Main

end TwoWay

end MRW20

end Tile



end

-- source: Tile.MRW20.ShieldConflict
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

open Route TwoWay

variable {Label : Type*} [DecidableEq Label]

/-- Forgetting the local geometric data gives the existing fragility predicate. -/
theorem ShieldConflictWitness.fragile
    {S : System 2 Label} (htemperature : S.TemperatureOne)
    {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
    {h : IsShield S P i j k} (hw : ShieldConflictWitness h) :
    FragilePath S P := by
  rcases hw with
    ⟨Q, _hQ, parent, W, hW, hWnodes, z, hz, r, _hrlo, hrhi, hpos, htype⟩
  exact TwoWay.lastNode_fragile htemperature hW
    (by rw [hWnodes]; exact List.mem_append_right _ hz)
    (by have := h.lt_len; omega) hpos htype

namespace Route

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.ShieldLemmaFull
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Adapters

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Adapters

/-- The repaired Lemma 3.1 gives the old `ShieldLemmaStatement` (pumpable with vector, or
fragile): a workspace conflict witness makes `P` fragile. -/
theorem shieldLemmaStatement_of_full (hfull : ShieldLemmaFullStatement Label) :
    ShieldLemmaStatement Label := by
  intro S htemperature P hP i j k h
  rcases hfull S htemperature P hP i j k h with hp | hw
  · exact Or.inl hp
  · exact Or.inr (hw.fragile htemperature)

end MRW20

end Tile



end

theorem solution.{u} {Label : Type u} [DecidableEq Label] :
    ∀ (S : Tile.ATAM.System 2 Label), S.TemperatureOne →
      ∀ (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw), Tile.MRW20.ProduciblePath S P →
        ∀ (i j k : ℕ), Tile.MRW20.IsShield S P i j k →
          (∃ (p q : ℕ) (hpq : p < q) (hq : q < P.nodes.length),
              Tile.MRW20.PumpsAt S P p q hpq hq ∧
                Tile.MRW20.pathPos P q - Tile.MRW20.pathPos P p =
                  Tile.MRW20.pathPos P j - Tile.MRW20.pathPos P i) ∨
            Tile.MRW20.FragilePath S P :=
  Tile.MRW20.shieldLemmaStatement_of_full MRW20.lemma_3_1_full
