-- Prove2me | solution 1 for Tile.Construction.Family.GateFibre3.z10b_free
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:44:03.786299+00:00
-- url     : https://prove2.me/submissions/f5a4530d-4cc2-4760-9d0e-9dcb354653bf

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Definitions.hex_22.hex_71.Def_Tile_Construction_Labels_LabelOwnershipR1FrameZero
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Race.Race55SourcePorts
section

set_option autoImplicit false

namespace Tile.Construction.Race.Race55Source

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The claim launch shares the unprefixed climb interface. -/
theorem climb_spelling : baseSpell .climb = "c43-r1-win-climb[in]" := (rfl)

end Tile.Construction.Race.Race55Source



end

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : Tile.Construction.Labels.DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

end Tile.Construction.FrameZero.ReaderDrop



end

-- source: Tile.Construction.Labels.LabelOwnershipR1FrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1FrameZero

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Each source generator satisfies its own face-indexed emission grammar. -/
theorem emits_sound (F : Tile.Construction.Family.Family String) :
    F.FaceLabelsIn (Emits F) := by
  intro i e l h
  exact ⟨i, h⟩

/-- A source union emits on a face through one of its two summands. -/
theorem union_sound (F G : Tile.Construction.Family.Family String)
    (P Q : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun e l => P e l ∨ Q e l) := by
  intro i e l h
  cases i with
  | inl i => exact Or.inl (hF i e l h)
  | inr i => exact Or.inr (hG i e l h)

/-- The complete structural base obeys the seed/DROP/core grammar. This
follows the source union constructor, without a stock or codebook check. -/
theorem base_sound : Tile.Construction.FrameZero.Z10BStructural.base.FaceLabelsIn sourceAllows := by
  exact union_sound _ _ _ _ (emits_sound _)
    (union_sound _ _ _ _ (emits_sound _) (emits_sound _))

/-- Every installed frame obeys the transported source grammar. The proof
inverts the option map on one generator face, without inspecting stock. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).FaceLabelsIn (allows j) := by
  intro i e l h
  change (Tile.Construction.FrameZero.Z10BStructural.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  obtain ⟨a, ha, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, base_sound i _ a ha, hl⟩

end Tile.Construction.Labels.LabelOwnershipR1FrameZero



end

-- source: Tile.Construction.Family.GateFibre3
section

open Tile.Construction.Return.CdNativeJ (gateTile)

set_option autoImplicit false

namespace Tile.Construction.Family.GateFibre3

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

open Tile.Construction.Native.QT (rhoPow)

theorem climbLabel_eq (s frame : Fin 4) :
    climbLabel s frame = G ++ (toString s.val ++ Tile.Construction.Frames.Frozen.suffix frame) := by
  unfold climbLabel Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
  rw [Tile.Construction.Race.Race55Source.climb_spelling]
  have h : G = "c43-r1-win-climb[in]" ++ "#side" := by decide
  rw [h]
  simp only [String.append_assoc]

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

theorem gList_eq : G.toList = gList := by decide

theorem Head.ne {ℓ : String} (h : Head ℓ) (s frame : Fin 4) :
    ℓ ≠ climbLabel s frame := by
  obtain ⟨k, hk, c, hc, hne⟩ := h
  intro he
  apply hne
  rw [← hc, he, climbLabel_eq, String.toList_append, gList_eq,
    List.getElem?_append_left (by simpa using hk)]

theorem Head.append {ℓ : String} (h : Head ℓ) (x : String) : Head (ℓ ++ x) := by
  obtain ⟨k, hk, c, hc, hne⟩ := h
  refine ⟨k, hk, c, ?_, hne⟩
  rw [String.toList_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

theorem head_at (ℓ : String) (k : Nat) (hk : k < 25)
    (hkn : ℓ.toList[k]? ≠ none) (hkd : ℓ.toList[k]? ≠ gList[k]?) : Head ℓ := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hkn
  exact ⟨k, hk, c, hc, fun h => hkd (by rw [hc, h])⟩

theorem faceHead_union {F G : Family String} (hF : FaceHead F) (hG : FaceHead G) :
    FaceHead (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceHead_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Head l) :
    FaceHead F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

/-- Every LEG source port spells in `c43-word-`. -/
theorem leg_head (l : Tile.Construction.Labels.LegSource.Label) :
    Head (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> simp only [Tile.Construction.Labels.LegSource.spell] <;> ((
                                                                                   first
                                                                                       | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                                                                       | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_head : Head Tile.Construction.FrameZero.Seed.privateRootGlue := by
  (dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]; try simp only [])
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

/-- **Seed block.** Every face of the Z10B seed block has a separating head. -/
theorem seed_head : FaceHead Tile.Construction.FrameZero.Seed.family := by
  apply faceHead_of_stock
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Head l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_head m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_head .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_head)

section Drop

open Tile.Construction.Prefix.DropSource

/-- The DROP7 relabel: `c43-r1-DRP7:…` (separated at position 10) or
`DRP7:…` (separated at position 0). -/
theorem prefix_head (g : String) : Head (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ((
        first
            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))
  · ((
        first
            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

theorem bridge_head (g : String) (k : Nat) : Head (bridgeLabel g k) := by
  simp only [bridgeLabel]
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

theorem oldLaunch_head : Head (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

theorem portLabel_head : Head Tile.Construction.Labels.DRPString.portLabel := by
  simp only [Tile.Construction.Labels.DRPString.portLabel]
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

theorem private_prefix_head (g : String) : Head ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

/-- **Old DROP7 writer.** Read off the source fibre lemma: a face label
without a separating head would avoid every writer spelling, so its fibre
would be empty. -/
theorem old_head : FaceHead Tile.Construction.FrameZero.Drop.oldFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_head g))
    (fun g k hg => hn (hg ▸ bridge_head g k))
    (fun hg => hn (hg ▸ oldLaunch_head))] at hm
  exact Finset.notMem_empty _ hm

/-- **Private DROP7 writer**, by the same fibre argument. -/
theorem private_head : FaceHead Tile.Construction.FrameZero.Drop.privateFamily := by
  apply faceHead_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_head))
    (fun g hg => hn (hg ▸ private_prefix_head g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block.** -/
theorem drop_head : FaceHead Tile.Construction.FrameZero.Drop.family :=
  faceHead_union old_head private_head

end Drop

/-- Every Q6 station spelling has a separating head. -/
theorem q6_label_head (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Head (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
                    Tile.Construction.Prefix.Spelling.northPortSpell,
                    Tile.Construction.Prefix.Spelling.northBase]; try simp only []) <;> ((
                                                                                            first
                                                                                                | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))
  | downDown l =>
    (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; try simp only [])
    ((
        first
            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
                    Tile.Construction.Prefix.Spelling.guidePortSpell]; try
                    simp only []) <;> ((
                                          first
                                              | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))
  | _ =>
    (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; try simp only [])
    ((
        first
            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

/-- Every PROBE station spelling has a separating head. -/
theorem probe_label_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Head (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
                    Tile.Construction.Prefix.ProbeReader.northPortSpell,
                    Tile.Construction.Prefix.ProbeReader.northBase]; try simp only []) <;> ((
                                                                                               first
                                                                                                   | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                                                                                   | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
                    Tile.Construction.Prefix.ProbeReader.guidePortSpell]; try
                    simp only []) <;> ((
                                          first
                                              | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                              | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))
  | _ =>
    (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]; try simp only [])
    ((
        first
            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
            | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

theorem reset_namespace_head (l : String) :
    Head (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  (dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only [])
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

theorem reset_first_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
                  Tile.Construction.Prefix.WorkingReset.resetEntry,
                  Tile.Construction.Prefix.WorkingReset.namespaceReset]; try
                  simp only []) <;> ((
                                        first
                                            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

theorem reset_final_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Head (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
                  Tile.Construction.Prefix.WorkingReset.returnEntry,
                  Tile.Construction.Prefix.WorkingReset.namespaceReset]; try
                  simp only []) <;> ((
                                        first
                                            | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                            | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

theorem reset_edge_head (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    Head (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  (dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only [])
  ((
      first
          | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
          | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

/-- Every working-reset role face has a separating head. -/
theorem reset_role_head (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : Head l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_final_head _
      | with_reducible exact reset_edge_head _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_head _
      | with_reducible exact reset_namespace_head _

theorem return_port_head (a : Tile.Construction.Prefix.Return.Port) :
    Head (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab]; try simp only []) <;> ((
                                                                                  first
                                                                                      | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                                                                      | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

theorem probe_reset_port_head (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Head (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_head (.north (.lo (!b) .head 3))
  | _ => (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; try simp only []); ((
                                                                                           first
                                                                                               | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                                                                               | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

theorem seal_port_head (a : Tile.Construction.Prefix.SealLN.Port) :
    Head (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_head (.north (.lo false .head 3))
  | _ => (dsimp only [Tile.Construction.Prefix.SealLN.spell,
          Tile.Construction.Prefix.SealLN.oddNamespace,
          Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]; try simp only []); ((
                                                                                    first
                                                                                        | (apply head_at _ 7 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 0 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 9 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 8 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 10 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 4 (by decide) <;> (simp [String.toList_append]; done))
                                                                                        | (apply head_at _ 11 (by decide) <;> (simp [String.toList_append]; done))))

/-- **Core.** Every face of each of the six core components has a separating
head; the PROBE repair only appends `#side0` on `yp`. -/
theorem core_head : FaceHead Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_head m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_head r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_head m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_head m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        Head m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_head a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbase _ m hm).append _
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_head m

end FLCZ10B

open FLCZ10B in
/-- **`.z10b` is free of the gate label**, every frame. -/
theorem z10b_free_proof (s frame j : Fin 4) : ClimbFree s frame (.z10b j) := by
  intro i e l h
  obtain ⟨a, ha, rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e l
      h
  have hz : Head a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact seed_head k _ a hk
    · exact drop_head k _ a hk
    · exact core_head k _ a hk
  exact (hz.append (Tile.Construction.Frames.Frozen.suffix j)).ne s frame

section Seed

open Tile.Construction.Family.Seed

end Seed

section Drp

open Tile.Construction.Labels.DRPString

open Tile.Construction.Seed.RootedNative (Pre)

end Drp

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPNative cbpLft CBPCodebookNamespaced Pre)

end CBP

section Q6E

end Q6E

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section Race55

open Tile.Construction.Race.Race55Source

end Race55

section RetC

open Tile.Construction.Return.SourceDecomposition

open Tile.Construction.Return.Generated (Label)

end RetC

section Fibre

open Tile.Construction.Return.Generated (Label)

open Tile.Construction.Family.GateFibre2 (CbpEvenTemplates CbpOddTemplates CbpEvenPrivate CbpOddPrivate)

end Fibre

section Asm2

open Tile.ATAM.R5Service (Macro)

open Tile.Construction.Return.Generated (Label inventoryTileAt cprimeIn)

open Tile.Construction.Return.RetNativeJ (rotD)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Labels.CDprime (Port sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Asm2

end Tile.Construction.Family.GateFibre3



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.GateFibre3 in
open Tile.Construction.Return.CdNativeJ (gateTile) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Seed.RootedNative (NoStartIn) in
open Tile.Construction.Native.QT (rhoPow) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvControl in
open Tile.Construction.Travel.TrvReader in
open Tile.Construction.Travel.TrvStore in
open Tile.Construction.Travel.TrvReturn in
open Tile.Construction.Travel.TrvGuide in
open Tile.Construction.Travel.TrvStation in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Passes.Delay.Core in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Control in
open Tile.Construction.Passes.Lift.Lft1Spelling in
open Tile.Construction.Passes.Lift.Lft1Reader in
open Tile.Construction.Passes.Lift.Lft1Store in
open Tile.Construction.Passes.Lift.Lft1Return in
open Tile.Construction.Passes.Lift.Lft1Guide in
open Tile.Construction.Passes.Lift.Lft1Station in
open Tile.Construction.Passes.Lift.Lft1Route in
open Tile.Construction.Passes.Lift.Lft1Shear in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdm.Core in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdn.Core in
open Tile.Construction.Family.F0TaggedCore in
open Tile.Checker.TreeStock (xm xp ym yp zm zp) in
open Tile.Construction.Prefix.DropSource in
open FLCZ10B in
theorem solution :
    ∀ (s frame j : Fin 4),
    ClimbFree s frame (.z10b j) :=
  @Tile.Construction.Family.GateFibre3.z10b_free_proof
end
