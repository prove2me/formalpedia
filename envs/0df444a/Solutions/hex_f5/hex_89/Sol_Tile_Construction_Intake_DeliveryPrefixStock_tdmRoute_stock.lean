-- Prove2me | solution 1 for Tile.Construction.Intake.DeliveryPrefixStock.tdmRoute_stock
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:53:26.00029+00:00
-- url     : https://prove2.me/submissions/9d0f37e6-9147-44ee-b9b6-81c91582399f

import Definitions.hex_27.hex_b4.Def_Tile_Construction_Family_FProbeTdm_grp
import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0
import Definitions.hex_e8.hex_74.Def_Tile_Construction_Family_FProbeHeadsL
import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Theorems.hex_5b.hex_cc.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_probe_headIn
import Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff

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

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.LabelOwnershipCore
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry

namespace Family

/-- A label rejected by a family's grammar on the queried face has empty fibre.
Stock membership supplies a generator witness to which the contract applies. -/
theorem fibre_eq_empty_of_faceLabelsIn
    {Label : Type} [DecidableEq Label]
    {F : Family Label} {P : Direction 3 → Label → Prop}
    (hF : F.FaceLabelsIn P) (e : Direction 3) (l : Label)
    (hl : ¬ P e l) :
    F.fibre e (some l) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, he⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  apply hl
  apply hF i e l
  rw [hi]
  exact he

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.F0TaggedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0TaggedCore

open Tile.Checker.FiniteSingletonTrace

theorem stock_plainTagged_image (F : Family String) :
    (plainTagged F).stock =
      F.stock.image (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String)) := by
  exact Tile.Construction.Family.Family.stock_lift (FrameAction.tag0 String) F

theorem mem_plainTagged_iff (F : Family String) (t : PhysicalTile 3 FGlue) :
    t ∈ (plainTagged F).stock ↔
      ∃ s ∈ F.stock,
        Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) s = t := by
  rw [stock_plainTagged_image]
  exact Finset.mem_image

end Tile.Construction.Family.F0TaggedCore



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Tdm.PassFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.PassFamily

open Tile.ATAM Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

namespace Guide

open Tile.Construction.Passes.Tdm.GuideFamily

open Tile.Construction.Passes.Fan.StructuralGuide (toward prevPoint thisPoint)

end Guide

open Tile.Construction.Passes.Tdm.StationShear

open Tile.Construction.Passes.Tdm.ForkFamily

open Tile.Construction.Passes.Tdm.RouteShear

theorem component_stock :
    componentFamily.stock =
      ((shearedStationFamily.stock ∪ Guide.family.stock) ∪ forkFamily.stock) ∪
        shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

theorem route_mem_component {t : PhysicalTile 3 String}
    (ht : t ∈ shearedRouteFamily.stock) : t ∈ componentFamily.stock := by
  simp [component_stock, ht]

end Tile.Construction.Passes.Tdm.PassFamily



end

-- source: Tile.Construction.Family.F0Four
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Four

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem stock :
    family.stock =
      ((trvTagged.stock ∪ dlyTagged.stock) ∪ lftTagged.stock) ∪
        tdmTagged.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_stock_iff (t : PhysicalTile 3 FGlue) :
    t ∈ family.stock ↔
      t ∈ trvTagged.stock ∨ t ∈ dlyTagged.stock ∨
      t ∈ lftTagged.stock ∨ t ∈ tdmTagged.stock := by
  simp [stock]

end Tile.Construction.Family.F0Four



end

-- source: Tile.Construction.Family.F0
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem tagged_stock :
    taggedFamily.stock =
      Tile.Construction.Family.F0Four.family.stock ∪ tdnTagged.stock := by
  simp [taggedFamily, Tile.Construction.Family.Family.stock_union]

/-- The original source-frame image is retained as a separate API. -/
theorem stock_baseFamily (j : Fin 4) :
    (baseFamily j).stock =
      (taggedFamily.stock.image
          ((FrameAction.standard String).rotateTile j)).image
        (Tile.ATAM.GlueLift.liftTile render) := by
  rw [baseFamily, Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame]

/-- Membership in an unextended source frame is exactly its generator image. -/
theorem mem_stock_baseFamily_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (baseFamily j).stock ↔
      ∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t := by
  rw [stock_baseFamily]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hut⟩
    subst u
    exact ⟨s, hs, hut⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hst⟩

/-- Every original generator is installed in its family. -/
theorem base_stock_subset (j : Fin 4) : (baseFamily j).stock ⊆ (family j).stock :=
  Finset.Subset.refl _

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.Family.ApexSeamF0GuideFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Family.ApexSeamF0GuideFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The unchanged guide face of every old terminal fork (as in `P5SeamRuntimePreservation`). -/
theorem oldFork_guide (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm) =
      some (Tile.Construction.Frames.Frozen.label j (guideLabel p)) := by
  fin_cases j <;> cases p <;> decide +kernel

/-- Both guide labels end in `]`. -/
theorem guideLabel_last : ∀ p : Bool, (guideLabel p).toList.getLast? = some ']' := by
  decide +kernel

theorem frameTile_apply (s : Fin 4) (t : PhysicalTile 3 String) (d : Direction 3) :
    frameTile s t d =
      (t (((FrameAction.standard String).rotDir s).symm d)).map
          (Tile.Construction.Frames.Frozen.label s) := by
  simp only [frameTile, GlueLift.liftTile_apply, FrameAction.rotateTile_apply, Option.map_map]
  congr 1
  funext l
  simp only [Function.comp, FrameAction.tag0, FrameAction.standard_rotLabel, FrameAction.tagAdd,
    Equiv.coe_fn_mk, zero_add, Tile.Construction.Family.F0TaggedCore.render,
        Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix]
  split_ifs <;> simp [String.append_assoc]

/-- **No guide-free source tile is a deleted key in any frame.** -/
theorem frameTile_not_delete6 (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : ∀ e l, t e = some l → GuideFree l) : ¬ Delete6 (frameTile s t) := by
  rintro ⟨side, p, _, he⟩
  have hf := congrFun he (Tile.Construction.Race.Race55Source.rot (side + 2)
      Tile.Checker.TreeStock.xm)
  rw [oldKey, oldFork_guide, frameTile_apply] at hf
  obtain ⟨l, hl, hlab⟩ := Option.map_eq_some_iff.mp hf
  exact ht _ l hl s (side + 2) p hlab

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

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

end Tile.Construction.Family.ApexSeamF0GuideFree



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

/-- A smaller head set has a smaller namespace. -/
theorem headIn_mono {H H' : List String} {ℓ : String} (h : HeadIn H ℓ) (hs : ∀ p ∈ H, p ∈ H') :
    HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hs p hp, hpre⟩

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem lastChar_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) :
    lastChar (label j ℓ) = some (digit j) := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem digit_ne_rbracket {j : Fin 4} (hj : j ≠ 0) : digit j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_injective {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) (h : digit j = digit j') :
    j = j' := by
  fin_cases j <;> fin_cases j'
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hj' | exact absurd h (by decide)

/-- **A closed source label framed in any frame never equals a non-closed source label framed
in a nonzero frame.** -/
theorem label_ne_of_closed {j j' : Fin 4} (hj' : j' ≠ 0) {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' ≠ some ']') : label j ℓ ≠ label j' ℓ' := by
  intro h
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj : j = 0
  · subst hj
    rw [Tile.Construction.Frames.Frozen.label_zero] at h
    have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
    exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
  · have h1 : some (digit j) = some (digit j') := by
      rw [← lastChar_label hj, ← lastChar_label hj', h]
    have hjj := digit_injective hj hj' (Option.some.inj h1)
    subst hjj
    have hℓℓ := Tile.Construction.Frames.Frozen.label_injective j h
    subst hℓℓ
    exact hℓ' hℓ0

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.Platform.TileNumbering
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.TileNumbering

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory

/-- Membership in the installed platform records the physical six-key replacement. -/
theorem mem_platform_iff (tile : R5Tile) :
    tile ∈ platform.tileSet ↔
      (tile ∈ r5Inventory.stock ∧ ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
          tile) ∨
        ∃ j p, j ≠ 2 ∧ tile = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p := by
  change tile ∈ installedInventory.stock ↔ _
  exact Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff tile

/-- An old installed tile survives when it is not one of the deleted keys. -/
theorem mem_platform_of_mem_old_stock (tile : R5Tile)
    (hstock : tile ∈ r5Inventory.stock)
    (hkeep : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 tile) :
    tile ∈ platform.tileSet :=
  (mem_platform_iff tile).2 (Or.inl ⟨hstock, hkeep⟩)

end Tile.Construction.Platform.TileNumbering



end

end

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem old_mem_star (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (he : t ∉ E) :
    t ∈ starInventory.stock := (mem_star_iff t).mpr (Or.inl ⟨ht,he⟩)

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogForeign
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Family.FamiliesSmall.legKeys

theorem foreign_framed (F : Tile.Construction.Family.Family String)
    (hF : F.FaceLabelsIn (fun _ s => ∃ a k, Separated a ∧
        Tile.Construction.Labels.SourceSpell.frame a k = s)) :
    Foreign F := by
  constructor
  · intro q j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hF
    rintro ⟨a,k,ha,h⟩
    exact ha.1 q j k h.symm
  · intro μ p j e
    apply Tile.Construction.Family.Family.fibre_eq_empty_of_faceLabelsIn hF
    rintro ⟨a,k,ha,h⟩
    exact ha.2 μ p j k h.symm

end Tile.Construction.Passes.Delay.DepositCatalogForeign



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

omit [DecidableEq L'] in
theorem segG_succ (lo : Bool → List EntR) (w : List EntR)
    (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n m : ℕ) :
    segG lo w M n (m + 1) =
      (lo (decide (m + 1 = n)) ++ w).map (mvS M (sh32 (m : ℤ))) ++ segG lo w M n m := by
  simp [segG, List.range_succ, List.reverse_append]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem relabel_setFaceR (g : LR → String) (t : PhysicalTile 3 LR) (d : Direction 3)
    (o : Option LR) :
    relabel g (setFaceR t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceR, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem serialTile_relabel (g : LR → String) (xs : List Pt) (producer : Pt) (incoming : LR)
    (edge : ℕ → LR) (finalPort : Option (Direction 3 × LR)) (i : Fin xs.length) :
    relabel g (serialTileR xs producer incoming edge finalPort i) =
      Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer (g incoming) (g ∘ edge)
        (finalPort.map fun x => (x.1, g x.2)) i := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile, serialTileR, relabel,
    Tile.Construction.Passes.Lift.Lft1Route.point, Tile.Construction.Passes.Lift.Lft1Route.prior,
    Tile.Construction.Passes.Tdm.RouteFamily.point, Tile.Construction.Passes.Tdm.RouteFamily.prior]
  cases finalPort with
  | none => split_ifs <;> simp_all
  | some fp => split_ifs <;> simp_all

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem tilesEqR_sound : ∀ {A B : List (PhysicalTile 3 LR)}, tilesEqR A B = true → A = B
  | [], [], _ => rfl
  | a :: A, b :: B, h => by
    simp only [tilesEqR, Bool.and_eq_true] at h
    rw [tileEqR_sound h.1, tilesEqR_sound h.2]
  | [], _ :: _, h => by simp [tilesEqR] at h
  | _ :: _, [], h => by simp [tilesEqR] at h

theorem blk_T : tilesEqR (eT.map EntR.t) (rT.map roleTileL) = true := by decide +kernel

theorem blk_Lt : tilesEqR ((eLo true).map EntR.t) ((rLo true).map roleTileL) = true := by
  decide +kernel

theorem blk_Lf : tilesEqR ((eLo false).map EntR.t) ((rLo false).map roleTileL) = true := by
  decide +kernel

theorem blk_W : tilesEqR (eW.map EntR.t) (rW.map roleTileL) = true := by decide +kernel

theorem blk_H : tilesEqR (eH.map EntR.t) (rH.map roleTileL) = true := by decide +kernel

/-- **The five fixed blocks are the role blocks.** -/
theorem blocks_roles : eT.map EntR.t = rT.map roleTileL ∧
    (∀ f, (eLo f).map EntR.t = (rLo f).map roleTileL) ∧
    eW.map EntR.t = rW.map roleTileL ∧ eH.map EntR.t = rH.map roleTileL :=
  ⟨tilesEqR_sound blk_T, fun f => match f with
    | true => tilesEqR_sound blk_Lt
    | false => tilesEqR_sound blk_Lf, tilesEqR_sound blk_W, tilesEqR_sound blk_H⟩

theorem flatMap_replicate_flatten {α β : Type} (f : α → List β) (l : List α) :
    ∀ n : ℕ, (List.replicate n l).flatten.flatMap f = (List.replicate n (l.flatMap f)).flatten
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, List.flatten_cons, List.flatMap_append,
      flatMap_replicate_flatten f l n]

/-- **The source role order, by blocks.** -/
theorem shearedRoleOrder_blocks (n0 : ℕ) :
    shearedRoleOrder n0 = rT ++ rLo true ++ rW ++
      (List.replicate n0 (rLo false ++ rW)).flatten ++ rH := by
  simp only [shearedRoleOrder, routeRoleOrder, firstBlock, middleBlock, List.flatMap_append,
    flatMap_replicate_flatten, rT, rLo, rW, rH, if_true, Bool.false_eq_true, if_false,
    List.append_assoc]

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

omit [DecidableEq L'] in
theorem map_snd_mvS (M : PhysicalTile 3 LR → PhysicalTile 3 L') (s : Pt) (L : List EntR) :
    (L.map (mvS M s)).map Prod.snd = (L.map EntR.t).map M := by
  simp [mvS, List.map_map, Function.comp_def]

omit [DecidableEq L'] in
theorem segG_snd (M : PhysicalTile 3 LR → PhysicalTile 3 L') :
    ∀ m n : ℕ, m ≤ n → (segG eLo eW M n m).map Prod.snd =
      ((if m = n ∧ 1 ≤ n then
          (Tile.Construction.Passes.Tdn.RouteJ.rLo true ++ rW) ++
            (List.replicate (m - 1) (rLo false ++ rW)).flatten
        else (List.replicate m (rLo false ++ rW)).flatten).map roleTileL).map M
  | 0, n, _ => by
    have h0 : ¬ (0 = n ∧ 1 ≤ n) := by omega
    rw [if_neg h0]; simp [segG]
  | m + 1, n, hm => by
    rw [segG_succ, List.map_append, segG_snd M m n (by omega)]
    obtain ⟨-, hLo, hW, -⟩ := blocks_roles
    simp only [List.map_append, map_snd_mvS, hLo, hW]
    have h2 : ¬ (m = n ∧ 1 ≤ n) := by omega
    rw [if_neg h2]
    by_cases h : m + 1 = n
    · rw [show decide (m + 1 = n) = true by simp [h], if_pos ⟨h, by omega⟩]
      simp only [Nat.add_sub_cancel, List.map_append, List.append_assoc]
    · rw [show decide (m + 1 = n) = false by simp [h], if_neg (by omega)]
      simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.append_assoc]

/-- **The tiles of the route over `n` stations, in order, are the source
roles `shearedRoleOrder (n - 1)`** (one first and `n - 1` middle segments). -/
theorem routeBody_roles (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) (hn : 1 ≤ n) :
    (routeBody M n).map Prod.snd = ((shearedRoleOrder (n - 1)).map roleTileL).map M := by
  obtain ⟨hT, -, -, hH⟩ := blocks_roles
  rw [routeBody, List.map_append, List.map_append, map_snd_mvS, map_snd_mvS, hT, hH,
    segG_snd M n n le_rfl, if_pos ⟨rfl, hn⟩, shearedRoleOrder_blocks]
  simp only [List.map_append, List.append_assoc]

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogSources
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The shared grammar includes every reset token, not only its reachable
live cases; INVALID spellings remain explicit in the upstream parser. -/
theorem query_stem (q : Query) : QueryStem (querySpell q) := by
  cases q with
  | reset μ p t =>
    cases t with
    | live k => exact live_reset_query μ p k
    | dormant s => exact dormant_reset_query μ p s
  | tail μ p k => exact tail_query μ p k
  | excursion μ p ph b f z n => exact excursion_query μ p ph b f z n

theorem query_rendered_stem (q : Query) (j : Fin 4) : QueryStem (framedQuery q j) := by
  have h := query_stem q
  unfold framedQuery Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem gate_rendered_stem (μ : Mode) (p : Parity) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase μ p,j)) := by
  have h := gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

theorem head_separated (s : String) (hs : Head s) : Separated s := by
  constructor
  · intro q j k
    exact Ne.symm ((hs.frame k).ne_query (query_rendered_stem q j))
  · intro μ p j k
    exact Ne.symm ((hs.frame k).ne_query (gate_rendered_stem μ p j))

end Tile.Construction.Passes.Delay.DepositCatalogSources



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

end Tile.Construction.Passes.Delay.DepositSignature



end

-- source: Tile.Construction.Passes.Delay.DepositTdmBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTdmBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

theorem modeSpell_stem {a : String} (h : PrefixHead a) (μ : Mode) : PrefixHead (modeSpell μ a) :=
  h.append _

theorem baseLab_stem (μ : Mode) (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.baseLab μ family fields) := by
  have h := ((((hf.append (String.intercalate "," fields)).append "]").append "]]").append
    (if μ then "~T" else "~D"))
  simpa only [Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
      modeSpell,
    String.append_assoc] using h

theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  baseLab_stem _ _ _ hf

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _ hf

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.lo j μ p k) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdm.North.lo,
      Tile.Construction.Passes.Tdm.North.localLab,
    Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
        Tile.Construction.Passes.Tdm.North.stateName,
    parityName,passName,modeSpell]
  all_goals simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (try simp only [Bool.false_eq_true, ↓reduceIte,
                   ← String.append_assoc, String.reduceAppend]
                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))) | apply PrefixHead.append))))

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.sa j μ p b) := by
  apply localLab_stem
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : PrefixHead (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n
        o) := by
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    PrefixHead (guidePortSpell j p g) := by
  cases g <;> dsimp only [guidePortSpell] <;> (open Tile.Construction.Passes.Delay.Control in (
                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                     ← String.append_assoc, String.reduceAppend]
                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                           (by decide +kernel))) | apply PrefixHead.append))))

theorem shearSpelling_stem (c : String) (k : Nat) :
    PrefixHead (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  (open Tile.Construction.Passes.Delay.Control in (
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply PrefixHead.append))))

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName]
  all_goals apply modeSpell_stem
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (try simp only [Bool.false_eq_true, ↓reduceIte,
                   ← String.append_assoc, String.reduceAppend]
                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))) | apply PrefixHead.append))))

theorem delay_lo_stem (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState) (n : Nat) :
    PrefixHead (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := by
  have he : (Tile.Construction.Passes.Delay.Control.Parity.even ==
      Tile.Construction.Passes.Delay.Control.Parity.even) = true := rfl
  have ho : (Tile.Construction.Passes.Delay.Control.Parity.odd ==
      Tile.Construction.Passes.Delay.Control.Parity.even) = false := rfl
  cases p <;> cases hv : s.val <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase,
          Tile.Construction.Passes.Delay.Control.sourceStateName,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
  all_goals simp only [he,ho,↓reduceIte,Tile.Construction.Passes.Delay.Control.stateName,hv]
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (try simp only [Bool.false_eq_true, ↓reduceIte,
                   ← String.append_assoc, String.reduceAppend]
                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))) | apply PrefixHead.append))))

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · exact delay_lo_stem _ _ _ _

theorem tailFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (Tile.Construction.Passes.Tdm.RouteFamily.tailFork j μ p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
      Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
    Tile.Construction.Passes.Tdm.RouteFamily.keyed,
        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName]
  all_goals simp only [String.intercalate_singleton]
  all_goals apply modeSpell_stem
  all_goals (open Tile.Construction.Passes.Delay.Control in (
                (try simp only [Bool.false_eq_true, ↓reduceIte,
                   ← String.append_assoc, String.reduceAppend]
                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))) | apply PrefixHead.append))))

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : PrefixHead g₁)
    (h₂ : PrefixHead g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : PrefixHead g₁) (h₂ : PrefixHead g₂) (h₃ : PrefixHead g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : PrefixHead g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, PrefixHead (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : PrefixHead incoming) (hedge : ∀ n, PrefixHead (edge n)) (hg : PrefixHead g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α →
    List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                              (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                             ← String.append_assoc, String.reduceAppend]
                                                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | exact bridgeLab_stem _ _ _ _ _ _
                                                                                     | exact shearSpelling_stem _ _
                                                                                     | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                       (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                          ← String.append_assoc, String.reduceAppend]
                                                                                                        repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                            exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                       | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                               ← String.append_assoc, String.reduceAppend]
                                                                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                       | exact bridgeLab_stem _ _ _ _ _ _
                                                                                       | exact shearSpelling_stem _ _
                                                                                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · ((
          repeat (with_reducible first
              | exact MovesStem.nil
              | apply MovesStem.cons
              | apply MovesStem.append
              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                     repeat (with_reducible first
                         | assumption
                         | apply ite_stem
                         | apply withFace_none_stem
                         | apply withFace_some_stem
                         | apply tile2_stem
                         | apply tile3_stem
                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                               with_reducible first
                       | exact lo_stem _ _ _ _
                       | exact sa_stem _ _ _ _
                       | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                       (try simp only [Bool.false_eq_true, ↓reduceIte,
                                          ← String.append_assoc, String.reduceAppend]
                                        repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                            exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                (by decide +kernel))) | apply PrefixHead.append)))))
                       | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                               ← String.append_assoc, String.reduceAppend]
                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                       | exact bridgeLab_stem _ _ _ _ _ _
                       | exact shearSpelling_stem _ _
                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))
    · dsimp only; ((
                      repeat (with_reducible first
                          | assumption
                          | apply ite_stem
                          | apply withFace_none_stem
                          | apply withFace_some_stem
                          | apply tile2_stem
                          | apply tile3_stem
                          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                with_reducible first
                        | exact lo_stem _ _ _ _
                        | exact sa_stem _ _ _ _
                        | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))
                        | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                ← String.append_assoc, String.reduceAppend]
                                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                      (by decide +kernel))) | apply PrefixHead.append)))))
                        | exact bridgeLab_stem _ _ _ _ _ _
                        | exact shearSpelling_stem _ _
                        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                       (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                          ← String.append_assoc, String.reduceAppend]
                                                                                                        repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                            exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                       | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                               ← String.append_assoc, String.reduceAppend]
                                                                                                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                     (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                       | exact bridgeLab_stem _ _ _ _ _ _
                                                                                       | exact shearSpelling_stem _ _
                                                                                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · ((
        with_reducible first
            | exact lo_stem _ _ _ _
            | exact sa_stem _ _ _ _
            | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                            (try simp only [Bool.false_eq_true, ↓reduceIte,
                               ← String.append_assoc, String.reduceAppend]
                             repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                 exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                     (by decide +kernel))) | apply PrefixHead.append)))))
            | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                 (try simp only [Bool.false_eq_true, ↓reduceIte,
                                    ← String.append_assoc, String.reduceAppend]
                                  repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                          (by decide +kernel))) | apply PrefixHead.append)))))
            | exact bridgeLab_stem _ _ _ _ _ _
            | exact shearSpelling_stem _ _
            | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))
  · split <;> ((
                  with_reducible first
                      | exact lo_stem _ _ _ _
                      | exact sa_stem _ _ _ _
                      | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                      (try simp only [Bool.false_eq_true, ↓reduceIte,
                                         ← String.append_assoc, String.reduceAppend]
                                       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                               (by decide +kernel))) | apply PrefixHead.append)))))
                      | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                           (try simp only [Bool.false_eq_true, ↓reduceIte,
                                              ← String.append_assoc, String.reduceAppend]
                                            repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                    (by decide +kernel))) | apply PrefixHead.append)))))
                      | exact bridgeLab_stem _ _ _ _ _ _
                      | exact shearSpelling_stem _ _
                      | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                              (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                                             ← String.append_assoc, String.reduceAppend]
                                                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))
                                                                                     | exact bridgeLab_stem _ _ _ _ _ _
                                                                                     | exact shearSpelling_stem _ _
                                                                                     | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))
        | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                ← String.append_assoc, String.reduceAppend]
                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                      (by decide +kernel))) | apply PrefixHead.append)))))
        | exact bridgeLab_stem _ _ _ _ _ _
        | exact shearSpelling_stem _ _
        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; ((
                       repeat (with_reducible first
                           | assumption
                           | apply ite_stem
                           | apply withFace_none_stem
                           | apply withFace_some_stem
                           | apply tile2_stem
                           | apply tile3_stem
                           | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                                 with_reducible first
                         | exact lo_stem _ _ _ _
                         | exact sa_stem _ _ _ _
                         | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                            ← String.append_assoc, String.reduceAppend]
                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                  (by decide +kernel))) | apply PrefixHead.append)))))
                         | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                 ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                       (by decide +kernel))) | apply PrefixHead.append)))))
                         | exact bridgeLab_stem _ _ _ _ _ _
                         | exact shearSpelling_stem _ _
                         | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositTdmBoundary Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.Construction.Passes.Delay.DepositProbeTailBoundary Tile.Construction.Passes.Delay.DepositCatalogForeign Tile.Construction.Passes.Delay.DepositCatalogSources in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | (apply localLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))
        | (apply transitionLab_stem; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                ← String.append_assoc, String.reduceAppend]
                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                      (by decide +kernel))) | apply PrefixHead.append)))))
        | exact bridgeLab_stem _ _ _ _ _ _
        | exact shearSpelling_stem _ _
        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · change PrefixHead (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling i.1 i.2.1
      i.2.2)
    cases hp : i.2.2 <;> dsimp only [Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling]
    all_goals simp only [hp,parityName]
    all_goals apply modeSpell_stem
    all_goals (open Tile.Construction.Passes.Delay.Control in (
                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                     ← String.append_assoc, String.reduceAppend]
                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                           (by decide +kernel))) | apply PrefixHead.append))))

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact tailFork_stem _ _ _
                                       | with_reducible exact nextLaunch_stem _ _ _
                                       | with_reducible exact shearSpelling_stem _ _
                                       | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                           Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                   Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                   Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                   Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                           Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append))))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact tailFork_stem _ _ _
                                                        | with_reducible exact nextLaunch_stem _ _ _
                                                        | with_reducible exact shearSpelling_stem _ _
                                                        | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                      ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | with_reducible exact resetStart_stem _ _ _
                                             | with_reducible exact tailFork_stem _ _ _
                                             | with_reducible exact nextLaunch_stem _ _ _
                                             | with_reducible exact shearSpelling_stem _ _
                                             | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                         Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                         Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                         Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                         String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                apply modeSpell_stem
                                                (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact tailFork_stem _ _ _
                                       | with_reducible exact nextLaunch_stem _ _ _
                                       | with_reducible exact shearSpelling_stem _ _
                                       | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                           Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                   Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                   Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                   Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                           Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append))))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact tailFork_stem _ _ _
                                                        | with_reducible exact nextLaunch_stem _ _ _
                                                        | with_reducible exact shearSpelling_stem _ _
                                                        | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                      ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact tailFork_stem _ _ _
                                       | with_reducible exact nextLaunch_stem _ _ _
                                       | with_reducible exact shearSpelling_stem _ _
                                       | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                           Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                   Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                   Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                   Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                           Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append))))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact tailFork_stem _ _ _
                                                        | with_reducible exact nextLaunch_stem _ _ _
                                                        | with_reducible exact shearSpelling_stem _ _
                                                        | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                      ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | with_reducible exact resetStart_stem _ _ _
                                             | with_reducible exact tailFork_stem _ _ _
                                             | with_reducible exact nextLaunch_stem _ _ _
                                             | with_reducible exact shearSpelling_stem _ _
                                             | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                         Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                         Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                         Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                         String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                apply modeSpell_stem
                                                (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | with_reducible exact resetStart_stem _ _ _
                                             | with_reducible exact tailFork_stem _ _ _
                                             | with_reducible exact nextLaunch_stem _ _ _
                                             | with_reducible exact shearSpelling_stem _ _
                                             | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                         Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                         Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                         Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                 Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                         Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                         String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                apply modeSpell_stem
                                                (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                    (try simp only [Bool.false_eq_true, ↓reduceIte,
                                           ← String.append_assoc, String.reduceAppend]
                                                     repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   first
                                       | with_reducible exact resetStart_stem _ _ _
                                       | with_reducible exact tailFork_stem _ _ _
                                       | with_reducible exact nextLaunch_stem _ _ _
                                       | with_reducible exact shearSpelling_stem _ _
                                       | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                           Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                   Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                   Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                           Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                   Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                           Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                           Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                   Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                   String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                          apply modeSpell_stem
                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append))))))) | ((
                                                    first
                                                        | with_reducible exact resetStart_stem _ _ _
                                                        | with_reducible exact tailFork_stem _ _ _
                                                        | with_reducible exact nextLaunch_stem _ _ _
                                                        | with_reducible exact shearSpelling_stem _ _
                                                        | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westIn,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
                                                            Tile.Construction.Passes.Tdm.RouteFamily.keyed,
                                                    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
                                                    String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
                                                           apply modeSpell_stem
                                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                               (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                      ← String.append_assoc, String.reduceAppend]
                                                                repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                        exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                            (by decide +kernel))) | apply PrefixHead.append)))))))

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_stem _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

/-- All physical source generators of the installed TDM component have a
literal prefix incomparable with every DELAY boundary query. -/
theorem component_head : FaceHead Tile.Construction.Passes.Tdm.PassFamily.componentFamily := by
  intro i e l h
  apply Head.of_prefix
  have hs := Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily i
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

theorem tdm_foreign (j : Fin 4) : Foreign (tdmComponent j) := by
  apply foreign_framed
  intro i e s h
  change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
        (Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i))) e = some s at h
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,
      Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  refine ⟨a,j,head_separated a (component_head i _ a ha),?_⟩
  simpa only [frozen_eq_frame] using he

end Tile.Construction.Passes.Delay.DepositTdmBoundary



end

-- source: Tile.Construction.Family.InstalledTdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.InstalledTdn

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Side)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

noncomputable section

/-- A tagged frame-zero source tile installs in every frame once its frame image is not one of
the six deleted terminal-fork keys. The callers supply that exclusion per component
(`Tile.Construction.Family.ApexSeamF0GuideFree`). -/
theorem frame_of_plain_tagged_mem (s : Side) (t : PhysicalTile 3 String)
    (ht : GlueLift.liftTile (FrameAction.tag0 String) t ∈
      Tile.Construction.Family.F0.taggedFamily.stock)
    (hnd : ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (Tile.Construction.Native.KeyParams.frameTile s t)) :
    Tile.Construction.Native.KeyParams.frameTile s t ∈ NativeStock := by
  have hb : Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Family.F0.baseFamily s).stock :=
    (Tile.Construction.Family.F0.mem_stock_baseFamily_iff s _).mpr ⟨_, ht, rfl⟩
  have hf : Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.f s)).stock := by
    change Tile.Construction.Native.KeyParams.frameTile s t ∈
      (Tile.Construction.Family.F0.family s).stock
    exact Tile.Construction.Family.F0.base_stock_subset s hb
  have hm : Tile.Construction.Native.KeyParams.frameTile s t ∈
      Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f s,
        hf⟩
  exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _ hm hnd

end

end Tile.Construction.Family.InstalledTdn



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.ProbeTailFSourceTransport
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFSourceTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (Sep HeadIn not_headIn_of_sep)

open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- Adding any suffix preserves the same separating prefix. -/
theorem SepStem.append {H : List String} {s : String} (h : SepStem H s) (t : String) :
    SepStem H (s ++ t) := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact ⟨pre, rest ++ t, hp, String.append_assoc ..⟩

/-- A separated prefix excludes the whole query class. -/
theorem SepStem.not_headIn {H : List String} {s : String} (h : SepStem H s) :
    ¬ HeadIn H s := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

end Tile.Construction.Family.ProbeTailFSourceTransport



end

-- source: Tile.Construction.Family.ProbeTailFSourceExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFSourceExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.Family.ProbeTailFSourceTransport (SepStem)

open Tile.Construction.Family.ProbeTailOwnStrings (Unframed lastChar)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.F0TaggedCore (FGlue render)

/-- Unframed nonclosed source strings never equal a framed closed source
string, even if either normalized frame is zero. -/
theorem unframed_nonclosed_ne (s l : String) (hs : Unframed s)
    (hn : ¬ Closed s) (hl : Closed l) (j k : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s ≠ Tile.Construction.Frames.Frozen.label k l := by
  by_cases hj : j = 0
  · subst j
    rw [Tile.Construction.Frames.Frozen.label_zero]
    by_cases hk : k = 0
    · subst k
      rw [Tile.Construction.Frames.Frozen.label_zero]
      intro he
      exact hn (by simpa only [he] using hl)
    · exact hs k hk l
  · exact Ne.symm (Tile.Construction.Family.ProbeTailOwnStrings.label_ne_of_closed hj hl hn)

/-- The mixed source invariant excludes arbitrary framed closed head queries. -/
theorem SourceOK.framed_ne {H : List String} {s : String} (hs : SourceOK H s)
    (j k : Fin 4) (l : String) (hl : Closed l) (hc : HeadIn H l) :
    Tile.Construction.Frames.Frozen.label j s ≠ Tile.Construction.Frames.Frozen.label k l := by
  rcases hs with hs | ⟨hu, hn⟩
  · have hn := (hs.append (Tile.Construction.Frames.Frozen.suffix j)).not_headIn
    have hm : HeadIn H (Tile.Construction.Frames.Frozen.label k l) :=
      Tile.Construction.Family.ProbeTailOwnStrings.HeadIn.append hc
          (Tile.Construction.Frames.Frozen.suffix k)
    intro he
    apply hn
    change HeadIn H (Tile.Construction.Frames.Frozen.label j s)
    rw [he]
    exact hm
  · exact unframed_nonclosed_ne s l hu hn hl j k

end Tile.Construction.Family.ProbeTailFSourceExclusion



end

-- source: Tile.Construction.Family.ProbeTailFSourceLeaves
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFSourceLeaves

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Family.ProbeTailFSourceExclusion

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- Mode-ending source labels are unframed and nonclosed, independently of
all text before the mode character. -/
theorem mode_sourceOK (H : List String) (s : String)
    (hm : lastChar s = some 'D' ∨ lastChar s = some 'T') : SourceOK H s := by
  right
  constructor
  · intro j hj l he
    have hh := congrArg lastChar he
    rw [lastChar_label hj] at hh
    rcases hm with hm | hm <;> rw [hm] at hh <;>
      fin_cases j <;> simp [digit] at hh hj
  · intro hc
    change lastChar s = some ']' at hc
    rcases hm with hm | hm <;> rw [hm] at hc <;> cases hc

end Tile.Construction.Family.ProbeTailFSourceLeaves



end

-- source: Tile.Construction.Family.ProbeTailFCombinedTransport
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFCombinedTransport

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.FrameZero.ProbeTailOwnClass (HProbe HP5)

open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads ChainCls)

open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)

/-- Every PROBE label is covered by the combined query grammar. -/
theorem probe_head (l : Tile.Construction.Prefix.ProbeReader.Label) :
    HeadIn heads (Tile.Construction.Prefix.ProbeReader.labelSpell l) :=
  Tile.Construction.Family.ProbeTailOwnStrings.headIn_mono
      (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l)
    (fun p hp => List.mem_append_left _ hp)

end Tile.Construction.Family.ProbeTailFCombinedTransport



end

-- source: Tile.Construction.Family.FProbeStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.OwnedCore

theorem Pre.intro {p ℓ : String} (hs : Sep p H) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

theorem Stem.lit {ℓ : String} (h : Pre ℓ) : Stem ℓ := by
  obtain ⟨p, hs, t, ht⟩ := h
  refine ⟨p, String.ofList t, hs, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem Stem.ok {ℓ : String} (h : Stem ℓ) : OK ℓ := Or.inl h

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FProbeHeadsL
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.OwnedCore

theorem H_toList : H.map String.toList = HL := by decide +kernel

/-- Separation of a stem from the heads, read on character lists. -/
theorem sep_of_list {p : String} {a : List Char} (hp : p.toList = a) (hs : SepL a HL) :
    Sep p H := by
  intro h hh
  have hm : h.toList ∈ HL := by
    rw [← H_toList]
    exact List.mem_map_of_mem hh
  rw [hp]
  exact hs _ hm

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FProbeDly
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

namespace FDly

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

/-- A spelling ending in the DELAY mode letter is `OK`. -/
theorem mode_ok (x : String) (μ : Mode) :
    OK (x ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  apply Tile.Construction.Family.ProbeTailFSourceLeaves.mode_sourceOK H
  cases μ
  · exact Or.inl (by
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)
  · exact Or.inr (by
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)

end FDly

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FProbeTdm
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FProbe

namespace FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- A TDM mode-suffixed spelling is `OK`. -/
theorem mode_ok (μ : Mode) (a : String) : OK (modeSpell μ a) := by
  apply Tile.Construction.Family.ProbeTailFSourceLeaves.mode_sourceOK H
  cases μ
  · exact Or.inl (by
      unfold modeSpell
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)
  · exact Or.inr (by
      unfold modeSpell
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)

theorem localLab_ok (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String) : OK (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  mode_ok _ _

theorem transitionLab_ok (j : Pass) (μ : Mode) (p : Parity) (b : Bool) (family : String)
    (fields : List String) : OK (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family
        fields) :=
  mode_ok _ _

theorem lo_ok (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    OK (Tile.Construction.Passes.Tdm.North.lo j μ p k) := mode_ok _ _

theorem sa_ok (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    OK (Tile.Construction.Passes.Tdm.North.sa j μ p b) := mode_ok _ _

theorem bridgeLab_ok (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : OK (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n o) :=
        mode_ok _ _

theorem shearSpelling_ok (c : String) (k : Nat) :
    OK (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  apply Stem.ok
  repeat (first
    | exact Stem.lit (by (open Tile.Construction.Family.OwnedCore in (
                             exact Tile.Construction.Family.FProbe.Pre.intro
                                 (Tile.Construction.Family.FProbe.sep_of_list rfl (by decide +kernel))
                                 (List.prefix_refl _))))
    | apply Stem.append)

theorem routeLabel_ok (j : Pass) (μ : Mode) (family : String) (fields : List String) :
    OK (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j μ family fields) := mode_ok _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailEdge_ok (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    OK (tailEdge j μ p i) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailFork_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (tailFork j μ p) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerStart_ok (j : Pass) (μ : Mode) (p : Parity) (f : Bool) :
    OK (lowerStart j μ p f) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerEdge_ok (j : Pass) (μ : Mode) (p : Parity) (f : Bool) (i : Nat) :
    OK (lowerEdge j μ p f i) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westIn_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (westIn j μ p) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westEdge_ok (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    OK (westEdge j μ p i) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westArrive_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (westArrive j μ p) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem upperStart_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (upperStart j μ p) := routeLabel_ok _ _ _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem headEdge_ok (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    OK (headEdge j μ p i) := routeLabel_ok _ _ _ _

theorem resetStart_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := mode_ok _ _

theorem resetStartFork_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j μ p) := mode_ok _ _

/-- The next TDM pass launch is mode-suffixed; the final DELAY launch ends with the DELAY mode
letter. -/
theorem nextLaunch_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_ok _ _ _ _
  · exact FDly.mode_ok _ _

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : OK g₁) (h₂ : OK g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : OK g₁) (h₂ : OK g₂) (h₃ : OK g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : OK g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_ok _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, OK (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : OK incoming) (hedge : ∀ n, OK (edge n)) (hg : OK g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α →
    List Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_ok _ _ _ _
                                                                                     | exact sa_ok _ _ _ _
                                                                                     | exact localLab_ok _ _ _ _ _
                                                                                     | exact transitionLab_ok _ _ _ _ _ _
                                                                                     | exact bridgeLab_ok _ _ _ _ _ _
                                                                                     | exact shearSpelling_ok _ _
                                                                                     | exact mode_ok _ _)))))))))

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_ok _ _ _ _
                                                                                       | exact sa_ok _ _ _ _
                                                                                       | exact localLab_ok _ _ _ _ _
                                                                                       | exact transitionLab_ok _ _ _ _ _ _
                                                                                       | exact bridgeLab_ok _ _ _ _ _ _
                                                                                       | exact shearSpelling_ok _ _
                                                                                       | exact mode_ok _ _)))))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · ((
          repeat (with_reducible first
              | exact MovesStem.nil
              | apply MovesStem.cons
              | apply MovesStem.append
              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                     repeat (with_reducible first
                         | assumption
                         | apply ite_stem
                         | apply withFace_none_stem
                         | apply withFace_some_stem
                         | apply tile2_stem
                         | apply tile3_stem
                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                               with_reducible first
                       | exact lo_ok _ _ _ _
                       | exact sa_ok _ _ _ _
                       | exact localLab_ok _ _ _ _ _
                       | exact transitionLab_ok _ _ _ _ _ _
                       | exact bridgeLab_ok _ _ _ _ _ _
                       | exact shearSpelling_ok _ _
                       | exact mode_ok _ _)))))))))
    · dsimp only; ((
                      repeat (with_reducible first
                          | assumption
                          | apply ite_stem
                          | apply withFace_none_stem
                          | apply withFace_some_stem
                          | apply tile2_stem
                          | apply tile3_stem
                          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                with_reducible first
                        | exact lo_ok _ _ _ _
                        | exact sa_ok _ _ _ _
                        | exact localLab_ok _ _ _ _ _
                        | exact transitionLab_ok _ _ _ _ _ _
                        | exact bridgeLab_ok _ _ _ _ _ _
                        | exact shearSpelling_ok _ _
                        | exact mode_ok _ _)))))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_ok _ _ _ _
                                                                                       | exact sa_ok _ _ _ _
                                                                                       | exact localLab_ok _ _ _ _ _
                                                                                       | exact transitionLab_ok _ _ _ _ _ _
                                                                                       | exact bridgeLab_ok _ _ _ _ _ _
                                                                                       | exact shearSpelling_ok _ _
                                                                                       | exact mode_ok _ _)))))))))

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · ((
        with_reducible first
            | exact lo_ok _ _ _ _
            | exact sa_ok _ _ _ _
            | exact localLab_ok _ _ _ _ _
            | exact transitionLab_ok _ _ _ _ _ _
            | exact bridgeLab_ok _ _ _ _ _ _
            | exact shearSpelling_ok _ _
            | exact mode_ok _ _))
  · split <;> ((
                  with_reducible first
                      | exact lo_ok _ _ _ _
                      | exact sa_ok _ _ _ _
                      | exact localLab_ok _ _ _ _ _
                      | exact transitionLab_ok _ _ _ _ _ _
                      | exact bridgeLab_ok _ _ _ _ _ _
                      | exact shearSpelling_ok _ _
                      | exact mode_ok _ _))

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                        repeat (with_reducible first
                                                                            | exact MovesStem.nil
                                                                            | apply MovesStem.cons
                                                                            | apply MovesStem.append
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_ok _ _ _ _
                                                                                     | exact sa_ok _ _ _ _
                                                                                     | exact localLab_ok _ _ _ _ _
                                                                                     | exact transitionLab_ok _ _ _ _ _ _
                                                                                     | exact bridgeLab_ok _ _ _ _ _ _
                                                                                     | exact shearSpelling_ok _ _
                                                                                     | exact mode_ok _ _)))))))))

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_ok _ _ _ _
        | exact sa_ok _ _ _ _
        | exact localLab_ok _ _ _ _ _
        | exact transitionLab_ok _ _ _ _ _ _
        | exact bridgeLab_ok _ _ _ _ _ _
        | exact shearSpelling_ok _ _
        | exact mode_ok _ _)))))

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_ok _ _ _ _ _ _) (bridgeLab_ok _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_ok _ _ _ _ _ _) (bridgeLab_ok _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; ((
                       repeat (with_reducible first
                           | assumption
                           | apply ite_stem
                           | apply withFace_none_stem
                           | apply withFace_some_stem
                           | apply tile2_stem
                           | apply tile3_stem
                           | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                 with_reducible first
                         | exact lo_ok _ _ _ _
                         | exact sa_ok _ _ _ _
                         | exact localLab_ok _ _ _ _ _
                         | exact transitionLab_ok _ _ _ _ _ _
                         | exact bridgeLab_ok _ _ _ _ _ _
                         | exact shearSpelling_ok _ _
                         | exact mode_ok _ _)))))))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  ((
      repeat (with_reducible first
          | assumption
          | apply ite_stem
          | apply withFace_none_stem
          | apply withFace_some_stem
          | apply tile2_stem
          | apply tile3_stem
          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FProbe Tile.Construction.Family.FProbe.FTdm Tile.Construction.Family.FProbe.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_ok _ _ _ _
        | exact sa_ok _ _ _ _
        | exact localLab_ok _ _ _ _ _
        | exact transitionLab_ok _ _ _ _ _ _
        | exact bridgeLab_ok _ _ _ _ _ _
        | exact shearSpelling_ok _ _
        | exact mode_ok _ _)))))

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => mode_ok _ _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact mode_ok _ _
  · exact lo_ok _ _ _ _
  · exact resetStartFork_ok _ _ _

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_ok _ _ _
                                       | exact nextLaunch_ok _ _ _
                                       | exact shearSpelling_ok _ _
                                       | exact tailEdge_ok _ _ _ _
                                       | exact tailFork_ok _ _ _
                                       | exact lowerStart_ok _ _ _ _
                                       | exact lowerEdge_ok _ _ _ _ _
                                       | exact westIn_ok _ _ _
                                       | exact westEdge_ok _ _ _ _
                                       | exact westArrive_ok _ _ _
                                       | exact upperStart_ok _ _ _
                                       | exact headEdge_ok _ _ _ _)) | ((
                                                  with_reducible first
                                                      | exact resetStart_ok _ _ _
                                                      | exact nextLaunch_ok _ _ _
                                                      | exact shearSpelling_ok _ _
                                                      | exact tailEdge_ok _ _ _ _
                                                      | exact tailFork_ok _ _ _
                                                      | exact lowerStart_ok _ _ _ _
                                                      | exact lowerEdge_ok _ _ _ _ _
                                                      | exact westIn_ok _ _ _
                                                      | exact westEdge_ok _ _ _ _
                                                      | exact westArrive_ok _ _ _
                                                      | exact upperStart_ok _ _ _
                                                      | exact headEdge_ok _ _ _ _))
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_ok _ _ _
                                             | exact nextLaunch_ok _ _ _
                                             | exact shearSpelling_ok _ _
                                             | exact tailEdge_ok _ _ _ _
                                             | exact tailFork_ok _ _ _
                                             | exact lowerStart_ok _ _ _ _
                                             | exact lowerEdge_ok _ _ _ _ _
                                             | exact westIn_ok _ _ _
                                             | exact westEdge_ok _ _ _ _
                                             | exact westArrive_ok _ _ _
                                             | exact upperStart_ok _ _ _
                                             | exact headEdge_ok _ _ _ _))
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_ok _ _ _
                                       | exact nextLaunch_ok _ _ _
                                       | exact shearSpelling_ok _ _
                                       | exact tailEdge_ok _ _ _ _
                                       | exact tailFork_ok _ _ _
                                       | exact lowerStart_ok _ _ _ _
                                       | exact lowerEdge_ok _ _ _ _ _
                                       | exact westIn_ok _ _ _
                                       | exact westEdge_ok _ _ _ _
                                       | exact westArrive_ok _ _ _
                                       | exact upperStart_ok _ _ _
                                       | exact headEdge_ok _ _ _ _)) | ((
                                                  with_reducible first
                                                      | exact resetStart_ok _ _ _
                                                      | exact nextLaunch_ok _ _ _
                                                      | exact shearSpelling_ok _ _
                                                      | exact tailEdge_ok _ _ _ _
                                                      | exact tailFork_ok _ _ _
                                                      | exact lowerStart_ok _ _ _ _
                                                      | exact lowerEdge_ok _ _ _ _ _
                                                      | exact westIn_ok _ _ _
                                                      | exact westEdge_ok _ _ _ _
                                                      | exact westArrive_ok _ _ _
                                                      | exact upperStart_ok _ _ _
                                                      | exact headEdge_ok _ _ _ _))
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_ok _ _ _
                                       | exact nextLaunch_ok _ _ _
                                       | exact shearSpelling_ok _ _
                                       | exact tailEdge_ok _ _ _ _
                                       | exact tailFork_ok _ _ _
                                       | exact lowerStart_ok _ _ _ _
                                       | exact lowerEdge_ok _ _ _ _ _
                                       | exact westIn_ok _ _ _
                                       | exact westEdge_ok _ _ _ _
                                       | exact westArrive_ok _ _ _
                                       | exact upperStart_ok _ _ _
                                       | exact headEdge_ok _ _ _ _)) | ((
                                                  with_reducible first
                                                      | exact resetStart_ok _ _ _
                                                      | exact nextLaunch_ok _ _ _
                                                      | exact shearSpelling_ok _ _
                                                      | exact tailEdge_ok _ _ _ _
                                                      | exact tailFork_ok _ _ _
                                                      | exact lowerStart_ok _ _ _ _
                                                      | exact lowerEdge_ok _ _ _ _ _
                                                      | exact westIn_ok _ _ _
                                                      | exact westEdge_ok _ _ _ _
                                                      | exact westArrive_ok _ _ _
                                                      | exact upperStart_ok _ _ _
                                                      | exact headEdge_ok _ _ _ _))
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_ok _ _ _
                                             | exact nextLaunch_ok _ _ _
                                             | exact shearSpelling_ok _ _
                                             | exact tailEdge_ok _ _ _ _
                                             | exact tailFork_ok _ _ _
                                             | exact lowerStart_ok _ _ _ _
                                             | exact lowerEdge_ok _ _ _ _ _
                                             | exact westIn_ok _ _ _
                                             | exact westEdge_ok _ _ _ _
                                             | exact westArrive_ok _ _ _
                                             | exact upperStart_ok _ _ _
                                             | exact headEdge_ok _ _ _ _))
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_ok _ _ _
                                             | exact nextLaunch_ok _ _ _
                                             | exact shearSpelling_ok _ _
                                             | exact tailEdge_ok _ _ _ _
                                             | exact tailFork_ok _ _ _
                                             | exact lowerStart_ok _ _ _ _
                                             | exact lowerEdge_ok _ _ _ _ _
                                             | exact westIn_ok _ _ _
                                             | exact westEdge_ok _ _ _ _
                                             | exact westArrive_ok _ _ _
                                             | exact upperStart_ok _ _ _
                                             | exact headEdge_ok _ _ _ _))
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_ok _ _ _
                                       | exact nextLaunch_ok _ _ _
                                       | exact shearSpelling_ok _ _
                                       | exact tailEdge_ok _ _ _ _
                                       | exact tailFork_ok _ _ _
                                       | exact lowerStart_ok _ _ _ _
                                       | exact lowerEdge_ok _ _ _ _ _
                                       | exact westIn_ok _ _ _
                                       | exact westEdge_ok _ _ _ _
                                       | exact westArrive_ok _ _ _
                                       | exact upperStart_ok _ _ _
                                       | exact headEdge_ok _ _ _ _)) | ((
                                                  with_reducible first
                                                      | exact resetStart_ok _ _ _
                                                      | exact nextLaunch_ok _ _ _
                                                      | exact shearSpelling_ok _ _
                                                      | exact tailEdge_ok _ _ _ _
                                                      | exact tailFork_ok _ _ _
                                                      | exact lowerStart_ok _ _ _ _
                                                      | exact lowerEdge_ok _ _ _ _ _
                                                      | exact westIn_ok _ _ _
                                                      | exact westEdge_ok _ _ _ _
                                                      | exact westArrive_ok _ _ _
                                                      | exact upperStart_ok _ _ _
                                                      | exact headEdge_ok _ _ _ _))

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_ok _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

end TdmHard

open TdmHard in
theorem tdm_source_exclusion_aux :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => OK ℓ) := by
  intro i e l h
  have hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

end FTdm

/-- **TDM source exclusion.** Every face label of every tile of the TDM component meets the
combined PROBE/reset/CHAIN source grammar `SourceOK heads`. -/
theorem tdm_source_exclusion :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ s => Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK
          Tile.Construction.Family.ProbeTailFCombinedTransport.heads s) :=
  FTdm.tdm_source_exclusion_aux

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Intake.DeliveryPrefixStock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixStock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId)

open Tile.Construction.Intake.DeliveryLinks (Move)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

theorem native_mem_star_of_queryfree (F : Tile.Construction.Family.Family String)
    (t : PhysicalTile 3 String)
    (hnative : t ∈ Tile.Construction.Platform.TileNumbering.platform.tileSet) (ht : t ∈ F.stock)
    (hq : ∀ (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) (j : Fin 4)
        (e : Direction 3),
      F.fibre e (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q
          j)) = ∅) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star t hnative
  intro he
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx t
      he
  have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hq (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

open Tile.Construction.Passes.Delay.Control (Mode Parity DKey keyOf)

open Tile.Construction.Passes.Delay.Core (Label)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun Engine delayTile columnOrigin)

theorem tdm_role_mem (pass : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool)
    (r : Tile.Construction.Passes.Tdm.RouteShear.ShearedRole) :
    Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile pass mode p r ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock := by
  apply Tile.Construction.Passes.Tdm.PassFamily.route_mem_component
  exact Tile.Construction.Family.Family.mem_stock.mpr ⟨((pass,mode,p),r),rfl⟩

theorem race_guide_is_probe (p : Bool) :
    Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p =
      Tile.Construction.Prefix.ProbeReader.labelSpell (.guide p (.done true) .fork) := by
  cases p <;> decide

/-- The existing source grammar excludes the exact deleted RACE guide,
including different physical frames. -/
theorem tdm_component_guide_free {t : PhysicalTile 3 String}
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) :
    ∀ e l, t e = some l → Tile.Construction.Family.ApexSeamF0GuideFree.GuideFree l := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  intro e l hl s j p
  have hs := Tile.Construction.Family.FProbe.tdm_source_exclusion i e l hl
  have hc : Tile.Construction.Prefix.EvenSourceLabels.Closed
      (Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p) :=
    Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel_last p
  have hh : Tile.Construction.Family.OwnedCore.HeadIn
      Tile.Construction.Family.ProbeTailFCombinedTransport.heads
      (Tile.Construction.Family.ApexSeamF0GuideFree.guideLabel p) := by
    rw [race_guide_is_probe]
    exact Tile.Construction.Family.ProbeTailFCombinedTransport.probe_head
        (.guide p (.done true) .fork)
  exact hs.framed_ne s j _ hc hh

/-- Both inventory repairs preserve the actual framed TDM component. -/
theorem tdm_mem_star (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) :
    Tile.Construction.Passes.Out.OutgoingSource.plainTile turn t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  apply native_mem_star_of_queryfree (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent
      turn)
  · apply Tile.Construction.Family.InstalledTdn.frame_of_plain_tagged_mem
    · rw [Tile.Construction.Family.F0.tagged_stock]
      apply Finset.mem_union_left
      apply (Tile.Construction.Family.F0Four.mem_stock_iff _).mpr
      exact Or.inr (Or.inr (Or.inr
        ((Tile.Construction.Family.F0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t,ht,rfl⟩)))
    · exact Tile.Construction.Family.ApexSeamF0GuideFree.frameTile_not_delete6 turn t
        (tdm_component_guide_free ht)
  · obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdmComponent turn) i
  · exact (Tile.Construction.Passes.Delay.DepositTdmBoundary.tdm_foreign turn).1

open Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.RouteJ
    Tile.Construction.Passes.Lift.Lift1J in
theorem tdm_roleTileU_spell (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    relabel (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mode p) (roleTileU r) =
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile j mode p r := by
  cases r with
  | tail i => rw [roleTileU, tailTileL, serialTile_relabel]; rfl
  | tailFork =>
    funext e; simp only [roleTileU, relabel, tailForkTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile]; split_ifs <;> rfl
  | lowerFirst i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | lowerMiddle i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | west i =>
    funext e; simp only [roleTileU, relabel, westTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.westTile]; split_ifs <;> rfl
  | middleFork =>
    funext e; simp only [roleTileU, relabel, middleForkTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile]; split_ifs <;> rfl
  | head i => rw [roleTileU, headTileL, serialTile_relabel]; rfl

open Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Tdn.RouteJ
    Tile.Construction.Passes.Lift.Lift1J in
/-- The local route roles use the actual TDM spelling, including the final launch. -/
theorem tdm_roleTileL_spell (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool)
    (r : Tile.Construction.Passes.Tdm.RouteShear.ShearedRole) :
    relabel (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mode p) (roleTileL r) =
        Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile j mode p r := by
  cases r with
  | base r =>
    have hb := tdm_roleTileU_spell j mode p
    cases r with
    | lowerFirst i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
          Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.lowerFirst i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | lowerMiddle i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
          Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.lowerMiddle i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | head i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
          Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.head i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | tail i => exact hb (.tail i)
    | tailFork => exact hb .tailFork
    | west i => exact hb (.west i)
    | middleFork => exact hb .middleFork
  | bridge c k =>
    funext e
    cases c <;>
    simp only [roleTileL, bridgeRoleL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
      Tile.Construction.Passes.Tdm.RouteShear.bridgeTile,
          Tile.Construction.Family.F0Tdm.shearBridgeTile,
      Tile.Construction.Passes.Tdm.North.tile2] <;>
    split_ifs <;> simp only [relabel, tile2R, Tile.Construction.Passes.Tdm.North.tile2,
      Tile.Construction.Family.F0Tdm.shearBridgeTile] <;> split_ifs <;> rfl

theorem tdmRoute_stock_proof (w : WordVersion) (pass : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool) (turn : Fin 4) (hw : 0 < w.bits.length) :
    ∀ m ∈ (SourcePiece.tdmRoute w pass mode p).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  have hs : a.2 ∈ (Tile.Construction.Passes.Tdn.RouteJ.routeBody
      (GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell pass mode p))
      w.bits.length).map Prod.snd := List.mem_map_of_mem ha
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeBody_roles _ _ hw] at hs
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  dsimp only
  rw [← he]
  apply tdm_mem_star
  rw [show GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell pass mode p)
      (Tile.Construction.Passes.Tdn.RouteJ.roleTileL r) =
      Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile pass mode p r from
      tdm_roleTileL_spell pass mode p r]
  exact tdm_role_mem pass mode p r

end

end Tile.Construction.Intake.DeliveryPrefixStock



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.DeliveryPrefixStock in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId) in
open Tile.Construction.Intake.DeliveryLinks (Move) in
open Tile.Construction.Passes.Delay.Control (Mode Parity DKey keyOf) in
open Tile.Construction.Passes.Delay.Core (Label) in
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun Engine delayTile columnOrigin) in
theorem solution :
    ∀ (w : WordVersion) (pass : Tile.Construction.Passes.Tdm.Core.Pass)
    (mode p : Bool) (turn : Fin 4) (hw : 0 < w.bits.length),
    ∀ m ∈ (SourcePiece.tdmRoute w pass mode p).moves turn,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  @Tile.Construction.Intake.DeliveryPrefixStock.tdmRoute_stock_proof
end
