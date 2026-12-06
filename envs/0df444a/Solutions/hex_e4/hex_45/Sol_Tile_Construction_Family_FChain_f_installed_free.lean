-- Prove2me | solution 1 for Tile.Construction.Family.FChain.f_installed_free
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:30:10.848935+00:00
-- url     : https://prove2.me/submissions/585f5a8e-9e0a-48e6-b984-f3df17261ffd

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Definitions.hex_27.hex_b4.Def_Tile_Construction_Family_FProbeTdm_grp
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
import Theorems.hex_5d.hex_3b.Thm_Tile_Construction_Family_FChain_FLft_lft_stem
import Theorems.hex_b9.hex_38.Thm_Tile_Construction_Family_FChain_FTrv_trv_stem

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

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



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

end Tile.Construction.Passes.Tdm.PassFamily



end

-- source: Tile.Construction.Family.F0Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdn

open Tile.ATAM Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Station

open Tile.Construction.Passes.Tdn.GuideFork

open Tile.Construction.Passes.Tdn.Route

/-- Physical deduplication is precisely the union of the four source components. -/
theorem component_stock : componentFamily.stock =
    ((shearedStationFamily.stock ∪ guideFamily.stock) ∪ forkFamily.stock) ∪
      shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Family.F0Tdn



end

-- source: Tile.Construction.Family.SeedTdn12Runtime
section

set_option autoImplicit false

namespace Tile.Construction.Family.SeedTdn12Runtime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

/-- Every role of E is supplied by its original TDN constructor. This native
inclusion does not assert that the half-turned role has an installed owner. -/
theorem sourceTile_mem_component (r : SourceRole) :
    sourceTile r ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  simp only [Finset.mem_union]
  cases r with
  | station b i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    exact Tile.Construction.Family.Family.mem_stock.mpr
        ⟨⟨((11, false), b), ⟨i.val, by simpa only [stationCount] using i.isLt⟩⟩, rfl⟩
  | stationBridge b c i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_right
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨(((11, false), b), c, i), rfl⟩
  | guide i =>
    exact Or.inl (Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr
        ⟨((11, false), i), rfl⟩)))
  | fork =>
    exact Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨(11, false), rfl⟩))
  | route r =>
    exact Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨((11, false), r), rfl⟩)

end Tile.Construction.Family.SeedTdn12Runtime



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

/-- The runtime image is the rendered standard frame image of the frame-0 tagging. -/
theorem seedRuntimeImage_eq_frame (j : Fin 4) (t : PhysicalTile 3 String) :
    seedRuntimeImage j t = Tile.ATAM.GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile j
        (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) t)) := by
  rw [FrameAction.standard_rotateTile_tag0]
  funext d
  simp only [seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply, Option.map_map]
  rfl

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

/-- Every source role's runtime image is a standard frame-`j` generator. -/
theorem seedRuntimeImage_mem_base (j : Fin 4) (r :
    Tile.Construction.Family.SeedTdn12Runtime.SourceRole) :
    seedRuntimeImage j (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) ∈
        (baseFamily j).stock := by
  rw [mem_stock_baseFamily_iff, seedRuntimeImage_eq_frame]
  refine ⟨_, ?_, rfl⟩
  rw [tagged_stock]
  apply Finset.mem_union_right
  exact (mem_plainTagged_iff _ _).mpr
    ⟨_, Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r, rfl⟩

/-- Membership: a standard frame generator, or (on odd frames) a source role's standard
image, which is itself a frame generator. -/
theorem mem_stock_family_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (family j).stock ↔
      (∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t) ∨
      ((j = 1 ∨ j = 3) ∧ ∃ r : Tile.Construction.Family.SeedTdn12Runtime.SourceRole,
        seedRuntimeImage j (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) = t) := by
  rw [← mem_stock_baseFamily_iff]
  constructor
  · exact Or.inl
  · rintro (h | ⟨-, r, rfl⟩)
    · exact h
    · exact seedRuntimeImage_mem_base j r

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Labels.LabelOwnershipR1F
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1F

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.F0TaggedCore

theorem plain_face {F : Tile.Construction.Family.Family String} (i : F.Index)
    (d : Direction 3) (g : FGlue)
    (h : (Tile.Construction.Family.F0TaggedCore.plainTagged F).gen i d = some g) :
    ∃ s : String, F.gen i d = some s ∧ g = Tile.Construction.Family.FrameAction.tag0 String s := by
  change (F.gen i d).map (Tile.Construction.Family.FrameAction.tag0 String) = some g at h
  cases hs : F.gen i d with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s, rfl, ?_⟩
    simpa [hs] using h.symm

/-- A plain-tagged component face records its original String generator. -/
theorem plain_source_sound (F : Tile.Construction.Family.Family String) :
    (Tile.Construction.Family.F0TaggedCore.plainTagged F).FaceLabelsIn
      (fun d g => ∃ i : F.Index, ∃ s : String,
        F.gen i d = some s ∧ g = Tile.Construction.Family.FrameAction.tag0 String s) := by
  intro i d g h
  exact ⟨i, plain_face i d g h⟩

/-- DELAY retains the source's one nonzero tag in the common frame alphabet. -/
theorem delay_source_sound :
    Tile.Construction.Family.F0DelayTagged.dlyTagged.FaceLabelsIn
      (fun d g => ∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
        ∃ a : Tile.Construction.Passes.Delay.Core.Label,
          Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
            g = Tile.Construction.Family.F0DelayTagged.taggedSpell a) := by
  intro i d g h
  change (Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d).map
    Tile.Construction.Family.F0DelayTagged.taggedSpell = some g at h
  cases ha : Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d with
  | none => simp [ha] at h
  | some a => exact ⟨i, a, ha, by simpa [ha] using h.symm⟩

/-- Source unions inherit the disjunction of their component grammars. -/
theorem union_source_sound (F G : Tile.Construction.Family.Family FGlue)
    (P Q : Direction 3 → FGlue → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun d g => P d g ∨ Q d g) := by
  intro i d g h
  cases i with
  | inl i => exact Or.inl (hF i d g h)
  | inr i => exact Or.inr (hG i d g h)

/-- The four-component structural source follows its nested union shape. -/
theorem four_source_sound :
    Tile.Construction.Family.F0Four.family.FaceLabelsIn
      (fun d g =>
        (((∃ i : Tile.Construction.Travel.TrvFamily.trvFamily.Index,
            ∃ s : String, Tile.Construction.Travel.TrvFamily.trvFamily.gen i d = some s ∧
              g = Tile.Construction.Family.FrameAction.tag0 String s) ∨
          (∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
            ∃ a : Tile.Construction.Passes.Delay.Core.Label,
              Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
                g = Tile.Construction.Family.F0DelayTagged.taggedSpell a)) ∨
          (∃ i : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.Index,
            ∃ s : String, Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i d = some s ∧
              g = Tile.Construction.Family.FrameAction.tag0 String s)) ∨
        (∃ i : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.Index,
          ∃ s : String, Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i d = some s ∧
            g = Tile.Construction.Family.FrameAction.tag0 String s)) := by
  exact union_source_sound _ _ _ _
    (union_source_sound _ _ _ _
      (union_source_sound _ _ _ _
        (plain_source_sound Tile.Construction.Travel.TrvFamily.trvFamily)
        delay_source_sound)
      (plain_source_sound Tile.Construction.Passes.Lift.CopyFamily.lftFamily))
    (plain_source_sound Tile.Construction.Passes.Tdm.PassFamily.componentFamily)

/-- The five-way source relation covers every tagged F0 generator face. -/
theorem tagged_sound : Tile.Construction.Family.F0.taggedFamily.FaceLabelsIn sourceAllows := by
  exact union_source_sound _ _ _ _ four_source_sound
    (plain_source_sound Tile.Construction.Family.F0Tdn.componentFamily)

/-- Every face of the installed family has a component source generator at
the inverse-rotated direction and the exact rendered output label. -/
theorem base_sound (j : Fin 4) :
    (Tile.Construction.Family.F0.baseFamily j).FaceLabelsIn (baseAllows j) := by
  intro i e l h
  change ((Tile.Construction.Family.F0.taggedFamily.gen i
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
      ((Tile.Construction.Family.FrameAction.standard String).rotLabel j)).map render = some l at h
  obtain ⟨g', hg', hr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, hg, hrot⟩ := Option.map_eq_some_iff.mp hg'
  subst g'
  exact ⟨g, tagged_sound i _ g hg, hr⟩

/-- Every installed F-family face retains its exact old-component or odd
runtime source-role owner. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.f j)).FaceLabelsIn (allows j) := by
  intro i e l h
  have hs : (Tile.Construction.Labels.Inventory.r5Inventory.family (.f j)).gen i ∈
      (Tile.Construction.Family.F0.family j).stock := Tile.Construction.Family.Family.mem_stock.mpr
          ⟨i, rfl⟩
  rcases (Tile.Construction.Family.F0.mem_stock_family_iff j _).mp hs with
    ⟨u, hu, heq⟩ | ⟨hj, r, heq⟩
  · have hb := (Tile.Construction.Family.F0.mem_stock_baseFamily_iff j _).mpr ⟨u, hu, heq⟩
    obtain ⟨b, hb⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    rw [← hb] at h
    exact Or.inl (base_sound j b e l h)
  · rw [← heq] at h
    exact Or.inr ⟨hj, r, h⟩

end Tile.Construction.Labels.LabelOwnershipR1F



end

-- source: Tile.Construction.Family.AlphabetPresenter
section

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel NoStartIn)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft)

end CBP

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

section Lo

/-- Every DELAY state name begins with `DLY.`. -/
theorem dly_ssn (s : Tile.Construction.Passes.Delay.Control.DState) :
    ∃ r, Tile.Construction.Passes.Delay.Control.stateName s = "DLY." ++ r := by
  obtain ⟨v, hv⟩ := s
  cases v with
  | idle phase =>
    refine ⟨"I" ++ toString phase.val, ?_⟩
    show "DLY.I" ++ toString phase.val = _
    rw [← String.append_assoc, show ("DLY." ++ "I" : String) = "DLY.I" by decide]
  | output phase first held seen =>
    refine ⟨"O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen, ?_⟩
    show "DLY.O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen = _
    simp only [String.append_assoc]
    rw [show ("DLY.O" : String) = "DLY." ++ "O" by decide, String.append_assoc]

end Lo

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

end NP

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Construction.Seed.RootedNative (seedClosure)

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Labels.Inventory (r5Inventory)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Seed.RootedNative (seedClosure seedLabel drpLabel XLabel)

open Tile.Construction.Seed.ClosureZLabels (ZLabel)

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end Z10BT

end Tile.Construction.Family.AlphabetPresenter



end

-- source: Tile.Construction.Family.ExemptWorld
section

set_option autoImplicit false

namespace Tile.Construction.Family.ExemptWorld

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.Construction.Probe.SpellFaithful3

section Local

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Local

section Native

open Tile.Construction.Platform (TileNumbering.platform TileNumbering.tileIndex)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Simulation (CanonicalTargetCode)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

variable {La : Type} [DecidableEq La]

/-- **Installed family stock**: the image of the v7g family stock under `seamRepairAll`. -/
theorem mem_installed_family_iff (k : Tile.Construction.Labels.Inventory.r5Inventory.Fam)
    (x : PhysicalTile 3 String) :
    x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock ↔
      ∃ y ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock,
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll y = x := by
  change x ∈ ((Tile.Construction.Labels.Inventory.r5Inventory.family k).map
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock ↔ _
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- **An installed family tile is a surviving v7g tile of the same family, or the seam key that
replaced an old fork of that family.** -/
theorem mem_installed_family_cases {k : Tile.Construction.Labels.Inventory.r5Inventory.Fam}
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock) :
    (x ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock ∧
        ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p ∧
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p ∈
          (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_family_iff k x).1 hx
  by_cases hd : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

open Tile.Construction.Passes.Tdn.StructJ (globSys t0Tile entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (routeSys mem_stockR)

end Native

end Tile.Construction.Family.ExemptWorld



end

-- source: Tile.Construction.Family.OwnedTdnCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedTdnCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Family.ExemptWorld (OwnedX)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG globSys t0Tile)

open Tile.Construction.Passes.Tdn.RouteJ (GR stockR routeSys)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- A property of labels on every face of an installed family tile, from the same property on
the v7g family and on the output labels of the seam keys replacing its old forks. -/
theorem installed_faces_of_old (k : Inv.Fam) (P : String → Prop)
    (hold : ∀ x ∈ (Inv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ)
    (hseam : ∀ j p, j ≠ 2 → P (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    ∀ x ∈ (InstInv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ := by
  intro x hx d ℓ hxd
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
    ⟨hx', -⟩ | ⟨j, p, hj, rfl, hold'⟩
  · exact hold x hx' d ℓ hxd
  · by_cases hd : d = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
    · subst hd
      rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at hxd
      cases hxd
      exact hseam j p hj
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p d hd] at hxd
      exact hold _ hold' d ℓ hxd

end Tile.Construction.Family.OwnedTdnCore



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- Freeness of the installed family from freeness of the v7g family and of the seam output
labels of the P5 fork replacement
(`Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old`). -/
theorem free_installed_of_old (Ns : String → Prop) (k : Inv.Fam)
    (hold : Free Ns (Inv.family k))
    (hseam : ∀ j p, j ≠ 2 → ¬ Ns (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    Free Ns (InstInv.family k) :=
  Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old k (fun ℓ => ¬ Ns ℓ) hold hseam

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

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.FChainStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.FChain

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads)

theorem sep_0 : Sep "c43-r1-north[" H := by decide

theorem sep_1 : Sep "c43-r1-guide-" H := by decide

theorem sep_2 : Sep "c43-r1-edge[" H := by decide

theorem sep_3 : Sep "c43-r1-reset-" H := by decide

theorem sep_4 : Sep "c43-r1-shear[" H := by decide

theorem sep_5 : Sep "UNUSED-EXCURSION-LABEL" H := by decide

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

/-- **A stemmed label is outside the private CHAIN namespaces.** -/
theorem Stem.not_headIn {ℓ : String} (h : Stem ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

/-- `String.intercalate` with a literal first field: the first field leads. -/
theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

/-- Two leading fields. -/
theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r := by
  obtain ⟨r, hr⟩ := intercalate_head b fs
  exact ⟨r, by rw [String.intercalate_cons_cons, hr, String.append_assoc, String.append_assoc,
    String.append_assoc]⟩

end Tile.Construction.Family.FChain



end

-- source: Tile.Construction.Family.FChainTrv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.AlphabetPresenter

namespace FTrv

section Shared

/-- Every DELAY north17 station port: parity, then the state-name root `DLY.`. -/
theorem dly_north_stem (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    Stem (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port) := by
  cases port with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := NP.dly_ssn s
    cases p <;>
      (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.Control.sourceStateName,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                          repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                      first
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                              (by decide)))) | apply Stem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := NP.dly_ssn c
    cases p <;>
      (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple,
        Tile.Construction.Passes.Delay.Control.sourceStateName,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                          repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                      first
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                              (by decide)))) | apply Stem.append)))))))

theorem dly_lo_stem (μ p s) (n : Nat) :
    Stem (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := dly_north_stem _ _

theorem tdm_passName_root (j : Tile.Construction.Passes.Tdm.Core.Pass) :
    ∃ r, Tile.Construction.Passes.Tdm.Core.passName j = "T" ++ r :=
  ⟨"DM." ++ toString (j.val + 1), by
    unfold Tile.Construction.Passes.Tdm.Core.passName
    rw [← String.append_assoc, show ("T" ++ "DM." : String) = "TDM." by decide]⟩

/-- A TDM station label: `north17[base,<family>[<parity>,<parity>:kTDM.…`. -/
theorem tdm_baseLab_stem (μ : Tile.Construction.Passes.Tdm.Core.Mode) (family : String)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (p : Tile.Construction.Passes.Tdm.Core.Parity)
        (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdm.North.baseLab μ family
      (Tile.Construction.Passes.Tdm.Core.parityName p ::
          Tile.Construction.Passes.Tdm.North.stateName j p :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head2 (Tile.Construction.Passes.Tdm.Core.parityName p)
    (Tile.Construction.Passes.Tdm.North.stateName j p) fields
  obtain ⟨t, ht⟩ := tdm_passName_root j
  unfold Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.North.rawLab
      Tile.Construction.Passes.Tdm.Core.modeSpell
  rw [hr]
  apply Stem.append
  cases p
  · have h := (Stem.lit he).append
      ("," ++ Tile.Construction.Passes.Tdm.North.stateName j false ++ r ++ "]" ++ "]]")
    have e : ("[e" : String) = "[" ++ "e" := by decide
    simpa only [Tile.Construction.Passes.Tdm.Core.parityName, Bool.false_eq_true, ↓reduceIte, e,
      String.append_assoc] using h
  · have h := (Stem.lit ho).append (t ++ r ++ "]" ++ "]]")
    have e : ("[o,o:kT" : String) = "[" ++ ("o" ++ ("," ++ ("o" ++ (":k" ++ "T")))) := by decide
    simpa only [Tile.Construction.Passes.Tdm.Core.parityName,
        Tile.Construction.Passes.Tdm.North.stateName, ht, ↓reduceIte, e,
      String.append_assoc] using h

theorem tdm_localLab_stem (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (μ : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) (family : String) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  tdm_baseLab_stem μ family j p fields he ho

theorem tdm_transitionLab_stem (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (μ : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) (b : Bool) (family : String)
        (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  tdm_baseLab_stem μ family j p _ he ho

theorem tdm_lo_stem (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (μ : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) (k : Nat) :
        Stem (Tile.Construction.Passes.Tdm.North.lo j μ p k) :=
  tdm_localLab_stem j μ p "lo" _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                          first
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                  (by decide))))))) (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                          first
                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                  (by decide)
                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                  (by decide)
                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                  (by decide)
                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                  (by decide)
                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                  (by decide)
                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                  (by decide)))))))

end Shared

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

/-- Every DELAY label is spelled (after frame tagging) with a separated literal head: north17
station ports and guide ports through the parity to the root `DLY.`, reset starts to the
token initial (`DLY…`, `INVALID…`), west-chain and route ports at the family, the unused
excursion fallback, and the gate base `lo[<parity>,<parity>:kTRV.H`. -/
theorem delay_taggedSpell_stem (a : Tile.Construction.Passes.Delay.Core.Label) :
    Stem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port =>
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell]
    exact dly_north_stem _ _
  | guide μ p next port =>
    obtain ⟨r, hr⟩ := NP.dly_ssn next
    cases port <;> cases p <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
        Tile.Construction.Passes.Delay.StateView.stateName]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                          repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                      first
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                              (by decide)))) | apply Stem.append)))))))
  | excursion μ p k port =>
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell]
    exact Stem.lit (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                           first
                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                   (by decide)
                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                   (by decide)
                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                   (by decide)
                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                   (by decide)
                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                   (by decide)
                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                   (by decide))))
  | resetStart μ p token =>
    cases p
    · dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
      (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
          ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
              String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                               repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                           first
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                   (by decide)))) | apply Stem.append))))))
    · cases token with
      | live key =>
        cases key <;>
          (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
              Tile.Construction.Passes.Delay.Spelling.spell,
            Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
            Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
                Tile.Construction.Passes.Delay.WestSpelling.keySpell]
           (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
               ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                   String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                    repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                first
                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                        (by decide)
                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                        (by decide)
                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                        (by decide)
                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                        (by decide)
                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                        (by decide)
                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                        (by decide)))) | apply Stem.append)))))))
      | dormant state =>
        dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
            Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
          Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell]
        split
        · split <;> (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                        ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                            String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                             repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                         first
                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                 (by decide)
                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                 (by decide)
                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                 (by decide)
                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                 (by decide)
                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                 (by decide)
                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                 (by decide)))) | apply Stem.append))))))
        · (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
              ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                  String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                   repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                               first
                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                       (by decide)
                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                       (by decide)
                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                       (by decide)
                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                       (by decide)
                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                       (by decide)
                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                       (by decide)))) | apply Stem.append))))))
  | west g =>
    obtain ⟨μ, p, k, port⟩ := g
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell,
            Tile.Construction.Passes.Delay.WestSpelling.portSpell]
       (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
           ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                            first
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                    (by decide)))) | apply Stem.append)))))))
  | route μ p k port =>
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell,
            Tile.Construction.Passes.Delay.Spelling.routePortSpell]
       (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
           ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                            first
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                    (by decide)))) | apply Stem.append)))))))
  | gate μ p =>
    cases p <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.F0DelayTagged.gateBase,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
           ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                            first
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                    (by decide)
                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                    (by decide)))) | apply Stem.append)))))))

end DLY

/-- **DELAY face labels are stemmed.**  Every face label of the native DELAY
family, spelled through the frame-tagged `taggedSpell`, begins with a
separating literal stem; in fact this holds for every DELAY label
constructor (`delay_taggedSpell_stem`). -/
theorem delay_stem :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
      (fun _ a => Stem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => delay_taggedSpell_stem a

end FTrv

end Tile.Construction.Family.FChain



end

-- source: Tile.Construction.Family.FChainTdm
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FChain

namespace FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

theorem modeSpell_stem {a : String} (h : Stem a) (μ : Mode) : Stem (modeSpell μ a) :=
  h.append _

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    Stem (Tile.Construction.Passes.Tdm.North.lo j μ p k) := FTrv.tdm_lo_stem _ _ _ _

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdm.North.sa j μ p b) :=
  FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                           ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                            first
                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                    (by decide)
                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                    (by decide)
                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                    (by decide)
                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                    (by decide)
                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                    (by decide)
                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                    (by decide))))))) (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                           ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                            first
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                    (by decide)))))))

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : Stem (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n o) := by
  obtain ⟨t, ht⟩ := FTrv.tdm_passName_root j
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdm.North.transitionFields, String.intercalate_cons_cons,
      String.intercalate_singleton, Tile.Construction.Passes.Tdm.North.stateName]
     ((
         (simp only [Tile.Construction.Passes.Tdm.Core.parityName, ht, Bool.false_eq_true,
             ↓reduceIte,
             ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                    repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                first
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                        (by decide)))) | apply Stem.append)))))))

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    Stem (guidePortSpell j p g) := by
  obtain ⟨t, ht⟩ := FTrv.tdm_passName_root j
  cases g <;> cases p <;> (dsimp only [guidePortSpell]; ((
                                                            (simp only [Tile.Construction.Passes.Tdm.Core.parityName, ht, Bool.false_eq_true,
                                                                ↓reduceIte,
                                                                ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                       repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                   first
                                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                           (by decide)
                                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                           (by decide)
                                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                           (by decide)
                                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                           (by decide)
                                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                           (by decide)
                                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                           (by decide)))) | apply Stem.append)))))))

theorem shearSpelling_stem (c : String) (k : Nat) :
    Stem (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
      repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                  first
                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                          (by decide)
                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                          (by decide)
                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                          (by decide)
                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                          (by decide)
                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                          (by decide)
                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                          (by decide)))) | apply Stem.append)))

/-- A keyed route label `c43-r1-<family>[…]#TDMj~μ` has a stem as soon as `c43-r1-<family>`
does. -/
theorem routeLabel_stem (j : Pass) (μ : Mode) (family : String)
    (fields : List String) (hf : Pre ("c43-r1-" ++ family)) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j μ family fields) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.routeLabel
      Tile.Construction.Passes.Tdm.RouteFamily.keyed
  apply modeSpell_stem
  exact ((((Stem.lit hf).append _).append _).append _).append _ |>.append _

/-- A keyed route label of the family `edge` stems at its first field. -/
theorem routeLabel_stem1 (j : Pass) (μ : Mode) (family f0 : String)
    (fields : List String) (hf : Pre ("c43-r1-" ++ family ++ "[" ++ f0)) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j μ family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  unfold Tile.Construction.Passes.Tdm.RouteFamily.routeLabel
      Tile.Construction.Passes.Tdm.RouteFamily.keyed
  apply modeSpell_stem
  rw [hr]
  simp only [← String.append_assoc]
  repeat (first | exact Stem.lit hf | apply Stem.append)

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailEdge_stem (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    Stem (tailEdge j μ p i) := routeLabel_stem1 _ _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                   first
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                           (by decide)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (tailFork j μ p) := routeLabel_stem _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                              first
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                      (by decide)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerStart_stem (j : Pass) (μ : Mode) (p : Parity) (f : Bool) :
    Stem (lowerStart j μ p f) := routeLabel_stem _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                  first
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                          (by decide)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerEdge_stem (j : Pass) (μ : Mode) (p : Parity) (f : Bool) (i : Nat) :
    Stem (lowerEdge j μ p f i) := routeLabel_stem1 _ _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                     ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                      first
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                              (by decide)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westIn_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (westIn j μ p) := routeLabel_stem _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                           ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                            first
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                    (by decide)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westEdge_stem (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    Stem (westEdge j μ p i) := routeLabel_stem1 _ _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                   first
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                           (by decide)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westArrive_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (westArrive j μ p) := routeLabel_stem _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                               ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                first
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                        (by decide)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem upperStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (upperStart j μ p) := routeLabel_stem _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                               ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                first
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                        (by decide)))))))

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem headEdge_stem (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    Stem (headEdge j μ p i) := routeLabel_stem1 _ _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                   first
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                           (by decide)))))))

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.resetStart
  apply modeSpell_stem
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdm.Core.parityName,
        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,
      Bool.false_eq_true, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
     (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
         repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                     first
                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                             (by decide)
                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                             (by decide)
                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                             (by decide)
                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                             (by decide)
                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                             (by decide)
                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                             (by decide)))) | apply Stem.append))))

theorem resetStartFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j μ p) := by
  unfold Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling
  apply modeSpell_stem
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdm.Core.parityName, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]
     (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
         repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                     first
                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                             (by decide)
                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                             (by decide)
                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                             (by decide)
                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                             (by decide)
                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                             (by decide)
                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                             (by decide)))) | apply Stem.append))))

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · exact FTrv.dly_lo_stem _ _ _ _

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : Stem g) :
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

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, Stem (f a))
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
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n)) (hg : Stem g) :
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
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                          ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                           first
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                   (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                          ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                           first
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                   (by decide)))))))
                                                                                     | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                  first
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                          (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                                  first
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                          (by decide)))))))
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
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                            ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                             first
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                     (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                            ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                             first
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                     (by decide)))))))
                                                                                       | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                    first
                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                            (by decide)
                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                            (by decide)
                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                            (by decide)
                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                            (by decide)
                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                            (by decide)
                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                            (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                                    first
                                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                            (by decide)
                                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                            (by decide)
                                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                            (by decide)
                                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                            (by decide)
                                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                            (by decide)
                                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                            (by decide)))))))
                                                                                       | exact bridgeLab_stem _ _ _ _ _ _
                                                                                       | exact shearSpelling_stem _ _
                                                                                       | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))))))
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · ((
          repeat (with_reducible first
              | exact MovesStem.nil
              | apply MovesStem.cons
              | apply MovesStem.append
              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                     repeat (with_reducible first
                         | assumption
                         | apply ite_stem
                         | apply withFace_none_stem
                         | apply withFace_some_stem
                         | apply tile2_stem
                         | apply tile3_stem
                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                               with_reducible first
                       | exact lo_stem _ _ _ _
                       | exact sa_stem _ _ _ _
                       | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                            ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                             first
                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                     (by decide)
                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                     (by decide)
                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                     (by decide)
                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                     (by decide)
                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                     (by decide)
                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                     (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                            ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                             first
                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                     (by decide)
                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                     (by decide)
                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                     (by decide)
                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                     (by decide)
                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                     (by decide)
                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                     (by decide)))))))
                       | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                    first
                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                            (by decide)
                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                            (by decide)
                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                            (by decide)
                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                            (by decide)
                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                            (by decide)
                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                            (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                    first
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                            (by decide)
                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                            (by decide)))))))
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
                          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                with_reducible first
                        | exact lo_stem _ _ _ _
                        | exact sa_stem _ _ _ _
                        | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                              first
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                      (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                              first
                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                      (by decide)
                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                      (by decide)
                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                      (by decide)
                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                      (by decide)
                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                      (by decide)
                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                      (by decide)))))))
                        | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                    ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                     first
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                             (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                    ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                     first
                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                             (by decide)
                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                             (by decide)
                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                             (by decide)
                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                             (by decide)
                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                             (by decide)
                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                             (by decide)))))))
                        | exact bridgeLab_stem _ _ _ _ _ _
                        | exact shearSpelling_stem _ _
                        | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)))))
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ((
                                                                          repeat (with_reducible first
                                                                              | exact MovesStem.nil
                                                                              | apply MovesStem.cons
                                                                              | apply MovesStem.append
                                                                              | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                     repeat (with_reducible first
                                                                                         | assumption
                                                                                         | apply ite_stem
                                                                                         | apply withFace_none_stem
                                                                                         | apply withFace_some_stem
                                                                                         | apply tile2_stem
                                                                                         | apply tile3_stem
                                                                                         | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                               with_reducible first
                                                                                       | exact lo_stem _ _ _ _
                                                                                       | exact sa_stem _ _ _ _
                                                                                       | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                            ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                             first
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                     (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                            ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                             first
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                     (by decide)))))))
                                                                                       | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                    first
                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                            (by decide)
                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                            (by decide)
                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                            (by decide)
                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                            (by decide)
                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                            (by decide)
                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                            (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                                    first
                                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                            (by decide)
                                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                            (by decide)
                                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                            (by decide)
                                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                            (by decide)
                                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                            (by decide)
                                                                                                                                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                            (by decide)))))))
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
            | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                  first
                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                          (by decide)
                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                          (by decide)
                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                          (by decide)
                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                          (by decide)
                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                          (by decide)
                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                          (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                  first
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                          (by decide)))))))
            | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                        ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                         first
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                 (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                        ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                         first
                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                 (by decide)))))))
            | exact bridgeLab_stem _ _ _ _ _ _
            | exact shearSpelling_stem _ _
            | exact modeSpell_stem (guidePortSpell_stem _ _ _) _))
  · split <;> ((
                  with_reducible first
                      | exact lo_stem _ _ _ _
                      | exact sa_stem _ _ _ _
                      | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                           ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                            first
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                    (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                           ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                            first
                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                    (by decide)
                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                    (by decide)
                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                    (by decide)
                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                    (by decide)
                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                    (by decide)
                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                    (by decide)))))))
                      | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                   first
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                           (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                   first
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                           (by decide)))))))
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
                                                                            | (dsimp only; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                   repeat (with_reducible first
                                                                                       | assumption
                                                                                       | apply ite_stem
                                                                                       | apply withFace_none_stem
                                                                                       | apply withFace_some_stem
                                                                                       | apply tile2_stem
                                                                                       | apply tile3_stem
                                                                                       | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                                                                             with_reducible first
                                                                                     | exact lo_stem _ _ _ _
                                                                                     | exact sa_stem _ _ _ _
                                                                                     | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                          ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                           first
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                   (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                          ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                           first
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                   (by decide)))))))
                                                                                     | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                  first
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                          (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                                  first
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                          (by decide)))))))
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
          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                              first
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                      (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                              first
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                      (by decide)))))))
        | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                    ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                     first
                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                             (by decide)
                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                             (by decide)
                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                             (by decide)
                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                             (by decide)
                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                             (by decide)
                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                             (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                    ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                     first
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                             (by decide)))))))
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
                           | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                                 with_reducible first
                         | exact lo_stem _ _ _ _
                         | exact sa_stem _ _ _ _
                         | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                              ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                               first
                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                       (by decide)
                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                       (by decide)
                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                       (by decide)
                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                       (by decide)
                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                       (by decide)
                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                       (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                              ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                               first
                                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                       (by decide)
                                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                       (by decide)
                                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                       (by decide)
                                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                       (by decide)
                                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                       (by decide)
                                                                                                                   | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                       (by decide)))))))
                         | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                     ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                      first
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                              (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                     ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                      first
                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                              (by decide)
                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                              (by decide)
                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                              (by decide)
                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                              (by decide)
                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                              (by decide)
                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                              (by decide)))))))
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
          | (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.FChain.FTdm Tile.Construction.Family.FChain.FTdm.TdmHard Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdm.Core in (
                with_reducible first
        | exact lo_stem _ _ _ _
        | exact sa_stem _ _ _ _
        | exact FTrv.tdm_localLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                              first
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                      (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                              first
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                      (by decide)))))))
        | exact FTrv.tdm_transitionLab_stem _ _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                    ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                     first
                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                             (by decide)
                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                             (by decide)
                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                             (by decide)
                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                             (by decide)
                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                             (by decide)
                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                             (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                    ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                     first
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                             (by decide)))))))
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
  · exact resetStartFork_stem _ _ _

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
                                       | exact resetStart_stem _ _ _
                                       | exact nextLaunch_stem _ _ _
                                       | exact shearSpelling_stem _ _
                                       | exact tailEdge_stem _ _ _ _
                                       | exact tailFork_stem _ _ _
                                       | exact lowerStart_stem _ _ _ _
                                       | exact lowerEdge_stem _ _ _ _ _
                                       | exact westIn_stem _ _ _
                                       | exact westEdge_stem _ _ _ _
                                       | exact westArrive_stem _ _ _
                                       | exact upperStart_stem _ _ _
                                       | exact headEdge_stem _ _ _ _)) | ((
                                                     with_reducible first
                                                         | exact resetStart_stem _ _ _
                                                         | exact nextLaunch_stem _ _ _
                                                         | exact shearSpelling_stem _ _
                                                         | exact tailEdge_stem _ _ _ _
                                                         | exact tailFork_stem _ _ _
                                                         | exact lowerStart_stem _ _ _ _
                                                         | exact lowerEdge_stem _ _ _ _ _
                                                         | exact westIn_stem _ _ _
                                                         | exact westEdge_stem _ _ _ _
                                                         | exact westArrive_stem _ _ _
                                                         | exact upperStart_stem _ _ _
                                                         | exact headEdge_stem _ _ _ _))
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_stem _ _ _
                                             | exact nextLaunch_stem _ _ _
                                             | exact shearSpelling_stem _ _
                                             | exact tailEdge_stem _ _ _ _
                                             | exact tailFork_stem _ _ _
                                             | exact lowerStart_stem _ _ _ _
                                             | exact lowerEdge_stem _ _ _ _ _
                                             | exact westIn_stem _ _ _
                                             | exact westEdge_stem _ _ _ _
                                             | exact westArrive_stem _ _ _
                                             | exact upperStart_stem _ _ _
                                             | exact headEdge_stem _ _ _ _))
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_stem _ _ _
                                       | exact nextLaunch_stem _ _ _
                                       | exact shearSpelling_stem _ _
                                       | exact tailEdge_stem _ _ _ _
                                       | exact tailFork_stem _ _ _
                                       | exact lowerStart_stem _ _ _ _
                                       | exact lowerEdge_stem _ _ _ _ _
                                       | exact westIn_stem _ _ _
                                       | exact westEdge_stem _ _ _ _
                                       | exact westArrive_stem _ _ _
                                       | exact upperStart_stem _ _ _
                                       | exact headEdge_stem _ _ _ _)) | ((
                                                     with_reducible first
                                                         | exact resetStart_stem _ _ _
                                                         | exact nextLaunch_stem _ _ _
                                                         | exact shearSpelling_stem _ _
                                                         | exact tailEdge_stem _ _ _ _
                                                         | exact tailFork_stem _ _ _
                                                         | exact lowerStart_stem _ _ _ _
                                                         | exact lowerEdge_stem _ _ _ _ _
                                                         | exact westIn_stem _ _ _
                                                         | exact westEdge_stem _ _ _ _
                                                         | exact westArrive_stem _ _ _
                                                         | exact upperStart_stem _ _ _
                                                         | exact headEdge_stem _ _ _ _))
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_stem _ _ _
                                       | exact nextLaunch_stem _ _ _
                                       | exact shearSpelling_stem _ _
                                       | exact tailEdge_stem _ _ _ _
                                       | exact tailFork_stem _ _ _
                                       | exact lowerStart_stem _ _ _ _
                                       | exact lowerEdge_stem _ _ _ _ _
                                       | exact westIn_stem _ _ _
                                       | exact westEdge_stem _ _ _ _
                                       | exact westArrive_stem _ _ _
                                       | exact upperStart_stem _ _ _
                                       | exact headEdge_stem _ _ _ _)) | ((
                                                     with_reducible first
                                                         | exact resetStart_stem _ _ _
                                                         | exact nextLaunch_stem _ _ _
                                                         | exact shearSpelling_stem _ _
                                                         | exact tailEdge_stem _ _ _ _
                                                         | exact tailFork_stem _ _ _
                                                         | exact lowerStart_stem _ _ _ _
                                                         | exact lowerEdge_stem _ _ _ _ _
                                                         | exact westIn_stem _ _ _
                                                         | exact westEdge_stem _ _ _ _
                                                         | exact westArrive_stem _ _ _
                                                         | exact upperStart_stem _ _ _
                                                         | exact headEdge_stem _ _ _ _))
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_stem _ _ _
                                             | exact nextLaunch_stem _ _ _
                                             | exact shearSpelling_stem _ _
                                             | exact tailEdge_stem _ _ _ _
                                             | exact tailFork_stem _ _ _
                                             | exact lowerStart_stem _ _ _ _
                                             | exact lowerEdge_stem _ _ _ _ _
                                             | exact westIn_stem _ _ _
                                             | exact westEdge_stem _ _ _ _
                                             | exact westArrive_stem _ _ _
                                             | exact upperStart_stem _ _ _
                                             | exact headEdge_stem _ _ _ _))
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         with_reducible first
                                             | exact resetStart_stem _ _ _
                                             | exact nextLaunch_stem _ _ _
                                             | exact shearSpelling_stem _ _
                                             | exact tailEdge_stem _ _ _ _
                                             | exact tailFork_stem _ _ _
                                             | exact lowerStart_stem _ _ _ _
                                             | exact lowerEdge_stem _ _ _ _ _
                                             | exact westIn_stem _ _ _
                                             | exact westEdge_stem _ _ _ _
                                             | exact westArrive_stem _ _ _
                                             | exact upperStart_stem _ _ _
                                             | exact headEdge_stem _ _ _ _))
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ((
                                   with_reducible first
                                       | exact resetStart_stem _ _ _
                                       | exact nextLaunch_stem _ _ _
                                       | exact shearSpelling_stem _ _
                                       | exact tailEdge_stem _ _ _ _
                                       | exact tailFork_stem _ _ _
                                       | exact lowerStart_stem _ _ _ _
                                       | exact lowerEdge_stem _ _ _ _ _
                                       | exact westIn_stem _ _ _
                                       | exact westEdge_stem _ _ _ _
                                       | exact westArrive_stem _ _ _
                                       | exact upperStart_stem _ _ _
                                       | exact headEdge_stem _ _ _ _)) | ((
                                                     with_reducible first
                                                         | exact resetStart_stem _ _ _
                                                         | exact nextLaunch_stem _ _ _
                                                         | exact shearSpelling_stem _ _
                                                         | exact tailEdge_stem _ _ _ _
                                                         | exact tailFork_stem _ _ _
                                                         | exact lowerStart_stem _ _ _ _
                                                         | exact lowerEdge_stem _ _ _ _ _
                                                         | exact westIn_stem _ _ _
                                                         | exact westEdge_stem _ _ _ _
                                                         | exact westArrive_stem _ _ _
                                                         | exact upperStart_stem _ _ _
                                                         | exact headEdge_stem _ _ _ _))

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

end TdmHard

open TdmHard in
/-- **TDM component stems.** Every nonblank face label of every generator of
the TDM component family (sheared stations and their bridges, guide, fork,
sheared keyed return route) begins with a separating literal stem.  Proof:
case on the four subfamilies of `component_stock` and on each tile
constructor; every label constructor begins with a `c43-r1-north[…`,
`c43-r1-guide-…`, `c43-r1-edge[…`, `c43-r1-shear[…` or `c43-r1-reset-…`
literal. -/
theorem tdm_stem :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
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

end Tile.Construction.Family.FChain



end

-- source: Tile.Construction.Family.FChainTdn
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FChain

namespace FTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : Stem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TS (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

theorem passName_root (j : Pass) : ∃ r, passName j = "T" ++ r :=
  ⟨"DN." ++ toString (j.val + 1), by
    unfold passName
    rw [← String.append_assoc, show ("T" ++ "DN." : String) = "TDN." by decide]⟩

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : Stem (lo j p k) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [Tile.Construction.Passes.Tdn.Core.lo, northBase, stateName]; ((
                                                                                            (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                                                                                Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                                                                                String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                            first
                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                    (by decide)
                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                    (by decide)
                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                    (by decide)
                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                    (by decide)
                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                    (by decide)
                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                    (by decide)))) | apply Stem.append)))))))

theorem shear_stem (crossed : String) (k : Nat) : Stem (shearSpelling crossed k) := by
  unfold shearSpelling; (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                            repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                        first
                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                (by decide)
                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                (by decide)
                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                (by decide)
                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                (by decide)
                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                (by decide)
                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                (by decide)))) | apply Stem.append)))

theorem guideIn_stem (j : Pass) (p : Parity) : Stem (guideIn j p) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideIn]; ((
                                         (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                             Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                             repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                         first
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                 (by decide)))) | apply Stem.append)))))))

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) : Stem (guideEdge j p k) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideEdge]; ((
                                           (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                               Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                               repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                           first
                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                   (by decide)
                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                   (by decide)
                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                   (by decide)
                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                   (by decide)
                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                   (by decide)
                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                   (by decide)))) | apply Stem.append)))))))

theorem guideFork_stem (j : Pass) (p : Parity) : Stem (guideFork j p) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideFork]; ((
                                           (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                               Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                               repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                           first
                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                   (by decide)
                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                   (by decide)
                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                   (by decide)
                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                   (by decide)
                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                   (by decide)
                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                   (by decide)))) | apply Stem.append)))))))

/-- The reset start: the key is `TDN<n>`, or `Q6SER-land` on pass twelve. -/
theorem resetStart_stem (j : Pass) (p : Parity) : Stem (resetStart j p) := by
  cases p
  · dsimp only [resetStart]
    simp only [Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]
    (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
        repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                    first
                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                            (by decide)
                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                            (by decide)
                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                            (by decide)
                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                            (by decide)
                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                            (by decide)
                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                            (by decide)))) | apply Stem.append)))
  · dsimp only [resetStart, keyName]
    split <;>
      (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend]
       (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
           repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                       first
                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                               (by decide)
                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                               (by decide)
                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                               (by decide)
                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                               (by decide)
                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                               (by decide)
                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                               (by decide)))) | apply Stem.append))))

/-- The gate launch after a pass.  Pass twelve launches the Q6SER HEAD station: at parity `o`
this is the launch literal, with root `c43-r1-north[`. -/
theorem nextLaunch_stem (j : Pass) (p : Parity) : Stem (nextLaunch j p) := by
  unfold nextLaunch
  split
  · exact lo_stem _ _ _
  · cases p <;>
      (dsimp only [q6serLaunch, northBase]
       simp only [Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, Bool.not_true,
         Bool.not_false, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
       (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
           repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                       first
                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                               (by decide)
                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                               (by decide)
                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                               (by decide)
                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                               (by decide)
                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                               (by decide)
                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                               (by decide)))) | apply Stem.append))))

/-- A TDN station label: `north17[base,<family>[<parity>,<parity>:kTDN.…`. -/
theorem baseLab_stem (family : String) (j : Pass) (p : Parity) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.baseLab family
        (parityName p :: stateName j p :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head2 (parityName p) (stateName j p) fields
  obtain ⟨t, ht⟩ := passName_root j
  unfold Tile.Construction.Passes.Tdn.Station.baseLab northBase
      Tile.Construction.Passes.Tdn.Station.rawLab
  rw [hr]
  cases p
  · have h := (Stem.lit he).append ("," ++ stateName j false ++ r ++ "]" ++ "]]")
    have e : ("[e" : String) = "[" ++ "e" := by decide
    simpa only [Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, ↓reduceIte, e,
      String.append_assoc] using h
  · have h := (Stem.lit ho).append (t ++ r ++ "]" ++ "]]")
    have e : ("[o,o:kT" : String) = "[" ++ ("o" ++ ("," ++ ("o" ++ (":k" ++ "T")))) := by decide
    simpa only [Tile.Construction.Passes.Tdn.Core.parityName,
        Tile.Construction.Passes.Tdn.Core.stateName, ht, ↓reduceIte, e,
      String.append_assoc] using h

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) :=
  baseLab_stem family j p fields he ho

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) :=
  baseLab_stem family j p _ he ho

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.sa j p b) :=
  localLab_stem _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                 first
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                         (by decide))))))) (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                 first
                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                         (by decide)
                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                         (by decide)
                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                         (by decide)
                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                         (by decide)
                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                         (by decide)
                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                         (by decide)))))))

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  obtain ⟨t, ht⟩ := passName_root j
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdn.Station.transitionFields, String.intercalate_cons_cons,
      String.intercalate_singleton, Tile.Construction.Passes.Tdn.Core.stateName]
     ((
         (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
             Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                             repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                         first
                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                 (by decide)
                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                 (by decide)
                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                 (by decide)
                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                 (by decide)
                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                 (by decide)
                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                 (by decide)))) | apply Stem.append)))))))

/-- A keyed route label stems as soon as `c43-r1-` followed by its family does. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : Pre ("c43-r1-" ++ family)) :
    Stem (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  exact (((((Stem.lit h).append _).append _).append _).append _).append _

/-- A keyed route label of the family `edge` stems at its first field. -/
theorem routeLabel_stem1 (j : Pass) (family f0 : String) (fields : List String)
    (h : Pre ("c43-r1-" ++ family ++ "[" ++ f0)) :
    Stem (Tile.Construction.Passes.Tdn.Route.routeLabel j family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  rw [hr]
  simp only [← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) :=
  routeLabel_stem1 _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                    first
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                            (by decide)))))))

theorem tailFork_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.tailFork j p) :=
  routeLabel_stem _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                 first
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                         (by decide)))))))

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                 first
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                         (by decide)))))))

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) :=
  routeLabel_stem1 _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                    first
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                            (by decide)))))))

theorem westIn_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.westIn j p) :=
  routeLabel_stem _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                 first
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                         (by decide)))))))

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.westEdge j p i) :=
  routeLabel_stem1 _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                    first
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                            (by decide)))))))

theorem westArrive_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.westArrive j p) :=
  routeLabel_stem _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                 first
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                         (by decide)))))))

theorem upperStart_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.upperStart j p) :=
  routeLabel_stem _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                 first
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                         (by decide)
                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                         (by decide)))))))

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.headEdge j p i) :=
  routeLabel_stem1 _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                   ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                    first
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                            (by decide)
                                                                        | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                            (by decide)))))))

open Tile.Construction.Passes.Tdn.Station in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                          repeat (with_reducible first
                                                                                              | apply tile2_TS
                                                                                              | apply tile3_TS
                                                                                              | apply ite_TS
                                                                                              | apply withFace_TS
                                                                                              | exact OS_none
                                                                                              | apply OS_some
                                                                                              | exact lo_stem _ _ _
                                                                                              | exact shear_stem _ _
                                                                                              | exact guideIn_stem _ _
                                                                                              | exact guideEdge_stem _ _ _
                                                                                              | exact guideFork_stem _ _
                                                                                              | exact resetStart_stem _ _
                                                                                              | exact nextLaunch_stem _ _
                                                                                              | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                          ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                           first
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                   (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                          ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                           first
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                   (by decide)))))))
                                                                                              | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                  first
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                          (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                                  first
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                          (by decide)))))))
                                                                                              | exact sa_stem _ _ _
                                                                                              | exact bridgeLab_stem _ _ _ _ _
                                                                                              | exact tailEdge_stem _ _ _
                                                                                              | exact tailFork_stem _ _
                                                                                              | exact lowerStart_stem _ _ _
                                                                                              | exact lowerEdge_stem _ _ _ _
                                                                                              | exact westIn_stem _ _
                                                                                              | exact westEdge_stem _ _ _
                                                                                              | exact westArrive_stem _ _
                                                                                              | exact upperStart_stem _ _
                                                                                              | exact headEdge_stem _ _ _
                                                                                              | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> ((
                               repeat (with_reducible first
                                   | apply tile2_TS
                                   | apply tile3_TS
                                   | apply ite_TS
                                   | apply withFace_TS
                                   | exact OS_none
                                   | apply OS_some
                                   | exact lo_stem _ _ _
                                   | exact shear_stem _ _
                                   | exact guideIn_stem _ _
                                   | exact guideEdge_stem _ _ _
                                   | exact guideFork_stem _ _
                                   | exact resetStart_stem _ _
                                   | exact nextLaunch_stem _ _
                                   | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                               ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                first
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                        (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                               ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                first
                                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                        (by decide)
                                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                        (by decide)
                                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                        (by decide)
                                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                        (by decide)
                                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                        (by decide)
                                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                        (by decide)))))))
                                   | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                      ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                       first
                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                               (by decide)
                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                               (by decide)
                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                               (by decide)
                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                               (by decide)
                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                               (by decide)
                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                               (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                      ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                       first
                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                               (by decide)
                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                               (by decide)
                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                               (by decide)
                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                               (by decide)
                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                               (by decide)
                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                               (by decide)))))))
                                   | exact sa_stem _ _ _
                                   | exact bridgeLab_stem _ _ _ _ _
                                   | exact tailEdge_stem _ _ _
                                   | exact tailFork_stem _ _
                                   | exact lowerStart_stem _ _ _
                                   | exact lowerEdge_stem _ _ _ _
                                   | exact westIn_stem _ _
                                   | exact westEdge_stem _ _ _
                                   | exact westArrive_stem _ _
                                   | exact upperStart_stem _ _
                                   | exact headEdge_stem _ _ _
                                   | assumption)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                    repeat (with_reducible first
                                                                        | apply tile2_TS
                                                                        | apply tile3_TS
                                                                        | apply ite_TS
                                                                        | apply withFace_TS
                                                                        | exact OS_none
                                                                        | apply OS_some
                                                                        | exact lo_stem _ _ _
                                                                        | exact shear_stem _ _
                                                                        | exact guideIn_stem _ _
                                                                        | exact guideEdge_stem _ _ _
                                                                        | exact guideFork_stem _ _
                                                                        | exact resetStart_stem _ _
                                                                        | exact nextLaunch_stem _ _
                                                                        | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                    ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                     first
                                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                             (by decide)
                                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                             (by decide)
                                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                             (by decide)
                                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                             (by decide)
                                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                             (by decide)
                                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                             (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                    ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                     first
                                                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                             (by decide)
                                                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                             (by decide)
                                                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                             (by decide)
                                                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                             (by decide)
                                                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                             (by decide)
                                                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                             (by decide)))))))
                                                                        | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                           ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                            first
                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                    (by decide)
                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                    (by decide)
                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                    (by decide)
                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                    (by decide)
                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                    (by decide)
                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                    (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                           ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                            first
                                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                    (by decide)
                                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                    (by decide)
                                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                    (by decide)
                                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                    (by decide)
                                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                    (by decide)
                                                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                    (by decide)))))))
                                                                        | exact sa_stem _ _ _
                                                                        | exact bridgeLab_stem _ _ _ _ _
                                                                        | exact tailEdge_stem _ _ _
                                                                        | exact tailFork_stem _ _
                                                                        | exact lowerStart_stem _ _ _
                                                                        | exact lowerEdge_stem _ _ _ _
                                                                        | exact westIn_stem _ _
                                                                        | exact westEdge_stem _ _ _
                                                                        | exact westArrive_stem _ _
                                                                        | exact upperStart_stem _ _
                                                                        | exact headEdge_stem _ _ _
                                                                        | assumption)))
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    ((
        repeat (with_reducible first
            | apply tile2_TS
            | apply tile3_TS
            | apply ite_TS
            | apply withFace_TS
            | exact OS_none
            | apply OS_some
            | exact lo_stem _ _ _
            | exact shear_stem _ _
            | exact guideIn_stem _ _
            | exact guideEdge_stem _ _ _
            | exact guideFork_stem _ _
            | exact resetStart_stem _ _
            | exact nextLaunch_stem _ _
            | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                        ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                         first
                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                 (by decide)
                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                 (by decide)
                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                 (by decide)
                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                 (by decide)
                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                 (by decide)
                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                 (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                        ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                         first
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                 (by decide)
                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                 (by decide)))))))
            | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                               ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                first
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                        (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                               ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                first
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                        (by decide)))))))
            | exact sa_stem _ _ _
            | exact bridgeLab_stem _ _ _ _ _
            | exact tailEdge_stem _ _ _
            | exact tailFork_stem _ _
            | exact lowerStart_stem _ _ _
            | exact lowerEdge_stem _ _ _ _
            | exact westIn_stem _ _
            | exact westEdge_stem _ _ _
            | exact westArrive_stem _ _
            | exact upperStart_stem _ _
            | exact headEdge_stem _ _ _
            | assumption)))
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                     repeat (with_reducible first
                                                                                         | apply tile2_TS
                                                                                         | apply tile3_TS
                                                                                         | apply ite_TS
                                                                                         | apply withFace_TS
                                                                                         | exact OS_none
                                                                                         | apply OS_some
                                                                                         | exact lo_stem _ _ _
                                                                                         | exact shear_stem _ _
                                                                                         | exact guideIn_stem _ _
                                                                                         | exact guideEdge_stem _ _ _
                                                                                         | exact guideFork_stem _ _
                                                                                         | exact resetStart_stem _ _
                                                                                         | exact nextLaunch_stem _ _
                                                                                         | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                     ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                      first
                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                              (by decide)
                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                              (by decide)
                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                              (by decide)
                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                              (by decide)
                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                              (by decide)
                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                              (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                     ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                      first
                                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                              (by decide)
                                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                              (by decide)
                                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                              (by decide)
                                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                              (by decide)
                                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                              (by decide)
                                                                                                                                                                          | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                              (by decide)))))))
                                                                                         | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                            ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                             first
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                     (by decide)
                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                     (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                            ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                             first
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                     (by decide)
                                                                                                                                                                                 | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                     (by decide)))))))
                                                                                         | exact sa_stem _ _ _
                                                                                         | exact bridgeLab_stem _ _ _ _ _
                                                                                         | exact tailEdge_stem _ _ _
                                                                                         | exact tailFork_stem _ _
                                                                                         | exact lowerStart_stem _ _ _
                                                                                         | exact lowerEdge_stem _ _ _ _
                                                                                         | exact westIn_stem _ _
                                                                                         | exact westEdge_stem _ _ _
                                                                                         | exact westArrive_stem _ _
                                                                                         | exact upperStart_stem _ _
                                                                                         | exact headEdge_stem _ _ _
                                                                                         | assumption)))
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact lo_stem _ _ _
                                                                                             | exact shear_stem _ _
                                                                                             | exact guideIn_stem _ _
                                                                                             | exact guideEdge_stem _ _ _
                                                                                             | exact guideFork_stem _ _
                                                                                             | exact resetStart_stem _ _
                                                                                             | exact nextLaunch_stem _ _
                                                                                             | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                          first
                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                  (by decide)
                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                  (by decide)
                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                  (by decide)
                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                  (by decide)
                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                  (by decide)
                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                  (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                          first
                                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                  (by decide)
                                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                  (by decide)
                                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                  (by decide)
                                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                  (by decide)
                                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                  (by decide)
                                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                  (by decide)))))))
                                                                                             | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                 first
                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                         (by decide)
                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                         (by decide)
                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                         (by decide)
                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                         (by decide)
                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                         (by decide)
                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                         (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                                 first
                                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                         (by decide)
                                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                         (by decide)
                                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                         (by decide)
                                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                         (by decide)
                                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                         (by decide)
                                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                         (by decide)))))))
                                                                                             | exact sa_stem _ _ _
                                                                                             | exact bridgeLab_stem _ _ _ _ _
                                                                                             | exact tailEdge_stem _ _ _
                                                                                             | exact tailFork_stem _ _
                                                                                             | exact lowerStart_stem _ _ _
                                                                                             | exact lowerEdge_stem _ _ _ _
                                                                                             | exact westIn_stem _ _
                                                                                             | exact westEdge_stem _ _ _
                                                                                             | exact westArrive_stem _ _
                                                                                             | exact upperStart_stem _ _
                                                                                             | exact headEdge_stem _ _ _
                                                                                             | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact transitionLab_stem _ _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                               ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                first
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                        (by decide)
                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                        (by decide))))))) (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                               ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                first
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                        (by decide)))))))
  · split
    · exact transitionLab_stem _ _ _ _ _ (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                  first
                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                          (by decide)
                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                          (by decide)
                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                          (by decide)
                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                          (by decide)
                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                          (by decide)
                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                          (by decide))))))) (by (open Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                  first
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                          (by decide)))))))
    · exact lo_stem _ _ _

open Tile.Construction.Passes.Tdn.Station in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                      repeat (with_reducible first
                                                                          | apply tile2_TS
                                                                          | apply tile3_TS
                                                                          | apply ite_TS
                                                                          | apply withFace_TS
                                                                          | exact OS_none
                                                                          | apply OS_some
                                                                          | exact lo_stem _ _ _
                                                                          | exact shear_stem _ _
                                                                          | exact guideIn_stem _ _
                                                                          | exact guideEdge_stem _ _ _
                                                                          | exact guideFork_stem _ _
                                                                          | exact resetStart_stem _ _
                                                                          | exact nextLaunch_stem _ _
                                                                          | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                      ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                       first
                                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                               (by decide)
                                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                               (by decide)
                                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                               (by decide)
                                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                               (by decide)
                                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                               (by decide)
                                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                               (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                      ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                       first
                                                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                               (by decide)
                                                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                               (by decide)
                                                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                               (by decide)
                                                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                               (by decide)
                                                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                               (by decide)
                                                                                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                               (by decide)))))))
                                                                          | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                              first
                                                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                      (by decide)
                                                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                      (by decide)
                                                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                      (by decide)
                                                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                      (by decide)
                                                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                      (by decide)
                                                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                      (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                              first
                                                                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                      (by decide)
                                                                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                      (by decide)
                                                                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                      (by decide)
                                                                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                      (by decide)
                                                                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                      (by decide)
                                                                                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                      (by decide)))))))
                                                                          | exact sa_stem _ _ _
                                                                          | exact bridgeLab_stem _ _ _ _ _
                                                                          | exact tailEdge_stem _ _ _
                                                                          | exact tailFork_stem _ _
                                                                          | exact lowerStart_stem _ _ _
                                                                          | exact lowerEdge_stem _ _ _ _
                                                                          | exact westIn_stem _ _
                                                                          | exact westEdge_stem _ _ _
                                                                          | exact westArrive_stem _ _
                                                                          | exact upperStart_stem _ _
                                                                          | exact headEdge_stem _ _ _
                                                                          | assumption)))
  · subst hm; (try dsimp only); ((
                                    repeat (with_reducible first
                                        | apply tile2_TS
                                        | apply tile3_TS
                                        | apply ite_TS
                                        | apply withFace_TS
                                        | exact OS_none
                                        | apply OS_some
                                        | exact lo_stem _ _ _
                                        | exact shear_stem _ _
                                        | exact guideIn_stem _ _
                                        | exact guideEdge_stem _ _ _
                                        | exact guideFork_stem _ _
                                        | exact resetStart_stem _ _
                                        | exact nextLaunch_stem _ _
                                        | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                    ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                     first
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                             (by decide)
                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                             (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                    ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                     first
                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                             (by decide)
                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                             (by decide)
                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                             (by decide)
                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                             (by decide)
                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                             (by decide)
                                                                                                                         | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                             (by decide)))))))
                                        | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                           ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                            first
                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                    (by decide)
                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                    (by decide)
                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                    (by decide)
                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                    (by decide)
                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                    (by decide)
                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                    (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                           ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                            first
                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                    (by decide)
                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                    (by decide)
                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                    (by decide)
                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                    (by decide)
                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                    (by decide)
                                                                                                                                | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                    (by decide)))))))
                                        | exact sa_stem _ _ _
                                        | exact bridgeLab_stem _ _ _ _ _
                                        | exact tailEdge_stem _ _ _
                                        | exact tailFork_stem _ _
                                        | exact lowerStart_stem _ _ _
                                        | exact lowerEdge_stem _ _ _ _
                                        | exact westIn_stem _ _
                                        | exact westEdge_stem _ _ _
                                        | exact westArrive_stem _ _
                                        | exact upperStart_stem _ _
                                        | exact headEdge_stem _ _ _
                                        | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open Tile.Construction.Passes.Tdn.Station in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact nextLaunch_stem _ _
          | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                      ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                       first
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                               (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                      ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                       first
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                               (by decide)))))))
          | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                              first
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                      (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                              first
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                      (by decide)))))))
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact lo_stem _ _ _
                                      | exact shear_stem _ _
                                      | exact guideIn_stem _ _
                                      | exact guideEdge_stem _ _ _
                                      | exact guideFork_stem _ _
                                      | exact resetStart_stem _ _
                                      | exact nextLaunch_stem _ _
                                      | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                   first
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                           (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                   first
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                           (by decide)))))))
                                      | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                          first
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                  (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                          first
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                  (by decide)))))))
                                      | exact sa_stem _ _ _
                                      | exact bridgeLab_stem _ _ _ _ _
                                      | exact tailEdge_stem _ _ _
                                      | exact tailFork_stem _ _
                                      | exact lowerStart_stem _ _ _
                                      | exact lowerEdge_stem _ _ _ _
                                      | exact westIn_stem _ _
                                      | exact westEdge_stem _ _ _
                                      | exact westArrive_stem _ _
                                      | exact upperStart_stem _ _
                                      | exact headEdge_stem _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact lo_stem _ _ _
                                      | exact shear_stem _ _
                                      | exact guideIn_stem _ _
                                      | exact guideEdge_stem _ _ _
                                      | exact guideFork_stem _ _
                                      | exact resetStart_stem _ _
                                      | exact nextLaunch_stem _ _
                                      | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                   first
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                           (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                   first
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                           (by decide)
                                                                                                                       | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                           (by decide)))))))
                                      | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                          first
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                  (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                          first
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                  (by decide)))))))
                                      | exact sa_stem _ _ _
                                      | exact bridgeLab_stem _ _ _ _ _
                                      | exact tailEdge_stem _ _ _
                                      | exact tailFork_stem _ _
                                      | exact lowerStart_stem _ _ _
                                      | exact lowerEdge_stem _ _ _ _
                                      | exact westIn_stem _ _
                                      | exact westEdge_stem _ _ _
                                      | exact westArrive_stem _ _
                                      | exact upperStart_stem _ _
                                      | exact headEdge_stem _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; ((
                                repeat (with_reducible first
                                    | apply tile2_TS
                                    | apply tile3_TS
                                    | apply ite_TS
                                    | apply withFace_TS
                                    | exact OS_none
                                    | apply OS_some
                                    | exact lo_stem _ _ _
                                    | exact shear_stem _ _
                                    | exact guideIn_stem _ _
                                    | exact guideEdge_stem _ _ _
                                    | exact guideFork_stem _ _
                                    | exact resetStart_stem _ _
                                    | exact nextLaunch_stem _ _
                                    | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                 first
                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                         (by decide)
                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                         (by decide)
                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                         (by decide)
                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                         (by decide)
                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                         (by decide)
                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                         (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                 first
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                         (by decide)))))))
                                    | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                       ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                        first
                                                                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                (by decide)
                                                                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                (by decide)
                                                                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                (by decide)
                                                                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                (by decide)
                                                                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                (by decide)
                                                                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                       ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                        first
                                                                                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                (by decide)
                                                                                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                (by decide)
                                                                                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                (by decide)
                                                                                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                (by decide)
                                                                                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                (by decide)
                                                                                                                            | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                (by decide)))))))
                                    | exact sa_stem _ _ _
                                    | exact bridgeLab_stem _ _ _ _ _
                                    | exact tailEdge_stem _ _ _
                                    | exact tailFork_stem _ _
                                    | exact lowerStart_stem _ _ _
                                    | exact lowerEdge_stem _ _ _ _
                                    | exact westIn_stem _ _
                                    | exact westEdge_stem _ _ _
                                    | exact westArrive_stem _ _
                                    | exact upperStart_stem _ _
                                    | exact headEdge_stem _ _ _
                                    | assumption))))

open Tile.Construction.Passes.Tdn.Station in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact nextLaunch_stem _ _
          | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                      ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                       first
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                               (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                      ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                       first
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                               (by decide)))))))
          | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                              first
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                      (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                              first
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                      (by decide)))))))
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;> split <;> simp only
                          [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact lo_stem _ _ _
                                                                                             | exact shear_stem _ _
                                                                                             | exact guideIn_stem _ _
                                                                                             | exact guideEdge_stem _ _ _
                                                                                             | exact guideFork_stem _ _
                                                                                             | exact resetStart_stem _ _
                                                                                             | exact nextLaunch_stem _ _
                                                                                             | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                          first
                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                  (by decide)
                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                  (by decide)
                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                  (by decide)
                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                  (by decide)
                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                  (by decide)
                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                  (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                          first
                                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                  (by decide)
                                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                  (by decide)
                                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                  (by decide)
                                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                  (by decide)
                                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                  (by decide)
                                                                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                  (by decide)))))))
                                                                                             | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                 first
                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                         (by decide)
                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                         (by decide)
                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                         (by decide)
                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                         (by decide)
                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                         (by decide)
                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                         (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                                 first
                                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                         (by decide)
                                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                         (by decide)
                                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                         (by decide)
                                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                         (by decide)
                                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                         (by decide)
                                                                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                         (by decide)))))))
                                                                                             | exact sa_stem _ _ _
                                                                                             | exact bridgeLab_stem _ _ _ _ _
                                                                                             | exact tailEdge_stem _ _ _
                                                                                             | exact tailFork_stem _ _
                                                                                             | exact lowerStart_stem _ _ _
                                                                                             | exact lowerEdge_stem _ _ _ _
                                                                                             | exact westIn_stem _ _
                                                                                             | exact westEdge_stem _ _ _
                                                                                             | exact westArrive_stem _ _
                                                                                             | exact upperStart_stem _ _
                                                                                             | exact headEdge_stem _ _ _
                                                                                             | assumption)))

theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel q)
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : Tile.Construction.Passes.Tdm.GuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> simp only [Tile.Construction.Passes.Tdn.GuideFork.guideRelabel] <;> ((
                                                                                          repeat (with_reducible first
                                                                                              | apply tile2_TS
                                                                                              | apply tile3_TS
                                                                                              | apply ite_TS
                                                                                              | apply withFace_TS
                                                                                              | exact OS_none
                                                                                              | apply OS_some
                                                                                              | exact lo_stem _ _ _
                                                                                              | exact shear_stem _ _
                                                                                              | exact guideIn_stem _ _
                                                                                              | exact guideEdge_stem _ _ _
                                                                                              | exact guideFork_stem _ _
                                                                                              | exact resetStart_stem _ _
                                                                                              | exact nextLaunch_stem _ _
                                                                                              | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                          ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                           first
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                   (by decide)
                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                   (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                          ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                           first
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                   (by decide)
                                                                                                                                                                               | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                   (by decide)))))))
                                                                                              | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                  first
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                          (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                                  first
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                          (by decide)
                                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                          (by decide)))))))
                                                                                              | exact sa_stem _ _ _
                                                                                              | exact bridgeLab_stem _ _ _ _ _
                                                                                              | exact tailEdge_stem _ _ _
                                                                                              | exact tailFork_stem _ _
                                                                                              | exact lowerStart_stem _ _ _
                                                                                              | exact lowerEdge_stem _ _ _ _
                                                                                              | exact westIn_stem _ _
                                                                                              | exact westEdge_stem _ _ _
                                                                                              | exact westArrive_stem _ _
                                                                                              | exact upperStart_stem _ _
                                                                                              | exact headEdge_stem _ _ _
                                                                                              | assumption)))

theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact nextLaunch_stem _ _
          | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                      ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                       first
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                               (by decide)
                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                               (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                      ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                       first
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                               (by decide)
                                                                                           | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                               (by decide)))))))
          | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                              first
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                      (by decide)
                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                      (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                              first
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                      (by decide)))))))
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Route in
theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact nextLaunch_stem _ _
                                             | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                          first
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                  (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                          first
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                  (by decide)))))))
                                             | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                 first
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                         (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                 first
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                         (by decide)))))))
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact nextLaunch_stem _ _
                                             | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                          first
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                  (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                          first
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                  (by decide)))))))
                                             | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                 first
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                         (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                 first
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                         (by decide)))))))
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact nextLaunch_stem _ _
                                             | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                          first
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                  (by decide)
                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                  (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                          first
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                  (by decide)
                                                                                                                              | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                  (by decide)))))))
                                             | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                 first
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                         (by decide)
                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                         (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                 first
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                         (by decide)
                                                                                                                                     | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                         (by decide)))))))
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h => by cases h; exact nextLaunch_stem _ _)

open Tile.Construction.Passes.Tdn.Route in
theorem routeBase_TS (j : Pass) (p : Parity) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> simp only [baseTile, clearAndSet, shearLabel] <;>
    first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact shear_stem _ _
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                 repeat (with_reducible first
                                                                                     | apply tile2_TS
                                                                                     | apply tile3_TS
                                                                                     | apply ite_TS
                                                                                     | apply withFace_TS
                                                                                     | exact OS_none
                                                                                     | apply OS_some
                                                                                     | exact lo_stem _ _ _
                                                                                     | exact shear_stem _ _
                                                                                     | exact guideIn_stem _ _
                                                                                     | exact guideEdge_stem _ _ _
                                                                                     | exact guideFork_stem _ _
                                                                                     | exact resetStart_stem _ _
                                                                                     | exact nextLaunch_stem _ _
                                                                                     | exact localLab_stem _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                  first
                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                          (by decide)
                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                          (by decide)
                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                          (by decide)
                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                          (by decide)
                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                          (by decide)
                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                          (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                  first
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                          (by decide)
                                                                                                                                                                      | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                          (by decide)))))))
                                                                                     | exact transitionLab_stem _ _ _ _ _ (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                        ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                         first
                                                                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                 (by decide)
                                                                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                 (by decide)
                                                                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                 (by decide)
                                                                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                 (by decide)
                                                                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                 (by decide)
                                                                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                 (by decide))))))) (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                        ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FChain Tile.Construction.Family.OwnedCore Tile.Construction.Family.ProbeTailChainPrivateClass in (
                                                                                                                                                                         first
                                                                                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
                                                                                                                                                                                 (by decide)
                                                                                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
                                                                                                                                                                                 (by decide)
                                                                                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
                                                                                                                                                                                 (by decide)
                                                                                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
                                                                                                                                                                                 (by decide)
                                                                                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
                                                                                                                                                                                 (by decide)
                                                                                                                                                                             | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
                                                                                                                                                                                 (by decide)))))))
                                                                                     | exact sa_stem _ _ _
                                                                                     | exact bridgeLab_stem _ _ _ _ _
                                                                                     | exact tailEdge_stem _ _ _
                                                                                     | exact tailFork_stem _ _
                                                                                     | exact lowerStart_stem _ _ _
                                                                                     | exact lowerEdge_stem _ _ _ _
                                                                                     | exact westIn_stem _ _
                                                                                     | exact westEdge_stem _ _ _
                                                                                     | exact westArrive_stem _ _
                                                                                     | exact upperStart_stem _ _
                                                                                     | exact headEdge_stem _ _ _
                                                                                     | assumption)))

theorem stock_TS_of_gen {F : Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, TS t := by
  intro t ht
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

end TdnStem

/-- **TDN stems on every face.**  Every face label of every tile of the R5 F0 TDN component
(stations with their bridges and outer shear, guide, fork, keyed return route) begins with a
literal separated from the private CHAIN heads. -/
theorem tdn_stem :
    Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  exact TdnStem.component_stock_TS _ (Tile.Construction.Family.Family.gen_mem_stock _ i) e l h

end FTdn

end Tile.Construction.Family.FChain



end

-- source: Tile.Construction.Family.FChainFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.FChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.F0TaggedCore

open Tile.Construction.Family.OwnedCore

/-- Rendering a frame-tagged label only appends to its String part. -/
theorem render_stem {g : FGlue} (h : Stem g.1) : Stem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

set_option backward.isDefEq.respectTransparency false in
/-- **Every face label of `.f j` has a literal stem separated from the CHAIN heads.** -/
theorem f_label_stem (j : Fin 4) (i : (r5Inventory.family (.f j)).Index) (e : Direction 3)
    (l : String) (hl : (r5Inventory.family (.f j)).gen i e = some l) : Stem l := by
  rcases Tile.Construction.Labels.LabelOwnershipR1F.installed_sound j i e l hl with
      ⟨g, hsrc, rfl⟩ | ⟨_, r, hr⟩
  · apply render_stem
    change Stem g.1
    rcases hsrc with ((((⟨k, s, hs, rfl⟩ | ⟨k, a, ha, rfl⟩) | ⟨k, s, hs, rfl⟩) |
        ⟨k, s, hs, rfl⟩) | ⟨k, s, hs, rfl⟩)
    · exact FTrv.trv_stem k _ s hs
    · exact FTrv.delay_stem k _ a ha
    · exact FLft.lft_stem k _ s hs
    · exact FTdm.tdm_stem k _ s hs
    · exact FTdn.tdn_stem k _ s hs
  · simp only [Tile.Construction.Family.F0.seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨i', hi'⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r)
    exact render_stem (g := (a, j)) (FTdn.tdn_stem i' _ a (by rw [hi']; exact ha))

/-- **The v7g family `.f j` is free of the private CHAIN heads.** -/
theorem f_free (j : Fin 4) :
    Free (HeadIn Tile.Construction.Family.ProbeTailChainPrivateClass.chainHeads)
        (Inv.family (.f j)) := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact (f_label_stem j i d ℓ hℓ).not_headIn

/-- The two literal stems of the P5 seam label are separated from the CHAIN heads. -/
theorem seam_sep_chain :
    ∀ p ∈ Tile.Construction.Family.OwnedFamHeads.seamStems,
        Sep p Tile.Construction.Family.ProbeTailChainPrivateClass.chainHeads := by
  decide

/-- **The installed (seam-repaired) family `.f j` is free of the private CHAIN heads.** -/
theorem f_installed_free_proof (j : Fin 4) :
    Free (HeadIn Tile.Construction.Family.ProbeTailChainPrivateClass.chainHeads)
        (InstInv.family (.f j)) :=
  free_installed_of_old _ (.f j) (f_free j)
    (fun s p _ =>
        not_headIn_of_stemIn seam_sep_chain (Tile.Construction.Family.OwnedFamHeads.seam_grammar
        (s + 2) p))

end Tile.Construction.Family.FChain



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.FChain in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Family.F0TaggedCore in
open Tile.Construction.Family.OwnedCore in
theorem solution :
    ∀ (j : Fin 4),
    Free (HeadIn Tile.Construction.Family.ProbeTailChainPrivateClass.chainHeads)
        (InstInv.family (.f j)) :=
  @Tile.Construction.Family.FChain.f_installed_free_proof
end
