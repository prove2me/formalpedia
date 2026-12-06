-- Prove2me | solution 1 for Tile.Construction.Orientation.SelectBFReceiver.bf_star_fibre
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:34:54.703075+00:00
-- url     : https://prove2.me/submissions/71c88485-3146-4bb6-ada2-c5d0095a5601

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

/-- **Receivers are fibres**: in a system programmed on the inventory with positive
strengths, the tiles admitted by the face `e` of `u` carrying label `l` are exactly the
inventory's fibre at the opposite face and the same label. -/
theorem incomingTiles_eq_fibre (I : Tile.Construction.Family.Inventory Label) (S : System 3 Label)
    (hS : S.tileSet = I.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (u : PhysicalTile 3 Label) (e : Direction 3) (l : Label) (hu : u e = some l) :
    incomingTiles S u e = I.fibre e.opposite (some l) := by
  ext t
  rw [mem_incomingTiles, mem_fibre, hS, hu]
  constructor
  · rintro ⟨ht, hb⟩
    have hb' : 0 < S.glue.bond (t e.opposite) (some l) := hb
    obtain ⟨g, hg, hl, -⟩ := (GluePhysics.bond_pos_iff S.glue _ _).1 hb'
    exact ⟨ht, by rw [hg, Option.some.inj hl]⟩
  · rintro ⟨ht, he⟩
    refine ⟨ht, ?_⟩
    show 0 < S.glue.bond (t e.opposite) (some l)
    exact (GluePhysics.bond_pos_iff S.glue _ _).2 ⟨l, he, rfl, hpos l⟩

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalog
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Repaired receiver fibres, from the old ones. -/
theorem mem_seamFibre_iff (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).fibre e g ↔
      (t ∈ I.fibre e g ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p ∧ seamFork j p e = g := by
  rw [Tile.Construction.Family.Inventory.mem_fibre, mem_seamStock_iff I hold,
      Tile.Construction.Family.Inventory.mem_fibre]
  constructor
  · rintro ⟨(⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩), he⟩
    · exact Or.inl ⟨⟨ht, he⟩, hd⟩
    · exact Or.inr ⟨j, p, hj, rfl, he⟩
  · rintro (⟨⟨ht, he⟩, hd⟩ | ⟨j, p, hj, rfl, he⟩)
    · exact ⟨Or.inl ⟨ht, hd⟩, he⟩
    · exact ⟨Or.inr ⟨j, p, hj, rfl⟩, he⟩

/-- **Fibre transfer.** A fibre whose label no old or seam key carries on that face is unchanged.
This is how every existing census over other labels carries over to the repaired catalog. -/
theorem seamFibre_eq_of_faces (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    (mapInventory seamRepairAll I).fibre e g = I.fibre e g := by
  ext t
  rw [mem_seamFibre_iff I hold]
  constructor
  · rintro (⟨ht, -⟩ | ⟨j, p, hj, -, he⟩)
    · exact ht
    · exact absurd he (hsf j p hj)
  · intro ht
    refine Or.inl ⟨ht, fun hd => ?_⟩
    obtain ⟨j, p, hj, rfl⟩ := (delete6_iff t).mp hd
    exact hof j p hj (Tile.Construction.Family.Inventory.mem_fibre.mp ht).2

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ApexSeamBFFree
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_faces_take9 : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    (seamFork j p d).all (fun l => l.toList.take 9 != bfChars) = true := by
  decide +kernel

/-- **No face of an inserted seam key is in the CBP namespace.** -/
theorem seamFork_face_not_BF (j : Fin 4) (p : Bool) (d : Direction 3) (l : String)
    (h : seamFork j p d = some l) : ¬ bfChars <+: l.toList := by
  have hall := seamFork_faces_take9 j p d
  rw [h] at hall
  exact not_prefix_of_take9 l hall

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalogProduction
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- **Census transfer**: fibres away from the fork faces are unchanged. -/
theorem r5InventorySeam_fibre_eq (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    r5InventorySeam.fibre e g = Tile.Construction.Labels.Inventory.r5Inventory.fibre e g := by
    simpa only [r5InventorySeam] using
      (seamFibre_eq_of_faces Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) e g hof hsf)

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem old_face_mem (t : PhysicalTile 3 String) (ht : t ∈ oldStock)
    (e : Direction 3) (g : String) (hg : t e = some g) : g ∈ oldStrings := by
  rw [oldStrings]
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
  simp [hg]

theorem old_length_le (g : String) (hg : g ∈ oldStrings) : g.length ≤ M := by
  rw [M]
  apply Finset.le_sup (f := id)
  rw [oldLengths]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

theorem freshBase_length (a : Fields) : M+1 ≤ (freshBase a).length := by
  simp only [freshBase,bangs,String.length_append,String.length_ofList,List.length_replicate]
  omega

theorem freshRendered_length (a : Fields) (j : Fin 4) :
    M+1 ≤ (freshRendered a j).length := by
  have h := freshBase_length a
  unfold freshRendered Tile.Construction.Family.F0DelayTagged.render
  split_ifs <;> simp only [String.length_append] <;> omega

/-- Freshness holds against every face label after all old renderers. -/
theorem freshRendered_ne_old (a : Fields) (j : Fin 4) (g : String)
    (hg : g ∈ oldStrings) : freshRendered a j ≠ g := by
  intro he
  have hnew := freshRendered_length a j
  have hold := old_length_le g hg
  rw [he] at hnew
  omega

theorem freshRendered_ne_old_face (a : Fields) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ oldStock) (e : Direction 3)
    (g : String) (hg : t e = some g) : freshRendered a j ≠ g :=
  freshRendered_ne_old a j g (old_face_mem t ht e g hg)

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

theorem boundary_tail (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.route μ p k .tailFork) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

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

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BT

section F

open Tile.Construction.Family.F0TaggedCore

end F

section Seed

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end GateDir

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft NoStartIn)

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- CBP-namespace receivers in the P5-repaired installed stock are the v7g catalog fibre:
neither a deleted key nor an inserted seam key carries a `c43-r1-BF` label on any face
(`Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF`, `seamFork_face_not_BF`), so
`r5InventorySeam_fibre_eq` applies with both side conditions. -/
theorem installed_incoming_eq_oldFibre (U : System 3 String)
    (hU : U.tileSet = Tile.Construction.Platform.TileNumbering.installedInventory.stock)
        (hpos : ∀ g, 0 < U.glue.strength g)
    (u : PhysicalTile 3 String) (e : Direction 3) (L : String) (hu : u e = some L)
    (hL : BFNs L) :
    incomingTiles U u e = Tile.Construction.Labels.Inventory.r5Inventory.fibre e.opposite
        (some L) := by
  have hb : Tile.Construction.FrameZero.ApexSeamRepair.bfChars <+: L.toList := by
    have hs : bfStem.toList = Tile.Construction.FrameZero.ApexSeamRepair.bfChars := by
        unfold bfStem; decide +kernel
    rw [← hs]
    exact hL
  rw [Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.incomingTiles_eq_fibre U hU hpos u
      e L hu]
  apply Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq
  · intro j p _ h
    exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_face_not_BF j p _ L h hb
  · intro j p _ h
    exact Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF j p _ L h hb

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

end Tables

end Tile.Construction.Labels.SelExhaustion



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem star_fibre (e : Direction 3) (g : GluePort String) :
    starInventory.fibre e g =
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g \ E) ∪
          newFibre e g := by
  ext t
  simp only [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,Finset.mem_union,
      Finset.mem_sdiff,mem_newFibre]
  tauto

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Orientation.SelectHeader
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeader

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

/-- No face of an actual CBP source is a DELAY boundary query. -/
theorem cbp_query_ne (k : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock) (e : Direction 3)
    (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) (frame : Fin 4) :
    tile e ≠ some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q
        frame) := by
  intro hface
  have hm : tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).fibre e
      (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q frame)) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, hface⟩
  rw [(Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign (.cbp k) trivial).1 q frame e]
      at hm
  exact Finset.notMem_empty _ hm

theorem cbp_gate_ne (k : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.Family.Select.physicalFamily k).stock) (e : Direction 3)
    (mode : Tile.Construction.Passes.Delay.Control.Mode) (parity : Parity) (frame : Fin 4) :
    tile e ≠ some (Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Family.F0DelayTagged.gateBase mode parity, frame)) := by
  intro hface
  have hm : tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).fibre e
      (some (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase mode parity, frame))) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht, hface⟩
  rw [(Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign (.cbp k) trivial).2
    mode parity frame e] at hm
  exact Finset.notMem_empty _ hm

end Tile.Construction.Orientation.SelectHeader



end

-- source: Tile.Construction.Orientation.SelectFibre
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectFibre

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.SelectHeader

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- All faces of actual CBP members exclude new DELAY aliases. Membership in
U0 already suffices for the old-string length bound; no U5 premise is added. -/
theorem new_fibre_empty_of_cbp_owned (k : Fin 4) (witness : PhysicalTile 3 String)
    (hown : witness ∈ (Tile.Construction.Family.Select.physicalFamily k).stock)
    (face : Direction 3) (label : String) (hface : witness face = some label)
    (e : Direction 3) : newFibre e (some label) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro tile htile
  obtain ⟨hN, hnew⟩ := (mem_newFibre _ _ tile).mp htile
  obtain ⟨a, frame, i, rfl⟩ := (mem_N_iff tile).mp hN
  rcases newTile_boundary_or_fresh a frame i e label hnew with
    ⟨_, _, hreset⟩ | ⟨n, hfresh⟩ | ⟨d, boundary, hfinal, _, hboundary⟩
  · rw [hreset, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hface
    exact cbp_query_ne k witness hown face
      (.reset a.1 a.2.1 (.live (key a))) frame hface
  · have hold : witness ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      apply Finset.mem_union_left
      exact Tile.Construction.Family.Inventory.mem_stock.mpr ⟨.cbp k, hown⟩
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face
      (fields a n) frame witness hold face label hface hfresh.symm
  · obtain ⟨phase, bit, first, final, hkey⟩ := key_deposit a
    rw [hkey] at hfinal
    cases final with
    | false =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
      have hlabel := congrArg Prod.snd (Option.some.inj hfinal)
      dsimp only [Prod.snd] at hlabel
      rw [hboundary, ← hlabel, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
          at hface
      exact cbp_query_ne k witness hown face
        (.tail a.1 a.2.1 (.deposit phase bit first false)) frame hface
    | true =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
      have hlabel := congrArg Prod.snd (Option.some.inj hfinal)
      dsimp only [Prod.snd] at hlabel
      rw [hboundary, ← hlabel, Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
          at hface
      exact cbp_gate_ne k witness hown face a.1
        (uniformLaunch a.2.1 phase) ((1 : Fin 4) + frame) hface

end Tile.Construction.Orientation.SelectFibre



end

-- source: Tile.Construction.Orientation.SelectKeyedClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedClassifier

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Label PTile)

open Tile.Construction.Family.SelectSpelling (spell)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm DigitBF)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The query is the actual source face after the installed CBP frame. -/
theorem rendered_face (k : Fin 4) (idx : Index) (e : Direction 3) (p : Port)
    (h : Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e = some p) :
    renderKeyed k idx (σk k e) = some (queryLabel k idx.parity idx.key p) := by
  rw [renderKeyed, Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  change ((Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e).map
    (Tile.Construction.Family.SelectKeyedRoute.spell k idx.parity idx.key)).map
    (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)) = _
  rw [h] <;> rfl

end Tile.Construction.Orientation.SelectKeyedClassifier



end

-- source: Tile.Construction.Orientation.SelectBFReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectBFReceiver

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Label PTile)

open Tile.Construction.Family.SelectSpelling (spell)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm DigitBF)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedClassifier (Receiver queryLabel rendered_face)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- The exact repaired-stock transfer applies to every actual BF source
face, including a BF launch. The subtraction by E is retained. -/
theorem bf_star_fibre_proof (k : Fin 4) (idx : Index) (e : Direction 3) (p : Port)
    (h : Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e = some p)
    (hLd : DigitBF k (queryLabel k idx.parity idx.key p)) :
    starInventory.fibre (σk k e).opposite (some (queryLabel k idx.parity idx.key p)) =
      Tile.Construction.Labels.Inventory.r5Inventory.fibre (σk k e).opposite
        (some (queryLabel k idx.parity idx.key p)) \ E := by
  have hface := rendered_face k idx e p h
  have hbf : Tile.Construction.Labels.BFNamespaceCensus.BFNs (queryLabel k idx.parity idx.key p) :=
      hLd.BFNs
  have h5 := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.incomingTiles_eq_fibre
    (reference k idx) rfl (fun _ => Nat.one_pos) (renderKeyed k idx) (σk k e)
    (queryLabel k idx.parity idx.key p) hface
  have h0 := Tile.Construction.Labels.SelExhaustion.installed_incoming_eq_oldFibre (reference k idx)
      rfl
    (fun _ => Nat.one_pos) (renderKeyed k idx) (σk k e)
    (queryLabel k idx.parity idx.key p) hface hbf
  have hU5 := h5.symm.trans h0
  rw [Tile.Construction.Passes.Delay.DepositRepairFibres.star_fibre, hU5,
    Tile.Construction.Orientation.SelectFibre.new_fibre_empty_of_cbp_owned k (renderKeyed k idx)
      (Tile.Construction.Orientation.SelectKeyedFibre.keyed_owning k idx) (σk k e)
      (queryLabel k idx.parity idx.key p) hface, Finset.union_empty]

end Tile.Construction.Orientation.SelectBFReceiver



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.SelectBFReceiver in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Select.Select (Label PTile) in
open Tile.Construction.Family.SelectSpelling (spell) in
open Tile.Construction.Native.SelectClassifier (renderSelect) in
open Tile.Construction.Labels.SelExhaustion (σk σk_symm DigitBF) in
open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed) in
open Tile.Construction.Orientation.SelectKeyedClassifier (Receiver queryLabel) in
open Tile.Construction.Family.SelectKeyedRoute (Key Port Index) in
open Tile.Construction.Passes.Delay.DepositRepairStock in
theorem solution :
    ∀ (k : Fin 4) (idx : Index) (e : Direction 3) (p : Port)
    (h : Tile.Construction.Family.SelectKeyedRoute.sourceFaces idx.role e = some p)
    (hLd : DigitBF k (queryLabel k idx.parity idx.key p)),
    starInventory.fibre (σk k e).opposite (some (queryLabel k idx.parity idx.key p)) =
      Tile.Construction.Labels.Inventory.r5Inventory.fibre (σk k e).opposite
        (some (queryLabel k idx.parity idx.key p)) \ E :=
  @Tile.Construction.Orientation.SelectBFReceiver.bf_star_fibre_proof
end
