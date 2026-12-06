-- Prove2me | solution 1 for Tile.Construction.Native.ExecutableCompiler.thm_1_3_computable
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T13:09:42.773119+00:00
-- url     : https://prove2.me/submissions/96aee2c0-68b7-458f-a93e-13bde4174963

import Definitions.hex_db.hex_eb.Def_Tile_Construction_Native_ExecutableCompiler_part2_grp
import Definitions.hex_b7.hex_1d.Def_Tile_Construction_Native_ExecutableCompilerFinal
import Definitions.hex_07.hex_19.Def_Tile_Simulation_IntrinsicUniversality_part2
import Definitions.hex_b5.hex_5e.Def_Tile_Simulation_CanonicalCoverage

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Simulation.ProgramData
section

namespace Tile

namespace Blocks

namespace Representation

end Representation

end Blocks

namespace Simulation

open ATAM

universe v

namespace SeedPlacementCode

end SeedPlacementCode

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end ProgramData

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- Decode inversion: every defined block decode reads an in-range table
entry and outputs the decoding of a listed target tile. -/
theorem decodeBlock_eq_some {program : ProgramData}
    {index : PlatformTileIndex platform} {targetDim : ℕ}
    {code : CanonicalTargetCode targetDim}
    {content : Blocks.Content d program.scale (TileType d (GluePort Label))}
    {tile : TileType targetDim (GluePort code.Label)}
    (h : program.decodeBlock index code content = some tile) :
    ∃ targetId : ℕ, ∃ hlt : targetId < code.tiles.length,
      program.decoder.getD (index.blockRank program.scale content) none =
          some targetId ∧
        code.decodeTile (code.tiles[targetId]'hlt) = tile := by
  unfold decodeBlock at h
  split at h
  · exact absurd h (by simp)
  · next targetId hentry =>
      split at h
      · next hlt => exact ⟨targetId, hlt, hentry, Option.some.inj h⟩
      · exact absurd h (by simp)

/-- The table representation ranges in the canonical target inventory: every
defined block decode outputs the decoding of a listed target tile.  This
holds for every valid table by decode inversion alone. -/
theorem representation_rangeIn (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim)
    (hvalid : program.DecoderValid index code) :
    (program.representation index code hvalid).RangeIn code.tileFinset := by
  intro content tile hdecode
  rw [representation_decode] at hdecode
  rcases decodeBlock_eq_some hdecode with ⟨targetId, hlt, _, htile⟩
  rw [← htile]
  exact List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨code.tiles[targetId]'hlt, List.getElem_mem hlt, rfl⟩)

end ProgramData

end Simulation

end Tile



end

-- source: Tile.Simulation.CanonicalProgram
section

namespace Tile

namespace Simulation

open ATAM

universe v

namespace ProgramAdequate

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel}
  {index : PlatformTileIndex platform}
  {temperature : ℕ} {htemperature : 0 < temperature}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {code : CanonicalTargetCode targetDim} {hcode : code.Valid}
  {program : ProgramData}

/-- Range containment travels along the bridge: the packaged representation
ranges in the decoded target inventory.  This is derivable from decoder
validity alone, which is why `ProgramAdequate` carries no separate `RangeIn`
field. -/
theorem toPointwise_representation_rangeIn
    (adequate : ProgramAdequate platform index temperature htemperature
      slice code hcode program) :
    adequate.toPointwise.representation.RangeIn code.tileFinset :=
  program.representation_rangeIn index code adequate.decoderValid

end ProgramAdequate

end Simulation

end Tile



end

-- source: Tile.Simulation.CanonicalCoverage
section

namespace Tile

namespace Simulation

open ATAM

open Tile.ATAM.RelabelContract

universe u v

section Ambient

variable {d : ℕ} {LabelA : Type u} {LabelB : Type v}
  [DecidableEq LabelA] [DecidableEq LabelB]

end Ambient

section Lists

variable {α : Type u} [DecidableEq α]

end Lists

namespace CanonicalTargetCode

variable {d : ℕ} {LabelA : Type u} [DecidableEq LabelA] (S : System d LabelA)

theorem ofSystem_temperature : (ofSystem S).temperature = S.temperature := rfl

end CanonicalTargetCode

end Simulation

end Tile



end

-- source: Tile.Simulation.ExecutableCompiler
section

namespace Tile

namespace Simulation

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  {platform : TilePlatform simulatorDim SimulatorLabel}
  {index : PlatformTileIndex platform} {temperature : ℕ}
  {htemperature : 0 < temperature}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {admissible : CanonicalTargetCode targetDim → Prop}

namespace ExecutableCompiler

/-- The compiler theorem shape: an executable compiler together with
semantic coverage up to relabeling yields fixed-platform pointwise
universality for the covered class.  Each class member is the relabeled
decode of an admissible valid code; the compiled package simulates that
decoded target exactly, and the target-side relabel transport carries full
`Simulates` to the semantic member while the simulator, scale, slice, seed,
and platform stay fixed.

This is the generic composition only.  It asserts nothing about the still
unconstructed Section 4 physical compiler instance, and it does not claim
computability of any semantic `System → CanonicalTargetCode` map — coverage
is consumed as a pure existence statement. -/
theorem coversUpTo_pointwiseUniversalAt
    (compiler : ExecutableCompiler platform index temperature htemperature
      slice admissible)
    {targetClass : PackedSystem.{u} targetDim → Prop}
    (hcovers : CoversUpTo admissible targetClass) :
    PointwiseUniversalAt platform temperature slice targetClass := by
  intro target htarget
  obtain ⟨code, hcode, hadmissible, ⟨rho⟩⟩ := hcovers target htarget
  exact ⟨(compiler.toPointwise code hadmissible hcode).relabelTarget rho
    (ProgramAdequate.toPointwise_representation_rangeIn
      (compiler.correct code hadmissible hcode))⟩

end ExecutableCompiler

end Simulation

end Tile



end

-- source: Tile.Construction.Platform.ExecutableCoverage
section

set_option autoImplicit false

namespace Tile.Construction.Platform.ExecutableCoverage

open Tile.Simulation

universe u

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Every finite-seed temperature-one target is the relabeling of a valid
canonical target code whose temperature is one. -/
theorem coversUpTo_finiteSeedTemperatureOne :
    CoversUpTo
      (fun code : CanonicalTargetCode 2 => code.temperature = 1)
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) := by
  intro target htarget
  have htemp :
      (CanonicalTargetCode.ofSystem target.system).temperature = 1 := by
    rw [CanonicalTargetCode.ofSystem_temperature]
    exact htarget.1
  exact ⟨CanonicalTargetCode.ofSystem target.system,
    CanonicalTargetCode.ofSystem_valid target.system, htemp,
    ⟨CanonicalTargetCode.relabelingOfSystem target.system⟩⟩

/-- Any executable compiler with the planned R5Star parameters yields
pointwise universality for all finite-seed temperature-one targets. -/
theorem pointwiseUniversalAt_of_compiler
    (compiler :
      ExecutableCompiler Tile.Construction.Platform.Platform.platform
          Tile.Construction.Platform.Platform.tileIndex
        1 Nat.one_pos Tile.Construction.Encoding.GridLayout.slice
        (fun code : CanonicalTargetCode 2 => code.temperature = 1)) :
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) :=
  compiler.coversUpTo_pointwiseUniversalAt
    coversUpTo_finiteSeedTemperatureOne.{u}

end Tile.Construction.Platform.ExecutableCoverage



end

-- source: Tile.Construction.Native.ExecutableCompiler
section

set_option autoImplicit false

namespace Tile.Construction.Native.ExecutableCompiler

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Simulation.CanonicalSingletonRoot

open Tile.Simulation.SeedListReplay Tile.Simulation.SeedListSearch

open Tile.Simulation.BlockEnvelope

open Tile.Construction.Native.ProgramSerialization (decoderRows)

open Tile.Construction.Native.SeedRaw (nativeSeedRaw)

open Tile.Construction.Native.SingletonCompiler (compileSingleton)

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- **Theorem 1.3 (computable form).** The fixed R5Star platform has an
executable compiler for every temperature-one target code, and it is pointwise
intrinsically universal for finite-seed temperature-one aTAM systems. -/
theorem thm_1_3_computable_proof :
    Nonempty (ExecutableCompiler Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      Tile.Construction.Encoding.GridLayout.slice (fun code => code.temperature = 1)) ∧
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) :=
  ⟨⟨compiler⟩,
    Tile.Construction.Platform.ExecutableCoverage.pointwiseUniversalAt_of_compiler compiler⟩

end

end Tile.Construction.Native.ExecutableCompiler



end

section
universe u
open Tile in
open Tile.Construction in
open Tile.Construction.Native in
open Tile.Construction.Native.ExecutableCompiler in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Simulation.CanonicalSingletonRoot in
open Tile.Simulation.SeedListReplay in
open Tile.Simulation.SeedListSearch in
open Tile.Simulation.BlockEnvelope in
open Tile.Construction.Native.ProgramSerialization (decoderRows) in
open Tile.Construction.Native.SeedRaw (nativeSeedRaw) in
open Tile.Construction.Native.SingletonCompiler (compileSingleton) in
theorem solution :
    Nonempty (ExecutableCompiler Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      Tile.Construction.Encoding.GridLayout.slice (fun code => code.temperature = 1)) ∧
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) :=
  @Tile.Construction.Native.ExecutableCompiler.thm_1_3_computable_proof
end
