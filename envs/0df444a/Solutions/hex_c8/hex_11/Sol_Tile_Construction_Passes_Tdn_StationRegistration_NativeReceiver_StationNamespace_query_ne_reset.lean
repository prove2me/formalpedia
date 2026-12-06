-- Prove2me | solution 1 for Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.query_ne_reset
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:11:59.748823+00:00
-- url     : https://prove2.me/submissions/925e95d5-cb67-42af-8b0a-8f56ad66b3bc

import Theorems.hex_12.hex_fc.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_StationNamespace_query_head

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

-- source: Tile.Construction.Passes.Tdn.InternalStationReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag spellG spellN entsN)

open Tile.Construction.Passes.Tdn.StationOrient (strTile)

open Tile.Construction.Probe.SpellFaithful3 (CanonN)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

namespace StationNamespace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL)

theorem query_ne_reset_proof (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (rest : String) :
    spellN j p b (inLab en) ≠ "c43-r1-reset-start[" ++ rest := by
  intro equal
  have head : Ns (spellN j p b (inLab en)) := by
    simpa only [Tile.Construction.Frames.Frozen.label_zero] using query_head j p b en hen 0
  exact not_headIn_of_sep (by decide : Sep "c43-r1-reset-start[" heads) (equal ▸ head)

namespace Z10B

end Z10B

end StationNamespace

namespace SourceAlphabet

end SourceAlphabet

namespace DelayFields

end DelayFields

end Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdn in
open Tile.Construction.Passes.Tdn.StationRegistration in
open Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver in
open Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel) in
open Tile.Construction.Passes.Tdn.StructJ (GLab tag spellG spellN entsN) in
open Tile.Construction.Passes.Tdn.StationOrient (strTile) in
open Tile.Construction.Probe.SpellFaithful3 (CanonN) in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems) in
open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL) in
theorem solution :
    ∀ (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (rest : String),
    spellN j p b (inLab en) ≠ "c43-r1-reset-start[" ++ rest :=
  @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.query_ne_reset_proof
end
