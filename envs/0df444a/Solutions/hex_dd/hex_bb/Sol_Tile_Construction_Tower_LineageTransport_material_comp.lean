-- Prove2me | solution 1 for Tile.Construction.Tower.LineageTransport.material_comp
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:10:58.164543+00:00
-- url     : https://prove2.me/submissions/28e00b72-e67a-41de-99cb-0ecbf4075037

import Definitions.hex_14.hex_e4.Def_Tile_Construction_Tower_LineageTransportEarly
import Theorems.hex_c7.hex_3f.Thm_Tile_Construction_Tower_LineageTransport_source_comp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Tower.LineageTransport
section

set_option autoImplicit false

namespace Tile.Construction.Tower.LineageTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

open Tile.Construction.Prefix.Source.SourceTransport

section RecordTransport

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancestryA : AuthenticatedAncestry rawA} {ancestryB : AuthenticatedAncestry rawB}
  {ancestryC : AuthenticatedAncestry rawC}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence} {ownerA ownerB ownerC : Position 2}

theorem registered_comp {sourceA sourceB sourceC : AuthSource code hcode hseed}
    {oldRegistered : SourceMaterial.RegisteredEarlier ancestryA a ownerA sourceA}
    {midRegistered : SourceMaterial.RegisteredEarlier ancestryB b ownerB sourceB}
    {newRegistered : SourceMaterial.RegisteredEarlier ancestryC c ownerC sourceC}
    (f g : Nat → Nat)
    (occA : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (occB : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (leading : CertificateTransport.Registered f occA oldRegistered midRegistered)
    (trailing : CertificateTransport.Registered g occB midRegistered newRegistered) :
    CertificateTransport.Registered (g ∘ f) (occB ∘ occA) oldRegistered newRegistered := by
  obtain ⟨occEqA,sourceA,decorationA⟩ := leading
  obtain ⟨occEqB,sourceB,decorationB⟩ := trailing
  exact ⟨occEqB.trans (congrArg occB occEqA),source_comp f g _ _ _ sourceA sourceB,
    decoration_comp f g decorationA decorationB⟩

theorem realized_comp {targetA targetB targetC : SourceMaterial.Stage code}
    {needA needB needC : SourceMaterial.Need}
    {recipeA : SourceMaterial.Recipe code hcode hseed targetA needA}
    {recipeB : SourceMaterial.Recipe code hcode hseed targetB needB}
    {recipeC : SourceMaterial.Recipe code hcode hseed targetC needC}
    {oldRealized : SourceMaterial.Realized ancestryA a ownerA recipeA}
    {midRealized : SourceMaterial.Realized ancestryB b ownerB recipeB}
    {newRealized : SourceMaterial.Realized ancestryC c ownerC recipeC}
    (f g : Nat → Nat)
    (occA : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (occB : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (leading : CertificateTransport.Realized f occA oldRealized midRealized)
    (trailing : CertificateTransport.Realized g occB midRealized newRealized) :
    CertificateTransport.Realized (g ∘ f) (occB ∘ occA) oldRealized newRealized := by
  obtain ⟨writerA,auxiliaryA,registeredA,witnessA⟩ := leading
  obtain ⟨writerB,auxiliaryB,registeredB,witnessB⟩ := trailing
  refine ⟨?_,?_,?_,?_⟩
  · cases optionA : recipeA.writer <;> cases optionB : recipeB.writer <;>
      cases optionC : recipeC.writer
    all_goals simp only [optionA,optionB,optionC] at writerA writerB ⊢
    all_goals exact source_comp f g _ _ _ writerA writerB
  · have composeLists : ∀ (xs ys zs : List (AuthSource code hcode hseed)),
        List.Forall₂ (SourceTransport.Source f) xs ys →
        List.Forall₂ (SourceTransport.Source g) ys zs →
        List.Forall₂ (SourceTransport.Source (g ∘ f)) xs zs := by
      intro xs ys zs relatedA relatedB
      induction relatedA generalizing zs with
      | nil => cases relatedB; exact .nil
      | cons relation rest ih =>
          cases relatedB with
          | cons relationB restB =>
              exact .cons (source_comp f g _ _ _ relation relationB) (ih _ restB)
    exact composeLists _ _ _ auxiliaryA auxiliaryB
  · intro oldSource oldWriter newSource newWriter
    cases middleWriter : recipeB.writer with
    | none => simp only [oldWriter,middleWriter] at writerA
    | some middleSource =>
        exact registered_comp f g occA occB
          (registeredA oldSource oldWriter middleSource middleWriter)
          (registeredB middleSource middleWriter newSource newWriter)
  · intro source member
    obtain ⟨middleSource,middleMember,relatedA⟩ := witnessA source member
    obtain ⟨newSource,newMember,relatedB⟩ := witnessB middleSource middleMember
    exact ⟨newSource,newMember,registered_comp f g occA occB relatedA relatedB⟩

theorem material_comp_proof {targetA targetB targetC : SourceMaterial.Stage code}
    {oldMaterial : SourceMaterial.EntryMaterial ancestryA a targetA}
    {midMaterial : SourceMaterial.EntryMaterial ancestryB b targetB}
    {newMaterial : SourceMaterial.EntryMaterial ancestryC c targetC}
    (f g : Nat → Nat)
    (occA : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (occB : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (leading : CertificateTransport.Material f occA oldMaterial midMaterial)
    (trailing : CertificateTransport.Material g occB midMaterial newMaterial) :
    CertificateTransport.Material (g ∘ f) (occB ∘ occA) oldMaterial newMaterial := by
  obtain ⟨entryA,needsA,realizedA⟩ := leading
  obtain ⟨entryB,needsB,realizedB⟩ := trailing
  refine ⟨entryB.trans (congrArg occB entryA),needsB.trans needsA,?_⟩
  intro oldIndex newIndex equal
  let middleIndex : Fin (SourceMaterial.needs hcode hseed targetB).length :=
    ⟨oldIndex.val,by rw [needsA]; exact oldIndex.isLt⟩
  exact realized_comp f g occA occB (realizedA oldIndex middleIndex rfl)
    (realizedB middleIndex newIndex equal)

end RecordTransport

end

end Tile.Construction.Tower.LineageTransport



end

section
universe u
open Tile in
open Tile.Construction in
open Tile.Construction.Tower in
open Tile.Construction.Tower.LineageTransport in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Prefix.DecoderWitness in
open Tile.Construction.Prefix.Source.SourceTransport in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {first middle last : (simulator code hcode hseed).State} {before : SourceHistory code hcode hseed first} {intermediate : SourceHistory code hcode hseed middle} {after : SourceHistory code hcode hseed last} {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after} {ancestryA : AuthenticatedAncestry rawA} {ancestryB : AuthenticatedAncestry rawB} {ancestryC : AuthenticatedAncestry rawC} {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence} {c : after.NonseedOccurrence} {targetA targetB targetC : SourceMaterial.Stage code}
    {oldMaterial : SourceMaterial.EntryMaterial ancestryA a targetA}
    {midMaterial : SourceMaterial.EntryMaterial ancestryB b targetB}
    {newMaterial : SourceMaterial.EntryMaterial ancestryC c targetC}
    (f g : Nat → Nat)
    (occA : before.NonseedOccurrence → intermediate.NonseedOccurrence)
    (occB : intermediate.NonseedOccurrence → after.NonseedOccurrence)
    (leading : CertificateTransport.Material f occA oldMaterial midMaterial)
    (trailing : CertificateTransport.Material g occB midMaterial newMaterial),
    CertificateTransport.Material (g ∘ f) (occB ∘ occA) oldMaterial newMaterial :=
  @Tile.Construction.Tower.LineageTransport.material_comp_proof
end
