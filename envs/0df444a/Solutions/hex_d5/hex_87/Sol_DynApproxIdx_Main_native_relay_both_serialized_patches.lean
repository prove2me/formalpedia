-- Prove2me | solution 1 for DynApproxIdx.Main.native_relay_both_serialized_patches
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:29:11.835949+00:00
-- url     : https://prove2.me/submissions/b2f99fd3-9e45-435d-9d86-7b8fcbefacc0

import Definitions.hex_d5.hex_8d.Def_DynApproxIdx_Main_NativeRelayPatchPair
import Theorems.hex_cd.hex_37.Thm_DynApproxIdx_Main_native_relay_serialized_patch
open DynBrooks DynApproxIdx.Main RangeTree.RAM FixedScaleController NativePatchWindowLoad DualPatchFringes NativePatchRelay NativeRelayLoadedPatch
open NativeNumericFormation NativeNumericBatch NativeInternedParsePass NumericParsePass OrderedNameTable NativeRelayPatchPair
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

private theorem packLen (t : Table) (rs : List Item) : (pack t rs).1.length=rs.length := by
  induction rs generalizing t with
  | nil=>rfl
  | cons r rs ih=>simp [pack,ih]

private theorem idBound {L ss : List ParseSymbol} {ids : List ℕ} (h : spells L ids ss) (i : ℕ) (hi:i∈ids) : i<L.length := by
  induction h with
  | nil=>cases hi
  | cons hit tail ih=>
    rcases List.mem_cons.mp hi with rfl|later
    · exact (List.getElem?_eq_some_iff.mp hit).choose
    · exact ih later

theorem solution : NativeRelayPatchPair.Spec := by
  refine ⟨?_,⟨native_relay_serialized_patch.2 .old,native_relay_serialized_patch.2 .new⟩⟩
  intro R U oldSrc oldDst newSrc newDst bits w side t old new L L' L'' symbols more s begin next
  obtain ⟨u,first,ui,uo,u57,u58,u59,oldWords,oldWidths,frame⟩:=native_relay_serialized_patch.1 R U oldSrc oldDst bits .old w side t old L L' symbols s begin
  let t':=(pack t old).2
  obtain ⟨ready,arrays,widths⟩:=next u frame oldWidths
  have check:=ready
  obtain ⟨_,_,_,_,_,_,_,_,_,spell,_,_,_,_,_,_⟩:=check
  obtain ⟨d,second,di,doo,d57,d58,d59,newWords,newWidths,frame'⟩:=native_relay_serialized_patch.1 R U newSrc newDst bits .new w side t' new L' L'' more u ready
  have packetLength : (source (spelling L') side (pack t old).1).length=3*old.length := by simp [source,triple,List.length_flatMap,packLen,Nat.mul_comm]
  have low : 128 ≤ oldDst := begin.2.2.2.2.2.2.2.2.2.2.2.1.targetLo
  have high (i:ℕ) (hi:128 ≤ i) : i∉NativeRelayLoadedPatch.changed := by unfold NativeRelayLoadedPatch.changed;simp [NativePatchRelay.regs];omega
  have keep : wordsAt d.mem oldDst (source (spelling L') side (pack t old).1) := by
    intro j valid
    have bound : j<3*old.length := by simpa only [packetLength] using valid
    refine (frame' _ (high _ (by omega)) (arrays.imp (fun h=>by omega) (fun h=>by omega)) ?_).trans (oldWords j valid)
    intro id h
    have b : id<L''.length := idBound spell id h
    rcases widths with a|b <;> omega
  refine ⟨d,?_,di.trans ui,doo.trans uo,keep,newWords,newWidths,?_⟩
  · rw [show 10*(old.length+new.length)+16=10*old.length+8+(10*new.length+8) by omega]
    exact .seq first second
  · intro j nr old new a b
    exact (frame' j nr new b).trans (frame j nr old a)
