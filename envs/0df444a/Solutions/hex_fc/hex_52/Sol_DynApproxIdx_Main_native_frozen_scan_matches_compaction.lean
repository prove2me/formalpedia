-- Prove2me | solution 1 for DynApproxIdx.Main.native_frozen_scan_matches_compaction
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:42:43.649704+00:00
-- url     : https://prove2.me/submissions/556e4df7-b440-4660-b8e3-4a3d698f9b0b

import Definitions.hex_42.hex_73.Def_DynApproxIdx_Main_NativeFrozenScanMeaning

open DynApproxIdx.Main DynApproxIdx.Main.NativeFrozenScanMeaning
open DynApproxIdx.Main.FrozenAnchorCoordinates DynApproxIdx.Main.FrozenAnchorCompaction DynApproxIdx.Main.FrozenAnchorBlocks
open DynApproxIdx.Main.NativeScanFrozenSource (records)

private theorem flat (node : Node) (rank : ℕ) (refs : List ℕ) :
    records node rank refs=words (survivors node rank refs) := by
  induction refs generalizing rank with
  | nil => rfl
  | cons ptr refs ih =>
    cases h : readTree 0 rank node with
    | mk observed cost =>
      obtain ⟨pos,live⟩:=observed
      cases live <;>
        simp [records,survivors,List.zipIdx_cons,h,NativeEmitFrozenRecord.words,words,ih]

private theorem view (b : Block) (node : Node) (refs : List ℕ) (decode : ℕ→Ref)
    (position : b.positions=some node) (table : refs.map decode=b.table.toList) :
    (survivors node 0 refs).map (fun (pos,ptr)=>(pos,decode ptr))=(scan b).1 := by
  let select (x : Ref×ℕ) :=
    let observed:=(readTree 0 x.2 node).1
    if observed.2 then some (observed.1,x.1) else none
  have lift : (survivors node 0 refs).map (fun (pos,ptr)=>(pos,decode ptr)) =
      ((refs.map decode).zipIdx 0).filterMap select := by
    simp only [survivors,List.map_filterMap,List.zipIdx_map,List.filterMap_map]
    congr 1
    funext x
    obtain ⟨ptr,i⟩:=x
    dsimp [select,Function.comp_def]
    split <;> rfl
  rw [lift,table]
  have index : b.table.toList.zipIdx 0 =
      List.ofFn fun i : Fin b.table.size => (b.table[i],i.val) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_zipIdx,List.getElem_ofFn]
      simp
  rw [index]
  let probes := List.ofFn fun i : Fin b.table.size =>
    let r:=FrozenAnchorCoordinates.read b.positions i.val
    (i.val,r.1,b.table[i],r.2+1)
  have project : List.ofFn (fun i : Fin b.table.size=>(b.table[i],i.val)) =
      probes.map (fun x=>(x.2.2.1,x.1)) := by simp [probes,List.map_ofFn,Function.comp_def]
  have projectScan : List.ofFn (fun i : Fin b.table.size =>
      let r:=FrozenAnchorCoordinates.read b.positions i.val
      (r.1,b.table[i],r.2+1)) = probes.map Prod.snd := by simp [probes,List.map_ofFn,Function.comp_def]
  change _ = (List.ofFn _).filterMap _
  rw [project,projectScan,List.filterMap_map,List.filterMap_map]
  apply List.filterMap_congr
  intro x hx
  have membership := List.mem_ofFn.mp hx
  obtain ⟨i,rfl⟩:=membership
  simp [select,position,FrozenAnchorCoordinates.read]
  
theorem solution : NativeFrozenScanMeaning.Spec := by
  exact ⟨flat,view⟩
