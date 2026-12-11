-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_stable_errata_symbol_routing
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:40:05.050333+00:00
-- url     : https://prove2.me/submissions/dc7cb805-ab2f-4937-b39c-313dc79381b2

import Definitions.hex_b9.hex_fa.Def_DynApproxIdx_Main_NativePackedStableSymbolRouting
import Theorems.hex_32.hex_fe.Thm_DynApproxIdx_Main_native_store_all_errata_symbol_tags
import Theorems.hex_9b.hex_8e.Thm_DynApproxIdx_Main_native_route_packed_catalog_tags_stably

open DynApproxIdx.Main DynApproxIdx.Main.NativePackedStableSymbolRouting DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativePackedSymbolRouting (arenaEnd model layout tags ranks other projection buckets queue nodes)
open DynApproxIdx.Main.NativeGroupAndRouteNumericTags (queueWords nodeWords)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.NativeErrataSymbolTagStep (tag)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem tagFit (back : Bool) (R depth : ℕ) (key : Key) (pos : 0 < R)
    (wide : ∀ x∈key.slices,∀a∈x.doc.word,a+1 < R) : tag back depth key < R := by
  let rest:=(key.text back).drop depth
  change BatchedErrata.nextKey rest < R
  cases h : rest with
  | nil => exact pos
  | cons a as =>
    have inside : a∈(key.text back).drop depth := by change a∈rest;rw [h];exact List.mem_cons_self ..
    have row : a∈key.text back := List.mem_of_mem_drop inside
    change a∈key.slices.flatMap (NativeCatalogSlice.view back) at row
    obtain ⟨x,mem,aAt⟩:=List.mem_flatMap.mp row
    have seek := List.mem_of_mem_take aAt
    have raw : a∈x.doc.word := by
      cases back
      · exact List.mem_of_mem_drop seek
      · exact List.mem_of_mem_take (List.mem_reverse.mp seek)
    exact wide x mem a raw

theorem solution : NativePackedStableSymbolRouting.Spec := by
  constructor
  · intro back σ g q ordered table tmp depth height parts ks s ready n ts m
    let R:=cap σ
    have lo:=ready.low
    have hi:=ready.arena
    have group:=ready.group
    have tLo:=group.tmpLo
    have len : ts.length=n := by simp [ts,NativeErrataSymbolTags.values,n]
    have right : arenaEnd g n < R := hi
    obtain ⟨a,u,ab,scan,tagMem,_,ip,ot,preserve⟩:=native_store_all_errata_symbol_tags.1 back R q ordered table tmp (tags g)
      depth height parts ks s group
    have u47 : u.mem 47=g :=
      (preserve 47 (by decide) (Or.inl (by omega)) (Or.inl (by unfold tags;omega))).trans ready.base
    have u9 : u.mem 9=n :=
      (preserve 9 (by decide) (Or.inl (by omega)) (Or.inl (by unfold tags;omega))).trans group.sizeReg
    have valuesFit (v : ℕ) (mem : v∈ts) : v < R := by
      obtain ⟨key,keyMem,eq⟩:=List.mem_map.mp mem
      obtain ⟨j,jBound,jEq⟩:=List.getElem_of_mem keyMem
      have jb : ks[j]?=some key := by rw [List.getElem?_eq_getElem jBound,jEq]
      obtain ⟨id,_,_,_,_,onRow⟩:=group.rows j key jb
      rw [←eq]
      exact tagFit back R depth key (by omega) (fun x mem=>(onRow.documents x mem).2.2)
    obtain ⟨b,base,d,order,visit,bb,run,bank,chosen,perm,stableOrder,indices,good,tagEq,rows,tree,trace,visited,allJobs,stored,shapes,di,doo,_,_,_,done⟩:=
      native_route_packed_catalog_tags_stably.1 σ g ts u lo (by rw [len];exact ready.nonempty) (by rw [len];exact right)
      u47 (by rw [len];exact u9) tagMem valuesFit
    rw [len] at bb done bank rows tree perm trace allJobs stored shapes
    change b ≤ 26+6*n+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n at bb
    change a ≤ (15*parts+4*height+22)*n+2 at ab
    refine ⟨a+b,base,d,order,visit,?_ , .seq scan run,
      bank,chosen,perm,stableOrder,indices,good,tagEq,rows,tree,trace,visited,allJobs,stored,shapes,di.trans ip,doo.trans ot,?_⟩
    · rw [show (15*parts+4*height+28)*n=(15*parts+4*height+22)*n+6*n by ring]
      omega
    · intro j low off tmpOff
      have no : j∉NativeErrataSymbolTags.scratch := by
        simp [NativeErrataSymbolTags.scratch,NativeErrataSymbolTagStep.scratch,NativeErrataSymbolTag.scratch,
          NativeCatalogSliceWindow.scratch,NativeCatalogSliceHead.scratch]
        omega
      have destOff : j < tags g ∨ tags g+n ≤ j := by
        unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at off
        unfold tags
        omega
      exact (done j low off).trans (preserve j no tmpOff destOff)
  · intro back
    exact ⟨native_store_all_errata_symbol_tags.2 back,native_route_packed_catalog_tags_stably.2⟩
