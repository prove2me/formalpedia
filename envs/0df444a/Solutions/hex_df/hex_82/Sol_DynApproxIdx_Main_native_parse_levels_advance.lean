-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_advance
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:10:47.253168+00:00
-- url     : https://prove2.me/submissions/8a4254ae-6803-45c6-b90c-be5e0d452830

import Definitions.hex_ea.hex_bf.Def_DynApproxIdx_Main_NativeParseLevelsAdvance
import Theorems.hex_d1.hex_ae.Thm_DynApproxIdx_Main_native_parse_levels_keep_others
import Theorems.hex_6a.hex_28.Thm_DynApproxIdx_Main_native_tree_nodes_placed
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynApproxIdx.Main DynApproxIdx.Main.NativeParseLevelsAdvance
open DynApproxIdx.Main.FixedScaleController (rowAddress rowAt)
open DynApproxIdx.Main.DirectoryParseRepair (minSource highReady)
open DynApproxIdx.Main.NativeParseLevels (arenaAt doneAt)

theorem solution : NativeParseLevelsAdvance.Spec := by
  classical
  intro ops arenas D H top U rows xs dones decs names s d j words x done dec name img hj sep high fit out fa dones'
  have highRoots : ∀ l<H,∀ p∈SignatureProvenance.optional s (rowAddress D l) (xs l),minSource D H ≤ p := by
    intro l hl p hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,dict,tr,rd,_,_⟩:=img.levels l hl
    exact high _ p (native_tree_nodes_placed _ _ _ _ s _ _ tr rd dict p hp)
  have keep := native_parse_levels_keep_others ops arenas D H top U rows xs dones decs names s d j words x done
    img hj sep high fit highRoots out
  obtain ⟨sub,hiNew,_,_,aft,res,_,_⟩:=out
  have doneJ : doneAt ops dones' j=done := by unfold doneAt;simp [dones']
  refine ⟨⟨img.directory,by have := img.sourceFloor;omega,fun l hl=>?_⟩,fun mo=>?_⟩
  · by_cases hlj : l=j
    · subst hlj
      obtain ⟨en,cap,lim,ht,ext,gap,pl,up,bot,_,_,_,_,_,_⟩:=img.levels l hl
      simp only [Function.update_self]
      rw [doneJ]
      have rowD : rowAt d.mem D l (repairedRow (rows l) (d.mem 54) x) := aft.2.2.2.2
      have rowEq : d.mem (rowAddress D l)=d.mem 54 := by
        have := rowD ⟨0,by norm_num⟩
        simpa [repairedRow,FixedScaleController.PassRow.words] using this
      obtain ⟨_,pl54,rr54,hh,lk54⟩:=res
      refine ⟨en,by omega,lim,ht,ext,gap,pl,up,bot,rowD,
        (native_transport_signature_reachable_records.2.2 _ _ _ _ _ 54 (rowAddress D l) d d x pl54 le_rfl le_rfl rowEq
          (fun _ _ _ _=>rfl)).1,hh,?_,?_,fa⟩
      · cases x with
        | none => trivial
        | some t => simp only [NativeMeasuredSplice.rootReady] at rr54 ⊢;rw [rowEq];exact rr54
      · cases x with
        | none => simp only [NativeMeasuredSplice.lookupReady] at lk54 ⊢;rw [rowEq];exact lk54
        | some t => simp only [NativeMeasuredSplice.lookupReady] at lk54 ⊢;rw [rowEq];exact lk54
    · obtain ⟨en,cap,lim,ht,ext,gap,pl,up,bot,_,_,_,_,_,fl⟩:=img.levels l hl
      obtain ⟨rw',cap',pd,hh,rr,lk,_⟩:=keep l hl hlj
      simp only [Function.update_of_ne hlj]
      exact ⟨en,cap',lim,ht,ext,gap,pl,up,bot,rw',pd,hh,rr,lk,fl⟩
  · by_cases h : mo=NativeParseInfo.kind (ops j)
    · subst h;simpa [dones'] using hiNew
    · simpa [dones',Function.update_of_ne h] using high mo
