-- Prove2me | solution 1 for DynApproxIdx.Main.native_first_raw_edit_run
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:48:00.452341+00:00
-- url     : https://prove2.me/submissions/37d386f8-ffce-40d3-8471-290435643570

import Definitions.hex_63.hex_4d.Def_DynApproxIdx_Main_NativeFirstRawEditRun
import Theorems.hex_1c.hex_5d.Thm_DynApproxIdx_Main_native_first_raw_edit
import Theorems.hex_d3.hex_26.Thm_DynApproxIdx_Main_native_rejected_live_edit_ready
import Theorems.hex_18.hex_48.Thm_DynApproxIdx_Main_native_run_rejected_letter_edit
import Theorems.hex_4c.hex_3c.Thm_DynApproxIdx_Main_native_ordered_sequence_splice
import Theorems.hex_26.hex_51.Thm_DynApproxIdx_Main_native_raw_tree_count_from_spelling

open DynApproxIdx.Main
open RangeTree.RAM NativeFirstRawEdit
open FixedScaleController (header directory)
open NativeFallbackWindowCapacity (arena inverse initialTop Room)
open NativeEnterRejectedMode (pattern snapshot scratch width middle descriptor)
open NativeRejectedHardQuery (flagCell)

open NativeFallbackWindowCapacity (perEdit)
open NativeFallbackImage (growth nameBound spliceBound)
open NativeLetterIngress (Edit allocated duration rootAt highAt)
open NativeRawBaseEditMeaning (replacement edited)
open NativeEnterRejectedMode (config)
open SignatureArena (Bin encode nameLog optCount placed spliceWords spliceTicks)
open OrderedNameTable (Table count orderOps)
open MeasuredSequence (Sound)

private theorem replacementSound (a id : ℕ) :
    Sound orderOps (replacement (.insertion a) id) := by
  intro t ht
  simp [replacement] at ht
  subst t
  constructor

private theorem rootMem (m : ℕ → ℕ) (p : ℕ) (b : Bin) :
    p ∈ SignatureProvenance.roots m p b := by
  cases b <;> simp [SignatureProvenance.roots]

theorem solution : NativeFirstRawEdit.RunSpec := by
  refine ⟨?_, ?_⟩
  · intro s sc M N a z e U inv top room hN hLetter hs hFit hRoot hDirectory hLength hFlag
      hTag hPosition hRaw
    obtain ⟨setupTrace, goodLive, setupFrame, setupInput, setupOutput⟩ :=
      native_first_raw_edit.1 s sc M N z room hs hFit hRoot hDirectory hLength hFlag
    let b := NativeFirstRawEdit.seed s z
    let w := b.put flagCell 1
    have rawLive : NativeRejectedLive.Live (cap sc) U inv 3 top none [] none [] w := goodLive.2
    have raisesFlag : BEval (cap sc) (.store (.lit flagCell) 1) b 1 w := by
      have hR : 160 < cap sc := by
        have h := room.scratchEnd
        have hU := room.size
        unfold scratch at h
        omega
      exact Executes.store (by change flagCell < cap sc; unfold flagCell header; omega)
        (Or.inr (by change 128 ≤ flagCell; decide)) (by change 1 < cap sc; omega)
    have wKeeps (j : ℕ) (hLayout : j ∉ layout.map Prod.fst) (hFlag : j ≠ flagCell) :
        w.mem j = z.mem j := by
      simpa [w, b, NatState.put, Function.update_of_ne hFlag] using setupFrame j hLayout
    have tag : w.mem 4 = e.tag := (wKeeps 4 (by decide) (by decide)).trans hTag
    have pos : w.mem 45 = 0 := (wKeeps 45 (by decide) (by decide)).trans hPosition
    have raw : e.rawInput w := (wKeeps 46 (by decide) (by decide)).trans hRaw
    have radixFit : (e.radix 3)^3 < cap sc := by
      apply lt_of_le_of_lt (Nat.pow_le_pow_left ?_ 3) room.radix.2
      change max 3 (a+1) ≤ sc+1
      exact max_le room.radix.1 (by omega)
    have hBase : 2 ≤ nameBound U := by
      unfold nameBound
      have mono := Nat.log_mono_right (b := 2) (show 2 ≤ U+2 by omega)
      rw [show Nat.log 2 2 = 1 by decide] at mono
      omega
    have hSplice : 2 ≤ spliceBound M := by
      unfold spliceBound
      have mono := Nat.log_mono_right (b := 2) (show 2 ≤ M+2 by omega)
      rw [show Nat.log 2 2 = 1 by decide] at mono
      omega
    have allocation : allocated none e ≤ 1120 * nameBound U ^ 2 := by
      have exactLog : nameLog (none : Table) = 2 := by decide
      simp only [e, allocated, exactLog]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBase 2)
    have oneCell : NativeRawBaseReplacement.used e = 13 := rfl
    have scale : NativeRunRejectedEdit.spliceScale ([] : List ℕ).length e.newLength = 2 := rfl
    have splice (id : ℕ) : spliceWords none (replacement e id) 0 e.oldLength ≤
        1100 * spliceBound M ^ 2 := by
      have sound : Sound orderOps (none : Table) := by simp [Sound]
      have bound := (native_ordered_sequence_splice.2 none (replacement e id) 0 e.oldLength
        sound (replacementSound a id)).1
      have n : Nat.log 2 (optCount (none : Table) + optCount (replacement e id) + 1)+1 = 2 := rfl
      rw [n] at bound
      exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSplice 2))
    have available : top + perEdit s M ≤ width U := by
      have h := room.remaining 0 top (by omega) (by simp [top])
      have mul := Nat.le_mul_of_pos_left (perEdit s M) (by omega : 0 < N)
      exact (Nat.add_le_add_left mul top).trans (by simpa [U] using h)
    have heapNeed : top + allocated none e + NativeRawBaseReplacement.used e +
        1100 * NativeRunRejectedEdit.spliceScale ([] : List ℕ).length e.newLength ^ 2 ≤ width U := by
      have hb := Nat.mul_le_mul_left 1100 (Nat.pow_le_pow_left hSplice 2)
      rw [scale, oneCell]
      change top + growth U M ≤ width U at available
      unfold growth at available
      omega
    have heapSplice (id : ℕ) (_ : id < ([] : List ParseSymbol).length+1) :
        top + allocated none e + NativeRawBaseReplacement.used e +
          spliceWords none (replacement e id) 0 e.oldLength ≤ width U := by
      rw [oneCell]
      have h := splice id
      change top + growth U M ≤ width U at available
      unfold growth at available
      omega
    have ready := native_rejected_live_edit_ready (cap sc) U inv 3 top 0 none [] none [] e w
      rawLive (by simp [e, Edit.operation, Op.Valid]) radixFit heapNeed heapSplice tag pos raw
    obtain ⟨cost,endAt,id,d,L,budget,allocated,endWidth,flag,trace,image,cfg,_,lenL,inp,out,frame⟩ :=
      native_run_rejected_letter_edit.1 (cap sc) 3 top (pattern U inv) (snapshot U inv) (scratch U inv)
        (width U) (middle U) (descriptor U) inv (w.mem directory) 0 none [] e none [] w ready
    have ticks : BEval (cap sc) NativeFirstRawEdit.run z (14+cost) d := by
      rw [show 14+cost = 13+(1+cost) by omega]
      exact Executes.seq setupTrace (Executes.seq raisesFlag trace)
    have endBound : endAt+18 ≤ top+perEdit s M := by
      rw [oneCell] at allocated
      have h := splice id
      change endAt + 18 ≤ top + growth U M
      unfold growth
      omega
    have arenaWord : d.mem (header+7) = U := by
      have unchanged := frame (header+7) (by decide) (by
        have hlo := room.cursor
        have hU := room.size
        have hinv := room.descriptorEnd
        simp only [NativeRunRejectedEdit.writes, NativeRawBasePublish.changed, List.mem_cons,
          List.not_mem_nil, or_false, NativeFallbackEditFrame.rootCell, NativeFallbackEditFrame.base]
        unfold header directory width middle descriptor at *
        omega)
      rw [unchanged]
      exact rawLive.cursor.2.2.2
    obtain ⟨cursor,textLen,radix,tree,treeHigh,sound,spell,model,inversePlane,widths,dict,dictHigh⟩ :=
      image
    have len : L.length = 1 := by
      have upper : L.length ≤ 1 := lenL
      suffices 0 < L.length by omega
      by_contra! h
      have eq : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [eq] at spell
      change List.Forall₂ _ _ [ParseSymbol.letter a] at spell
      cases spell with
      | cons h _ => simp at h
    have countPositive : 0 < count (e.dictionary none) := by
      rw [← model.2.2.1, len]
      decide
    have ⟨rootPositive,cursorHigh⟩ : 0 < d.mem (header+9) ∧ 160 < endAt := by
      cases hd : e.dictionary none with
      | none => simp [hd, count] at countPositive
      | some n =>
        rw [hd] at dict dictHigh
        have placement : placed _ (cap sc) endAt d.mem _ (encode n) := dict
        have high := dictHigh _ (rootMem d.mem _ (encode n))
        unfold placed at placement
        have hp := placement.2.1
        omega
    have radixLarge : 3 ≤ e.radix 3 := le_max_left _ _
    have textFits : ∀ a' ∈ ([a] : List ℕ), a' < cap sc := by
      intro a' h
      simp only [List.mem_singleton] at h
      have hc : sc < cap sc := by
        unfold cap
        exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide) _)
      omega
    have lenFits : ([a] : List ℕ).length+1 < cap sc := by
      have h := room.scratchEnd
      unfold scratch at h
      simp
      omega
    have namesFit : L.length + 8 ≤ U := by have := room.size; omega
    have invFit : inv + L.length + 2 < cap sc := by
      have h := room.scratchEnd
      unfold scratch at h
      omega
    have live : NativeRejectedLive.Live (cap sc) U inv (e.radix 3) endAt
        (e.dictionary none) L (edited e none 0 id) [a] d := {
      scale := rawLive.scale
      arena := ⟨cursorHigh,radixLarge,namesFit⟩
      config := cfg
      flag := flag
      cursor := ⟨cursor,radix,textLen,arenaWord⟩
      dict := ⟨dict,dictHigh⟩
      model := model
      tree := ⟨tree,treeHigh⟩
      sound := ⟨sound,native_raw_tree_count_from_spelling _ _ _ sound spell⟩
      text := spell
      inverse := inversePlane
      widths := widths
      raw := ⟨textFits,lenFits,invFit⟩ }
    have budget' : cost ≤ duration none none e + 35 + spliceTicks none (replacement e id) 0 0 := budget
    refine ⟨14+cost,endAt,id,d,L,ticks,Nat.add_le_add_left budget' _,endBound,endWidth,len,rootPositive,live,
      inp.trans setupInput,out.trans setupOutput,?_⟩
    intro j lo noSetup noFlag noRaw
    exact (frame j lo noRaw).trans (wKeeps j noSetup noFlag)
  · exact ⟨native_first_raw_edit.2.2, by norm_num [Cmd.room, Expr.need], native_run_rejected_letter_edit.2⟩
